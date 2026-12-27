import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s33492 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94560953106439) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 9371864818334892130348) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1130514566271811592) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 8191048004439824875540) (lf 1859763) (lf 1859763))) (node (node (lf 684626317392527492) (lf 17046757502) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468903) (lf 125358016593996) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1103492969715548186) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 891800697484918810) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 8412580091001303466042) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 134703730999344) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569))) (node (node (lf 981886983751221386) (lf 16643981352) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557171361) (lf 8486457149184428113996) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 999887087334047752) (lf 61029808136231) (lf 61029808136231)) (lf 3391845))) (node (node (node (lf 1204359) (lf 125353386082344) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1116987273641803820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738507) (lf 1103489670241091596) (lf 14832738507) (lf 14832738507)) (node (lf 17114800375) (lf 828753600833699860) (lf 17114800375) (lf 17114800375))) (node (node (lf 81000834017446539126980612) (lf 1026922978950807610) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (node (lf 1745049) (lf 134703329050692) (lf 1745049) (lf 1745049)) (node (lf 3260681) (lf 101166076919844) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 7084387477402337886232) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 9371954898024021098554) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603743) (lf 1130514569895690302) (lf 17114603743) (lf 17114603743)) (lf 3408193)) (node (node (lf 12819112095) (lf 136347495497768) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 59930565173291) (lf 101164197462024) (lf 59930565173291) (lf 59930565173291)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 1116987274648551468) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 12482838586) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695947) (lf 1130512368053829652) (lf 1695947) (lf 1695947)) (node (lf 2039993) (lf 7453367392674450538516) (lf 2039993) (lf 2039993))) (node (node (lf 1187975) (lf 1117004867103031372) (lf 1187975) (lf 1187975)) (node (lf 105015777091763) (lf 7084387493895012302902) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961290) (lf 1103490771363348516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 111061412429872) (lf 3277079) (lf 3277079))) (node (node (lf 153933305774088) (lf 9150566928849641881624) (lf 153933305774088) (lf 153933305774088)) (node (lf 96114251527134608856825886) (lf 9150503900445091135552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321437) (lf 5682227753418909384712) (lf 15101321437) (lf 15101321437)) (lf 3195211)) (node (node (lf 1008911880453079192) (lf 11543314476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747289283) (lf 1144034160576118874) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076833839) (lf 828744804203675660) (lf 61030076833839) (lf 61030076833839)) (lf 3219847))) (node (node (node (lf 1105927) (lf 14228217940) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292772) (lf 126456722931776) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 1130514567211335702) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 828752501456273430) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 1008906378532159542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 137999850258470) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 765702099828031524) (lf 3162407) (lf 3162407))) (node (node (lf 101715631349897) (lf 1008900880973791272) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551866527) (lf 1117004865827602504) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007331) (lf 720658412878348296) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 1130485978969063432) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811059) (lf 7010501415318493364236) (lf 811059) (lf 811059)) (lf 102263909990407)))) (node (node (node (node (lf 155659) (lf 1105960) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 8265123224305089069100) (lf 56628540137507) (lf 56628540137507)) (node (lf 8043708269824413548682) (lf 1103463281961631756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958565) (lf 87970862727188) (lf 958565) (lf 958565))) (node (node (lf 83572548509830) (lf 918834388870463542) (lf 83572548509830) (lf 83572548509830)) (node (lf 7449468967) (lf 139651667968076) (lf 7449468967) (lf 7449468967)) (node (lf 1827015) (lf 137999716450340) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 828752501724708890) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 119856968712216) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 981886979388538938) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 104465953628222) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 882806693443436586) (lf 3408183) (lf 3408183))) (node (node (lf 156136825372684) (lf 1008906378532012072) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115624272032) (lf 8265123241897275113548) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577781959) (lf 738665108900970504) (lf 16577781959) (lf 16577781959)) (lf 3539301))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 105565330604086) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738501) (lf 1130525561656688652) (lf 14832738501) (lf 14832738501)) (node (lf 17114783975) (lf 747678909386244116) (lf 17114783975) (lf 17114783975))) (node (node (lf 774698310208405636) (lf 981890281211904064) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 136354475212896) (lf 12282388627) (lf 12282388627)) (node (lf 16711950549) (lf 138002266587210) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 909817295420342308) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 7527136356769936703512) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559227) (lf 1144016568390074426) (lf 12953559227) (lf 12953559227)) (node (lf 14967070927) (lf 1130514570298343492) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 14966579355) (lf 1026937269984591912) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1144026463994724428) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 6051198665889813790732) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 4630814725) (lf 4630814725)) (node (lf 837765199746654346) (lf 123157785346106) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 137999447932950) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 720660612841160726) (lf 1007707) (lf 1007707))) (node (node (lf 1302667) (lf 1026937272333533268) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 8264979114614571089974) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350227) (lf 1130496976098770982) (lf 122610379350227) (lf 122610379350227)) (node (lf 3490073) (lf 111063023747146) (lf 3490073) (lf 3490073))) (node (node (lf 88520954929289) (lf 8486529178191163850776) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691405487) (lf 954868681233039424) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843421) (lf 630578717843881992) (lf 1843421) (lf 1843421)) (lf 3440973)) (node (node (lf 1335331) (lf 123156845821996) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1117018059967381604) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503584176538449985582) (lf 828747003226963980) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3441021))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 13690830920) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728659) (lf 134700913082394) (lf 1728659) (lf 1728659)) (node (lf 69826975227967) (lf 855785094336987158) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187981) (lf 1144039658134208523) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 8265060179407863906358) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 1130511270018580522) (lf 6241869909) (lf 6241869909)) (node (lf 3326247) (lf 855774093315014692) (lf 3326247) (lf 3326247))) (node (node (lf 6789122479188201341064) (lf 1116987273641295912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9371810785588751548590) (lf 1117009263874179144) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 13134604257418382426148) (lf 6272586614173472079880) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3244383)) (node (node (lf 8338730055520019054755) (lf 7527136367765052981292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893165251) (lf 1103472077786349576) (lf 13893165251) (lf 13893165251)) (node (lf 2056437) (lf 7453250294686092181516) (lf 2056437) (lf 2056437)) (lf 10201653272)))) (node (node (node (node (lf 548883) (lf 102263641554984) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 8486511174787770613804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 137999447851020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 891800697082265620) (lf 2007253) (lf 2007253))) (node (node (lf 352267) (lf 1026920777309929483) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (node (lf 1630359) (lf 16442982448) (lf 1630359) (lf 1630359)) (node (lf 3449251) (lf 828755800259641370) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235091) (lf 10201415704) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399648939) (lf 918836585679126586) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364451407) (lf 138002266783818) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 111063023042608) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 1035930175722176552) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 765686706665242632) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457383))) (node (node (node (lf 1597603) (lf 819749699509993516) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 119858981978166) (lf 58827831894059) (lf 58827831894059)) (node (lf 990904631520952460) (lf 134700913033236) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781943) (lf 882786895388868628) (lf 16577781943) (lf 16577781943))) (node (node (lf 918828891447050372) (lf 136348502523976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 136354743648356) (lf 1499191) (lf 1499191)) (node (lf 136354475966616) (lf 16845635694) (lf 136354475966616) (lf 136354475966616)) (node (lf 3211535) (lf 891803996422455334) (lf 3211535) (lf 3211535))) (node (node (lf 12282175639) (lf 981868287690866712) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 1035933474257174592) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 1130514570432561222) (lf 17114587343) (lf 17114587343)) (lf 3211591)) (node (node (lf 8191210140627843104918) (lf 1117012562409111592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 9150611997831264501844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176132714901618730) (lf 828743704692031500) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 12483387450) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 136351925076026) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843405) (lf 137998776008726) (lf 1843405) (lf 1843405)) (node (lf 2056379) (lf 747685509140365334) (lf 2056379) (lf 2056379))) (node (node (lf 1433735) (lf 1008926172627337306) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 9371783759039157452854) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733373595) (lf 101166210834470) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 891820489096872004) (lf 3277083) (lf 3277083))) (node (node (lf 10268893321) (lf 9150620972045170425880) (lf 10268893321) (lf 10268893321)) (node (lf 106115691372703) (lf 9371927879724791709760) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 720657313366704136) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 16845635701) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 958515) (lf 765699906978791436) (lf 958515) (lf 958515)) (lf 3359103))) (node (node (node (lf 1630343) (lf 15435874315) (lf 1630343) (lf 1630343)) (node (lf 103365704237196) (lf 15301640264) (lf 103365704237196) (lf 103365704237196)) (node (lf 46734814781461) (lf 765696606900404250) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902398014) (lf 999900282413105174) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 139647305891946) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780440) (lf 9371927874227233570870) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321741) (lf 138000118693930) (lf 6510321741) (lf 6510321741)) (node (lf 3162411) (lf 909828290805055524) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 12885426216) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371806279240076607646) (lf 1144034160575987784) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789605) (lf 747685508200841224) (lf 15369789605) (lf 15369789605)) (lf 3342687)) (node (node (lf 125905692565667) (lf 94565114118188) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 137997836484616) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 882806691430170636) (lf 2056439) (lf 2056439)) (lf 954846692946640920)))) (node (node (node (node (lf 1138821) (lf 116557292929064) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 9150611975841031946284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285601153092) (lf 134699570036748) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8121147447) (lf 828752501322055700) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 918836587625283642) (lf 1400971) (lf 1400971)) (node (lf 91880723694654925561987088) (lf 123159932829786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966907031) (lf 12349341819) (lf 14966907031) (lf 14966907031)) (node (lf 3383707) (lf 909828290133966874) (lf 3383707) (lf 3383707))) (node (node (lf 116558434312338) (lf 7084369463003828371480) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911276699) (lf 981886980462428218) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357932668928030) (lf 16845832302) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277119) (lf 108864000081990) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 1116998268757737512) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 1008918473831350348) (lf 6644359235) (lf 6644359235)) (node (lf 2040037) (lf 882806691161735176) (lf 2040037) (lf 2040037)) (lf 3457387))) (node (node (node (lf 1409359877) (lf 981879286095626284) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 12214681654) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 134702523645972) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 891813891221798932) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 385055) (lf 1008918476045942860) (lf 385055) (lf 385055)) (node (lf 65425170161703) (lf 139653412798566) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905995) (lf 134702523777060) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 909820593955225642) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 8486421091800106762264) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 8265060184905422045248) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818524) (lf 134703731294282) (lf 193520556818524) (lf 193520556818524)) (lf 3342663)) (node (node (lf 106113677861009) (lf 139646433312808) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042054213) (lf 9371954915616207143002) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693645) (lf 7453151215494289850380) (lf 7315693645) (lf 7315693645)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 1105992) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 116561118134336) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 1103489670912180246) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 882793497961725974) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 1144034161448697946) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 864791191127326774) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 1130511269750145062) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 909835987118014534) (lf 3473693) (lf 3473693))) (node (node (lf 10805780629) (lf 819749693805658152) (lf 10805780629) (lf 10805780629)) (node (lf 105015911309487) (lf 954875276826345544) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 7305577260705321746440) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 11476967587) (lf 8264961094718503436332) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839556) (lf 138003608412254) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 974899) (lf 882793497290637324) (lf 974899) (lf 974899)) (lf 3473791))) (node (node (node (lf 40134926082057) (lf 16644104312) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719403) (lf 17046683720) (lf 3288719403) (lf 3288719403)) (node (lf 14295916741) (lf 1130507970409906202) (lf 14295916741) (lf 14295916741)) (node (lf 140204511772862) (lf 765699907918315546) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10134659219) (lf 8412490000317058220056) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1144014369366818870) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 134703328297008) (lf 761933) (lf 761933)) (node (lf 3309867) (lf 101166210220070) (lf 3309867) (lf 3309867))) (node (node (lf 120409073868947) (lf 14630469672) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475369008) (lf 136347495776328) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 855771899257929736) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 1026915284114751620) (lf 8265060173910305767468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1103489669972656136) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 7231799298206673846292) (lf 2056419) (lf 2056419)) (lf 1035911486239457304))))) (node (node (node (node (node (lf 286725) (lf 94567060045864) (lf 286725) (lf 286725)) (node (lf 30239321546787) (lf 8265096202707324796972) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 738678309751390228) (lf 1728691) (lf 1728691))) (node (node (lf 684626317392527492) (lf 17046683659) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243499) (lf 126457528238156) (lf 4228243499) (lf 4228243499)) (node (lf 1827027) (lf 1130514567479771162) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 909815095994433562) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 10201137176) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 864793390150582330) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 138002265882672) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337))) (node (node (lf 8043618172539877081226) (lf 17046683688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115624304824) (lf 954875278302806092) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012121219110) (lf 87970057928712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613))) (node (node (node (lf 1335431) (lf 126452897726504) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1144008871808679980) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 1103490769752735756) (lf 13758980237) (lf 13758980237)) (node (lf 16712130791) (lf 7231871355800711905300) (lf 16712130791) (lf 16712130791))) (node (node (lf 95117487743109) (lf 1035930178205564986) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (node (lf 2040033) (lf 138001863934020) (lf 2040033) (lf 2040033)) (node (lf 3293449) (lf 855774099891798052) (lf 3293449) (lf 3293449))) (node (node (lf 30238247673875) (lf 837753100688637976) (lf 30238247673875) (lf 30238247673875)) (node (lf 9224227824150619963546) (lf 9371972912422530613306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321375) (lf 1130525565012131902) (lf 15101321375) (lf 15101321375)) (lf 3440961)) (node (node (lf 14966595743) (lf 954875276826345512) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 9371972922318135263308) (lf 14161584323) (lf 14161584323)) (node (lf 59930564976683) (lf 5534689831825006821388) (lf 59930564976683) (lf 59930564976683)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 1116987274916986924) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 112162668904506) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695943) (lf 137998642298900) (lf 1695943) (lf 1695943)) (node (lf 2056315) (lf 882786898207604756) (lf 2056315) (lf 2056315))) (node (node (lf 1302673) (lf 1144026464867303500) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 837769591081353270) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1130514568150859812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 104465953980478) (lf 3293463) (lf 3293463))) (node (node (lf 88520954929301) (lf 1008889886529028120) (lf 88520954929301) (lf 88520954929301)) (node (lf 96114251527134608588390430) (lf 8043735284817523802176) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843423) (lf 720652915320127496) (lf 1843423) (lf 1843423)) (lf 3244363)) (node (node (lf 1008911880453079184) (lf 112161729380396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 9150612004428334268512) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324303) (lf 6051225687487578062860) (lf 69826438324303) (lf 69826438324303)) (lf 3375485))) (node (node (node (lf 73735) (lf 14630469643) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 12885770304) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 1130525562327777302) (lf 14295916739) (lf 14295916739)) (node (lf 137455329837244) (lf 828753600967917590) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 3288473609) (lf 1144037459110920203) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1035927976699035702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 138000118186026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 828755800930730020) (lf 3227943) (lf 3227943))) (node (node (lf 10805780617) (lf 1026915279751708712) (lf 10805780617) (lf 10805780617)) (node (lf 140200551833775) (lf 981901273039798344) (lf 140200551833775) (lf 140200551833775)) (node (lf 1035953273856082082) (lf 828744803935240200) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473755)) (node (node (lf 15235080355) (lf 8264979109117012951084) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1130488177992351752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 7231862344203410636812) (lf 679987) (lf 679987)) (lf 112159246352395)))) (node (node (node (node (lf 286731) (lf 1138728) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 8486484153190006341676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 666609718919331852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958549) (lf 101165808386068) (lf 958549) (lf 958549))) (node (node (lf 1138699) (lf 954863185889493046) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (node (lf 2023647) (lf 134701315784742) (lf 2023647) (lf 2023647)) (node (lf 3260675) (lf 6272640667264605274138) (lf 3260675) (lf 3260675))) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 1144016568389795898) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034767) (lf 104465953677374) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424567) (lf 104465953177648) (lf 3424567) (lf 3424567))) (node (node (lf 1279072873453092876) (lf 1116992771199516712) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115490054304) (lf 8412697194487219961932) (lf 106115490054304) (lf 106115490054304)) (node (lf 15503777959) (lf 828752500516749320) (lf 15503777959) (lf 15503777959)) (lf 3359079))) (node (node (node (lf 1597579) (lf 136348770959400) (lf 1597579) (lf 1597579)) (node (lf 1333088032240467976) (lf 12214403126) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13758931085) (lf 137998105427980) (lf 13758931085) (lf 13758931085)) (node (lf 2089207) (lf 828755799856988180) (lf 2089207) (lf 2089207))) (node (node (lf 918813498284261508) (lf 1144019867797536832) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 139653010145376) (lf 12550824099) (lf 12550824099)) (node (lf 15101239449) (lf 134705073881182) (lf 15101239449) (lf 15101239449)) (node (lf 3244301) (lf 91270202916902) (lf 3244301) (lf 3244301))) (node (node (lf 10256632912558071889926) (lf 8265006119719660945432) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107373) (lf 9372062984415078187066) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 1130525565414785092) (lf 17114587355) (lf 17114587355)) (lf 3178821)) (node (node (lf 12819095703) (lf 1144030862041055272) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 8265123246295321624660) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176133265261609034) (lf 6124985642184786214924) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391859))) (node (node (node (lf 9463472261) (lf 12214255627) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 125356808634426) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 1130493676490096662) (lf 14966972615) (lf 14966972615)) (node (lf 1007675) (lf 6272586621870053474326) (lf 1007675) (lf 1007675))) (node (node (lf 1433739) (lf 1026937269984591883) (lf 1433739) (lf 1433739)) (node (lf 135802505339063) (lf 8412553067204515938358) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350219) (lf 137999849750566) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522841) (lf 122058140024926) (lf 3522841) (lf 3522841))) (node (node (lf 101715631349911) (lf 9150611964845915668504) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691405471) (lf 9371900858127027437632) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101304993) (lf 828739306377019400) (lf 15101304993) (lf 15101304993)) (lf 3457357)) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1144039658134257764) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503584176538181550126) (lf 7453178237092054122508) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473789))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 14227767368) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 137999447965722) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 882806692101259286) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715081) (lf 126453166194790) (lf 10805715081) (lf 10805715081)) (node (lf 136901614297241) (lf 8412634131997808754742) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241869901) (lf 1130512369530224682) (lf 6241869901) (lf 6241869901)) (node (lf 3408169) (lf 855785095276511268) (lf 3408169) (lf 3408169))) (node (node (lf 1269787) (lf 1144008871808172072) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751548574) (lf 1008926169741606984) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 107598678076771388835266596) (lf 828747002958528520) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277151)) (node (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 1130493675550572552) (lf 15503777987) (lf 15503777987)) (node (lf 2007267) (lf 101164465389580) (lf 2007267) (lf 2007267)) (lf 10201686040)))) (node (node (node (node (lf 548899) (lf 102263909990440) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 1008900881645305900) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 909815095591780372) (lf 2023543) (lf 2023543))) (node (node (lf 614411) (lf 100064887128118) (lf 614411) (lf 614411)) (node (lf 104465350082726) (lf 14227947604) (lf 104465350082726) (lf 104465350082726)) (node (lf 2023575) (lf 16845635632) (lf 2023575) (lf 2023575)) (node (lf 3482023) (lf 7010528444612839030810) (lf 3482023) (lf 3482023))) (node (node (lf 117108257235077) (lf 136349643374616) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399648923) (lf 8265096210403906191418) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451359) (lf 134705074077790) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440955) (lf 12348932144) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 102261695397928) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 9371927886321861476428) (lf 5570601027) (lf 5570601027)) (node (lf 1892581) (lf 828755799051681800) (lf 1892581) (lf 1892581)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 123157516910646) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 137999447916564) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 891794094777827348) (lf 2023607) (lf 2023607))) (node (node (lf 253969) (lf 954875280248963148) (lf 253969) (lf 253969)) (node (lf 34638307680295) (lf 139653278580836) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 1130494776941264932) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 101166479573034) (lf 3244303) (lf 3244303))) (node (node (lf 12282159251) (lf 1008889885857742872) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 1116998268757803072) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587295) (lf 1130525565549002822) (lf 17114587295) (lf 17114587295)) (lf 3227975)) (node (node (lf 106113677910169) (lf 1144034160575987752) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 8486511200076538052698) (lf 1613893) (lf 1613893)) (node (lf 7315742821) (lf 7010429357724455305228) (lf 7315742821) (lf 7315742821)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 12886007872) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 139650460008506) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679505) (lf 134702523662358) (lf 1679505) (lf 1679505)) (node (lf 1007725) (lf 87970996944918) (lf 1007725) (lf 1007725))) (node (node (lf 1695879) (lf 1026940568519524363) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 864791188845625398) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 138001058676774) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 909834887606386756) (lf 3375389) (lf 3375389))) (node (node (lf 12416393367) (lf 1116976278525526040) (lf 12416393367) (lf 12416393367)) (node (lf 140200686117047) (lf 9150593972437638709312) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913040483) (lf 6124985639985762959368) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 3422904355) (lf 139649520484396) (lf 3422904355) (lf 3422904355)) (node (lf 1026932878448541828) (lf 16845283376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007735) (lf 87970325856268) (lf 1007735) (lf 1007735)) (lf 3383707))) (node (node (node (lf 1122313) (lf 1106026) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 15435874376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308438262509879364) (lf 1130496975293464602) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14093884496544365527102) (lf 101165136986134) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1543675923) (lf 10200875032) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475160) (lf 1026920777712959542) (lf 136351858475160) (lf 136351858475160)) (node (lf 794717) (lf 16443179056) (lf 794717) (lf 794717)) (node (lf 3195179) (lf 101166076510244) (lf 3195179) (lf 3195179))) (node (node (lf 50031738707987) (lf 589864) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 1035951066443415624) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 765699906710355976) (lf 125909316706469) (lf 125909316706469)) (lf 3375457)) (node (node (lf 125905692565637) (lf 1144008871808401452) (lf 125905692565637) (lf 125905692565637)) (node (lf 180324806459400) (lf 134702523547656) (lf 180324806459400) (lf 180324806459400)) (node (lf 2023651) (lf 891813890684928012) (lf 2023651) (lf 2023651)) (lf 981868290710913048)))) (node (node (node (node (lf 1204357) (lf 119855827861544) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 9371972904725949218860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 137998104920076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800679) (lf 7231862348601457147924) (lf 8523800679) (lf 8523800679))) (node (node (lf 1663115) (lf 981886982408585274) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 125358956118106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568218308758) (lf 16845832352) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178761) (lf 747687708834709540) (lf 3178761) (lf 3178761))) (node (node (lf 954846693886673028) (lf 7527091320773662916632) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 9371927876426256826426) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357382577569822) (lf 1103489673596534846) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309887) (lf 999903578263633982) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 112155286896680) (lf 6375858207) (lf 6375858207)) (node (lf 5570650179) (lf 9150593979034708475980) (lf 5570650179) (lf 5570650179)) (node (lf 16644882660) (lf 891813890416492552) (lf 16644882660) (lf 16644882660)) (lf 3506539))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 136351656640566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 138001058529300) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 909828289731313684) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 647199) (lf 1026932874287022156) (lf 647199) (lf 647199)) (node (lf 65425170161687) (lf 16643981418) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909905947) (lf 138001058660388) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162391) (lf 12349341744) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 918817893981454360) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956063) (lf 8412634137495366893632) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818524) (lf 138002266177610) (lf 193520556818524) (lf 193520556818524)) (lf 3457353)) (node (node (lf 123708011454617) (lf 100067101294636) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042086981) (lf 1035947768177016922) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693613) (lf 8191020978444014092300) (lf 7315693613) (lf 7315693613)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 13691347020) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 119859653066816) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1130511268676403222) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 891800697216483350) (lf 2056381) (lf 2056381))) (node (node (lf 7600842271574581133446) (lf 1026943867054456843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 9150449851752004452406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1130512369261789222) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 108862389469254) (lf 3490077) (lf 3490077))) (node (node (lf 101715094446217) (lf 837764092583575592) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309471) (lf 1008918473160097864) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 7453151213295266594824) (lf 15369789635) (lf 15369789635)) (lf 3539285)) (node (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1103458883646619656) (lf 1630279) (lf 1630279)) (node (lf 1007715) (lf 891800696545394700) (lf 1007715) (lf 1007715)) (lf 3506559))) (node (node (node (lf 79790579942186610048679940) (lf 16643981323) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 116561923440716) (lf 3288719399) (lf 3288719399)) (node (lf 14832804037) (lf 1103489671180615706) (lf 14832804037) (lf 14832804037)) (node (lf 1148555360443547838) (lf 101165808435226) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10403094675) (lf 9150359763266782461976) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 9372062982216054931510) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305051) (lf 138001863180336) (lf 15101305051) (lf 15101305051)) (node (lf 3326251) (lf 855785095410728998) (lf 3326251) (lf 3326251))) (node (node (lf 837756402512576650) (lf 15033172008) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691421881) (lf 8043735291414593568844) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365607) (lf 882793497022201864) (lf 61029808365607) (lf 61029808365607)) (lf 3514795)) (node (node (lf 125355399856260) (lf 8412634126500250615852) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979607107) (lf 1130511267736879112) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 7305586274501646270484) (lf 2056403) (lf 2056403)) (lf 83571944275992))))) (node (node (node (node (node (lf 548869) (lf 94560953106443) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 8412670155297269645356) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 137997836992520) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 747685509006147604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 79174032212100) (lf 837769595577647158) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 13691076684) (lf 7449468971) (lf 7449468971)) (node (lf 1728711) (lf 1130525562596212762) (lf 1728711) (lf 1728711)) (node (lf 3219847) (lf 6272631660065350516762) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 112160387203096) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 9150449853951027707962) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 138003608223792) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 101166210727974) (lf 3309873) (lf 3309873))) (node (node (lf 1812111373) (lf 837769590141796392) (lf 1812111373) (lf 1812111373)) (node (lf 869299194305118368) (lf 9150539935839179931724) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007367) (lf 6125057697579801018376) (lf 15504007367) (lf 15504007367)) (lf 3457381))) (node (node (node (lf 1597575) (lf 126450682626059) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 9372062976718496792620) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1130512367516958732) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 7305658332095684329492) (lf 2040055) (lf 2040055))) (node (node (lf 112711552868493) (lf 1144016568994218042) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 126458870415456) (lf 12550856883) (lf 12550856883)) (node (lf 1843353) (lf 134703463268422) (lf 1843353) (lf 1843353)) (node (lf 3326217) (lf 882795697656070180) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 9371783742546483036184) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224218816401005428890) (lf 1035930175990972474) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862863) (lf 138001460871230) (lf 140202833862863) (lf 140202833862863)) (lf 3506497)) (node (node (lf 10671579287) (lf 1026932871938015272) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9371981929517390020684) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 5682263784414951669772) (lf 61030076801099) (lf 61030076801099)) (lf 3342703))) (node (node (node (lf 2483200005) (lf 1144008872412823596) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 116560715481146) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827023) (lf 1130488178931875862) (lf 1827023) (lf 1827023)) (node (lf 1040507) (lf 7453376399873705295892) (lf 1040507) (lf 1040507))) (node (node (lf 1433745) (lf 981901276328181844) (lf 1433745) (lf 1433745)) (node (lf 101717107957911) (lf 7527109351664846848054) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 1130525563267301412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 107764488863812) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462613) (lf 9150593950447406153752) (lf 101715094462613) (lf 101715094462613)) (node (lf 96114251522628260181950494) (lf 8265096213702441074752) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321377) (lf 6051162634893771505672) (lf 15101321377) (lf 15101321377)) (lf 3293515)) (node (node (lf 8265006124671624741008) (lf 116559775957036) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182403) (lf 9371981940512506298464) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291535) (lf 6272586616372495335436) (lf 69826438291535) (lf 69826438291535)) (lf 3391869))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 136352327729216) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794259) (lf 137998776516630) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 828755799991205910) (lf 2089087) (lf 2089087))) (node (node (lf 9731940489) (lf 1144037459983581280) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1144014369366540342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 138001058709546) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 7010528450110397169700) (lf 3260711) (lf 3260711))) (node (node (lf 12416458905) (lf 1035922479140667432) (lf 12416458905) (lf 12416458905)) (node (lf 140200551833759) (lf 1008922871206674504) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 12013887651) (lf 837764095804915756) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 134700912934920) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 111830139851395718072385586) (lf 828753600296828940) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116557292929035)))) (node (node (node (node (lf 548875) (lf 100064618266664) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 981879283881033772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982156300426) (lf 1130484879725854732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040053) (lf 855771900063236116) (lf 2040053) (lf 2040053))) (node (node (lf 106507) (lf 981884783653765174) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (node (lf 1826967) (lf 137999850668070) (lf 1826967) (lf 1826967)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 8265060181606887161914) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701915) (lf 138001461477438) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522871) (lf 107764488110128) (lf 3522871) (lf 3522871))) (node (node (lf 156136825323532) (lf 1144014369366392872) (lf 156136825323532) (lf 156136825323532)) (node (lf 1597507) (lf 8486484170782192386124) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 6272640657369000624136) (lf 127008828350631) (lf 127008828350631)) (lf 3408231))) (node (node (node (lf 1335443) (lf 139646432772107) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 1130485979774369812) (lf 14832738445) (lf 14832738445)) (node (lf 17114783927) (lf 7231889370199221420052) (lf 17114783927) (lf 17114783927))) (node (node (lf 7527046280383705464964) (lf 112159246352456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 126459138850916) (lf 12550824083) (lf 12550824083)) (node (lf 16711852185) (lf 138003608764510) (lf 16711852185) (lf 16711852185)) (node (lf 3293453) (lf 101166211137574) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856606773254) (lf 864774698452910104) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 918839882200711232) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 134703328641092) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 14966579351) (lf 1035947767908483112) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8412724220483030745172) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609002) (lf 6272559594774731063308) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424627))) (node (node (node (lf 10000343173) (lf 12214951990) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 126456320278586) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695949) (lf 1130494776001740822) (lf 1695949) (lf 1695949)) (node (lf 2089211) (lf 828747003898052630) (lf 2089211) (lf 2089211))) (node (node (lf 1695883) (lf 116557561544788) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 837769593363054646) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 101166210785318) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 12349341806) (lf 3195163) (lf 3195163))) (node (node (lf 10805780631) (lf 9371972893730832941080) (lf 10805780631) (lf 10805780631)) (node (lf 140200686117051) (lf 8265123235300205346880) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101304993) (lf 7453115184498247565320) (lf 15101304993) (lf 15101304993)) (lf 3490125)) (node (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1144040757645885542) (lf 125908377182341) (lf 125908377182341)) (node (lf 974965) (lf 738678309214519308) (lf 974965) (lf 974965)) (lf 3506557))) (node (node (node (lf 1237127) (lf 15301640203) (lf 1237127) (lf 1237127)) (node (lf 103365704237220) (lf 14630469704) (lf 103365704237220) (lf 103365704237220)) (node (lf 14698569875) (lf 1130493676758532122) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 891813891356016662) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187977) (lf 136348770959466) (lf 1187977) (lf 1187977)) (node (lf 105565532897432) (lf 8265096208204882935862) (lf 105565532897432) (lf 105565532897432)) (node (lf 761947) (lf 1130514568553513002) (lf 761947) (lf 761947)) (node (lf 3424553) (lf 882806693040783396) (lf 3424553) (lf 3424553))) (node (node (lf 3959644179) (lf 12214255656) (lf 3959644179) (lf 3959644179)) (node (lf 9371810785588751483038) (lf 119853881704520) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418382180388) (lf 7453178234893030866952) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3293535)) (node (node (lf 55528357437477) (lf 918828887084433452) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 1130494775062216712) (lf 15503843527) (lf 15503843527)) (node (lf 2007251) (lf 855760899175481356) (lf 2007251) (lf 2007251)) (lf 819738704125280280)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060286504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 9150593961442522431532) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710789) (lf 1130494775330652172) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523817079) (lf 999887088139354132) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155211) (lf 1144014369366392843) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 136353669906516) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005383) (lf 12349341813) (lf 14967005383) (lf 14967005383)) (node (lf 3514795) (lf 855785094605422618) (lf 3514795) (lf 3514795))) (node (node (lf 83572884127876) (lf 139648178307096) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 8265123232001670463546) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913153249393756454942) (lf 138003608961118) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 909831590682116158) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 1116994970222805032) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8412724216084984234060) (lf 5033746499) (lf 5033746499)) (node (lf 16711999717) (lf 101164196954120) (lf 16711999717) (lf 16711999717)) (lf 3391851))) (node (node (node (lf 1089541) (lf 837764098019508268) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 125356540198966) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1130494775867523092) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 954875280517398604) (lf 647185) (lf 647185)) (node (lf 34638307680279) (lf 15435907174) (lf 34638307680279) (lf 34638307680279)) (node (lf 52233044189211) (lf 1130496975964553252) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 882798996190953514) (lf 3260687) (lf 3260687))) (node (node (lf 12282224791) (lf 1143997876692123672) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244527) (lf 1144019866924679232) (lf 35738356244527) (lf 35738356244527)) (node (lf 9371954918371161129118) (lf 138001997742150) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260743)) (node (node (lf 123705863954585) (lf 126450951569448) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 1008926170412744794) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742797) (lf 7231790286609372577804) (lf 7315742797) (lf 7315742797)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 12885426187) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 12885491776) (lf 59926672416811) (lf 59926672416811)) (node (lf 1843345) (lf 138001058545686) (lf 1843345) (lf 1843345)) (node (lf 893021) (lf 101165808402454) (lf 893021) (lf 893021))) (node (node (lf 1433759) (lf 119856096428122) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 8043645207327418089526) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1130507971215212582) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 999906880153960516) (lf 3391773) (lf 3391773))) (node (node (lf 88520954912905) (lf 1143997876692402200) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117039) (lf 9371972915721065496640) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181475939) (lf 666607514862911496) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 6644129827) (lf 6863008545114027376684) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276495052932) (lf 138001460928574) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974947) (lf 101165808320524) (lf 974947) (lf 974947)) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 868363) (lf 40133852274697) (lf 40133852274697)) (node (lf 103365704188044) (lf 868424) (lf 103365704188044) (lf 103365704188044)) (node (lf 12544308438262509879316) (lf 137999044444186) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310257855) (lf 738678310154043418) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1812111379) (lf 94568200896536) (lf 1812111379) (lf 1812111379)) (node (lf 1116998273120780440) (lf 9371972910223507357750) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241820749) (lf 16845832240) (lf 6241820749) (lf 6241820749)) (node (lf 3244331) (lf 765703199339659302) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 13690830888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 125351439925320) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 87970057420808) (lf 15369543845) (lf 15369543845)) (lf 3408225)) (node (node (lf 94569074278532) (lf 7822338316140471222316) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 138001058430984) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635)) (lf 1008889888475185176)))) (node (node (node (node (lf 1335429) (lf 119856096297000) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 9150620983040286703660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601103884) (lf 138001058463756) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523800631) (lf 6272640663966070390804) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 981886982677020730) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 14630600794) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843413) (lf 104464343015486) (lf 1843413) (lf 1843413)) (node (lf 3211529) (lf 765702107344224292) (lf 3211529) (lf 3211529))) (node (node (lf 116558232961156) (lf 8264961083723387158552) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 8486511182484352008250) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321435) (lf 1130511271360757822) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 999906876798517316) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 116553870278696) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 9371954907919625748556) (lf 6644392003) (lf 6644392003)) (node (lf 61030211084363) (lf 909828288926007304) (lf 61030211084363) (lf 61030211084363)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 94567060553772) (lf 4630585349) (lf 4630585349)) (node (lf 96218878664867) (lf 139650191573046) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 1130507970007253012) (lf 7449731143) (lf 7449731143)) (node (lf 25233924212) (lf 999900282278887444) (lf 25233924212) (lf 25233924212))) (node (node (lf 81605370723245044590002182) (lf 1026932871938015243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 17046683754) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1130507971080994852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 107762877497392) (lf 3211543) (lf 3211543))) (node (node (lf 153933305790484) (lf 9150503878454858579992) (lf 153933305790484) (lf 153933305790484)) (node (lf 69823216705591) (lf 8486421113790339317824) (lf 69823216705591) (lf 69823216705591)) (node (lf 23623114846) (lf 138003608354910) (lf 23623114846) (lf 23623114846)) (lf 3490121)) (node (node (lf 864779649745617040) (lf 102266124582956) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 97926090784102505085681668) (lf 9371981937213971415130) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315497005) (lf 666609718046916620) (lf 7315497005) (lf 7315497005)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 123158187999296) (lf 59926672416805) (lf 59926672416805)) (node (lf 12470404363979179180050) (lf 1130512368188047382) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007261) (lf 999887088273571862) (lf 2007261) (lf 2007261))) (node (node (lf 1187857) (lf 123152416636939) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 9371810780636921724982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1130514568285077542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 6272640672762163413028) (lf 3522845) (lf 3522845))) (node (node (lf 10268876937) (lf 918828887084204072) (lf 10268876937) (lf 10268876937)) (node (lf 140200551866551) (lf 1026932871938015304) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789603) (lf 8191020976244990836744) (lf 15369789603) (lf 15369789603)) (lf 3359067)) (node (node (lf 15235063971) (lf 819749697295401004) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 1130480481410842632) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007699) (lf 909815095054909452) (lf 1007699) (lf 1007699)) (lf 3539327))) (node (node (node (lf 79791760533807327459983364) (lf 16644137080) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 119860458373196) (lf 4228259887) (lf 4228259887)) (node (lf 14832803989) (lf 1130511268944838682) (lf 14832803989) (lf 14832803989)) (node (lf 140204511576254) (lf 855771900465889306) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115739) (lf 864793387868880954) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 134703462531120) (lf 14832853205) (lf 14832853205)) (node (lf 3522861) (lf 882806693175001126) (lf 3522861) (lf 3522861))) (node (node (lf 981871590588432522) (lf 15301640232) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421857) (lf 8265096220299510841420) (lf 106115691421857) (lf 106115691421857)) (node (lf 65428391780423) (lf 891800696276959240) (lf 65428391780423) (lf 65428391780423)) (lf 3539297)) (node (node (lf 1026915284114751620) (lf 918828889097732140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1130512367248523272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 720660612706942996) (lf 2056371) (lf 2056371)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 286727) (lf 94567328481320) (lf 286727) (lf 286727)) (node (lf 56628540153895) (lf 954857686116761644) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 666609718516678668) (lf 120410282221763) (lf 120410282221763)) (node (lf 991349) (lf 765699907515662356) (lf 991349) (lf 991349))) (node (node (lf 83572078723204) (lf 864791193341919286) (lf 83572078723204) (lf 83572078723204)) (node (lf 4228243495) (lf 136353133035596) (lf 4228243495) (lf 4228243495)) (node (lf 1728663) (lf 137999044952090) (lf 1728663) (lf 1728663)) (node (lf 3227907) (lf 738675004505620506) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 116558433779736) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 9371810782835944980538) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1008927827197329612) (lf 16845226032) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3359031) (lf 101166478655530) (lf 3359031) (lf 3359031))) (node (node (lf 156136825372692) (lf 954863182198259752) (lf 156136825372692) (lf 156136825372692)) (node (lf 106115624304800) (lf 9371900864724097204300) (lf 106115624304800) (lf 106115624304800)) (node (lf 15504007335) (lf 6272631650169745866760) (lf 15504007335) (lf 15504007335)) (lf 3506533))) (node (node (node (lf 1204363) (lf 9329000488) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 102266795671606) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 1130514566540247052) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130743) (lf 7453232284685629177876) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552835717) (lf 1144016569262653498) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 15033253984) (lf 12282388643) (lf 12282388643)) (node (lf 2039961) (lf 138001998151750) (lf 2039961) (lf 2039961)) (node (lf 3178765) (lf 891802896910827556) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 864774696171208728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227823600260169882) (lf 9371981919621785370682) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862815) (lf 1103490773510832196) (lf 140202833862815) (lf 140202833862815)) (lf 3522881)) (node (node (lf 12819095707) (lf 1117004865827602472) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1117004865827848268) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801067) (lf 720657313635139596) (lf 61030076801067) (lf 61030076801067)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 1144008872681259052) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 119859250413626) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 134700913049622) (lf 13893198023) (lf 13893198023)) (node (lf 1007723) (lf 8191246162823429537812) (lf 1007723) (lf 1007723))) (node (node (lf 1695889) (lf 1008922874092453972) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 8043618185729653817398) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 137999716040740) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3424537) (lf 108864000491590) (lf 3424537) (lf 3424537))) (node (node (lf 10268893333) (lf 9371954879332323426328) (lf 10268893333) (lf 10268893333)) (node (lf 106115691405495) (lf 8486457142587358347328) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321377) (lf 6272523563778688778248) (lf 15101321377) (lf 15101321377)) (lf 3391821)) (node (node (lf 1008911880453030032) (lf 119858310889516) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377247941) (lf 1144037459111002208) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503516619794991923246) (lf 693631311650439180) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 139650862661696) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 87971265945626) (lf 1728707) (lf 1728707)) (node (lf 69826975227999) (lf 101165136478230) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10805715085) (lf 125351439925259) (lf 10805715085) (lf 10805715085)) (node (lf 106115288719513) (lf 7822338321638029361206) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321755) (lf 1130507971483648042) (lf 6510321755) (lf 6510321755)) (node (lf 3309863) (lf 101166076002340) (lf 3309863) (lf 3309863))) (node (node (lf 12416393353) (lf 94565113888808) (lf 12416393353) (lf 12416393353)) (node (lf 7084410014100092207262) (lf 1026937269984591944) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134604257418382426180) (lf 720660611901636616) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539291)) (node (node (lf 15235113123) (lf 9371783753541599313964) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 137999447818248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023669) (lf 828755799320117260) (lf 2023669) (lf 2023669)) (lf 83571943735320)))) (node (node (node (node (lf 286739) (lf 100064886702120) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 8412724198492798189612) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981896882577490058) (lf 87970326421516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 882793497827508244) (lf 2007269) (lf 2007269))) (node (node (lf 221195) (lf 1008906381418037302) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (node (lf 2023623) (lf 138000119103530) (lf 2023623) (lf 2023623)) (node (lf 3350935) (lf 765696602269892634) (lf 3350935) (lf 3350935))) (node (node (lf 5704458261) (lf 126454038577176) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559963) (lf 8486421110491804434490) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034719) (lf 134703463465030) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359035) (lf 108863999754288) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 981886979388424232) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 981896876067078220) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 828753600028393480) (lf 135805189808295) (lf 135805189808295)) (lf 3424615))) (node (node (node (lf 1597587) (lf 11543863340) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 116560447045686) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 1130488178797658132) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023655) (lf 101165002260500) (lf 2023655) (lf 2023655))) (node (node (lf 918828891648401546) (lf 125353386082376) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 837769598262853778) (lf 15301689444) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950489) (lf 16442982510) (lf 16711950489) (lf 16711950489)) (node (lf 3162383) (lf 882796797167697958) (lf 3162383) (lf 3162383))) (node (node (lf 10268893331) (lf 9371810764144247308312) (lf 10268893331) (lf 10268893331)) (node (lf 105565801365676) (lf 1026926274868215872) (lf 105565801365676) (lf 105565801365676)) (node (lf 140202699612367) (lf 138001863524420) (lf 140202699612367) (lf 140202699612367)) (lf 3162439)) (node (node (lf 14966841503) (lf 119853881704488) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 109412288167125515646877738) (lf 666609713886167052) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 12482723851) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 12483117114) (lf 1417261) (lf 1417261)) (node (lf 1843407) (lf 1130496975025029142) (lf 1843407) (lf 1843407)) (node (lf 2056411) (lf 738678309885607958) (lf 2056411) (lf 2056411))) (node (node (lf 1302663) (lf 1144030862913814612) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 9150422830154240180278) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 134702523793446) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244315) (lf 891817190561988670) (lf 3244315) (lf 3244315))) (node (node (lf 101715094462601) (lf 1035911484293300248) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691372719) (lf 8412697187890150195264) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843361) (lf 5534689829625983565832) (lf 1843361) (lf 1843361)) (lf 3277139)) (node (node (lf 3422855203) (lf 11543593004) (lf 3422855203) (lf 3422855203)) (node (lf 1026937276964839618) (lf 137998105485324) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 958547) (lf 747685508469276684) (lf 958547) (lf 958547)) (lf 3539325))) (node (node (node (lf 1368199) (lf 15301959780) (lf 1368199) (lf 1368199)) (node (lf 95119165653132) (lf 15033172040) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 1130494776270176282) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 909828289865531414) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1319057) (lf 139646433312779) (lf 1319057) (lf 1319057)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 1130525563669954602) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 891813892295540772) (lf 3457321) (lf 3457321))) (node (node (lf 6107389979) (lf 12482723880) (lf 6107389979) (lf 6107389979)) (node (lf 9371810785588483047582) (lf 1117012562409111624) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789637) (lf 738678308946083848) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 10773096719422698307588) (lf 1008900880974020652) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177349128326) (lf 1130496974085505032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 855785093665898508) (lf 2007219) (lf 2007219)) (lf 83571943997464)))) (node (node (node (node (lf 1106053) (lf 112159514787880) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 1026915280154820652) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 1130496974353940492) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 87970863235092) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 1144014370239397942) (lf 1269899) (lf 1269899)) (node (lf 26941055115281) (lf 139652204838996) (lf 26941055115281) (lf 26941055115281)) (node (lf 14161600663) (lf 16443179168) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 882806692369694746) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 6863008534118911098904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 8486484160886587736122) (lf 105015911276715) (lf 105015911276715)) (node (lf 105785658228184424664121374) (lf 16443179118) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244351) (lf 107764488454212) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 1144016568389681192) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 8486511192379956658252) (lf 5570617411) (lf 5570617411)) (node (lf 2040039) (lf 855785093397463048) (lf 2040039) (lf 2040039)) (lf 3441003))) (node (node (node (lf 872488965) (lf 918828891312324652) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 126456051843126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1130496974890811412) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161204) (lf 882806691967041556) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 253963) (lf 981896878281670732) (lf 253963) (lf 253963)) (node (lf 34638307581975) (lf 136354877866086) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 137999715532836) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 891806195445710890) (lf 3293455) (lf 3293455))) (node (node (lf 6715326495144419672198) (lf 8412634115505134338072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 8043699256020504772672) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1130525565817438282) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 123708011454623) (lf 136347495776296) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 9150593986731289870426) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742765) (lf 7305577262904345001996) (lf 7315742765) (lf 7315742765)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 12886040640) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159128408208) (lf 1130507970141470742) (lf 123159128408208) (lf 123159128408208)) (node (lf 1711434936395595868) (lf 855771900197453846) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695903) (lf 1144034160575987719) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 8412580088802280210486) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 1103489671985922086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 107762877841476) (lf 3440925) (lf 3440925))) (node (node (lf 101715631349909) (lf 11543085096) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117023) (lf 1144019866924957760) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181492323) (lf 828743704423596040) (lf 7181492323) (lf 7181492323)) (lf 3473749)) (node (node (lf 11208532131) (lf 8043600165833586163756) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 138002266234954) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974931) (lf 855771899526365196) (lf 974931) (lf 974931)) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 1138794) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 16643981384) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 138001058578458) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140204511772894) (lf 747685509408800794) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1812127763) (lf 7527046284777389129752) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261784) (lf 9371981917422762115126) (lf 136352328261784) (lf 136352328261784)) (node (lf 761941) (lf 138001460478000) (lf 761941) (lf 761941)) (node (lf 3260715) (lf 828755801064947750) (lf 3260715) (lf 3260715))) (node (node (lf 120409073901723) (lf 14227767336) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475369022) (lf 1117018059967332424) (lf 21475369022) (lf 21475369022)) (node (lf 1099004218327990436) (lf 101165808287752) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440993)) (node (node (lf 125355869642914) (lf 8043699245025388494892) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 1130507969201946632) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603)) (lf 1026904286984699928)))) (node (node (node (node (lf 1597573) (lf 123154362794024) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 9371981911925203976236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758980293) (lf 1130507969470382092) (lf 13758980293) (lf 13758980293)) (node (lf 7986798647) (lf 747678905225494548) (lf 7986798647) (lf 7986798647))) (node (node (lf 5167751181) (lf 1026922976333217803) (lf 5167751181) (lf 5167751181)) (node (lf 11215908654132681310224) (lf 136354072559706) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 2040021) (lf 138001461280830) (lf 2040021) (lf 2040021)) (node (lf 3227913) (lf 90170691289124) (lf 3227913) (lf 3227913))) (node (node (lf 116558434312324) (lf 9371765728147973521432) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224227824150620029098) (lf 1008908578226700346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202833862875) (lf 1130512370872401982) (lf 140202833862875) (lf 140202833862875)) (lf 3375425)) (node (node (lf 10805829783) (lf 125351037042728) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1026932872340865100) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084331) (lf 999900281473581064) (lf 61030211084331) (lf 61030211084331)) (lf 3260783))) (node (node (node (lf 1409392645) (lf 94567328989228) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 1103489670777962516) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 101165002768404) (lf 2040055) (lf 2040055))) (node (node (lf 1187979) (lf 112159515033676) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 139654620758136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1103489671851704356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 108862389141552) (lf 3227927) (lf 3227927))) (node (node (lf 153933305790472) (lf 9371864807339775852568) (lf 153933305790472) (lf 153933305790472)) (node (lf 96111964126363120197550110) (lf 918839884214009920) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 23623114844) (lf 5460866824533992112136) (lf 23623114844) (lf 23623114844)) (lf 3162443)) (node (node (lf 1008894837821472912) (lf 105564659515436) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681079912863791333380) (lf 1117012562409242714) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324327) (lf 720658413146783756) (lf 69826438324327) (lf 69826438324327)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 14227767307) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 125357211287616) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 1103492969447112726) (lf 1745107) (lf 1745107)) (node (lf 2007229) (lf 6272631657866327261206) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 123154631311456) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 981884780365283382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1130525563401519142) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195173) (lf 828753601907441700) (lf 3195173) (lf 3195173))) (node (node (lf 12416393365) (lf 981879282806915112) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866543) (lf 112157300195400) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007363) (lf 666607519023661064) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 11476983971) (lf 9371765739143089799212) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1130484879457419272) (lf 56630151028807) (lf 56630151028807)) (node (lf 811091) (lf 828752500785184780) (lf 811091) (lf 811091)) (lf 83571943604235))) (node (node (node (lf 79791760605864921497911300) (lf 17046683655) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 123158993305676) (lf 7449485359) (lf 7449485359)) (node (lf 14295802005) (lf 1130512368456482842) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 882793498230161434) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 102264782405656) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 8043645209526441345082) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 138001997414448) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 891813892429758502) (lf 3178801) (lf 3178801))) (node (node (lf 981886983952621706) (lf 868392) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691389089) (lf 8412670172889455689804) (lf 106115691389089) (lf 106115691389089)) (node (lf 65428391780391) (lf 909815094786473992) (lf 65428391780391) (lf 65428391780391)) (lf 3375461)) (node (node (lf 125355869642884) (lf 9150503889449974857772) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 1103492968507588616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795)) (lf 1143997877296545816))))))
set_option maxRecDepth 524288 in
private def p33492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c5fa804b0882110c0568f6708560ec280fcc730322313a806ccf5201a32ea7e1c0951f8540361288ce48d771efc35d49978c9a0a443288371058e40340258996a02b068480a8c88a03b012c0545015834240546494feb80ca3faa80dc13901013f1603d80bd1f8a1a6a80ac1ff052202548049013202a06840d381af01ae196c1368251012a193c808895b19514066148806f202f0b1c10c5015852201bc10c82c719c9404e32d8291012a4024136801d201a030c05446d18f421b42808c64f0b522834635900f897a32b2806c65b05220254804826d0ca219341b882c70e7602a24cbccbb19ea08a45fa473b8cb6194432680c301ce1cea4c8c6510c9a08bc4cb85bf1321402e326896712d616fc4b250098ca2077c12650078af20f9a7fdc06b009602127ddc2b106e640021b5cf77053107fe1b581ff0cb609b41478cb11fda3462401c27b00ce194432680bd1f921acc1b9868906d21b8c158820a86d73eec1b58fcf190e3fec0ff826719e23464658837f1fa631940c888029fa3193c3268fc9143a3f421b5cffb1a0e01541b58ce1044e301468c8f5719610dae037829103ae0dac10c50058322049a801c29105c1400614c8f7704153ffe3df86e09ffb01ac0404ffb9fee07fa7fcc7c10d993fde32d865104e209d404c828f1fe53fd613a8ff383b209327f8c7bf0e5d3fbe3e086b083ff07fc68c48458cb61944326884483ff07fc6588fed8ca219340d0837f06d93fae07b8fe9817a1acc3448fe78d7e04a27f2c055012a03940544fdf834e3eca0ffc1ff1f5e33c406280cb1a0e09441298cc718563f6e02a80a89faf03e409b4fd582b60202348c12700f61aec3df869a83ff34646838fbb03fe1a44328864d03ee331c1118ce11faa0b1c1b84fd583fe1a441488ce11a0e088c0fb8cc69f7706846584faf8ca23d7e04c8fd492b7108c2064803900603c407b8fba900f026c7af480380ca1944326836906da0ac413b8291025a338436181d1041608ce34686e683ff193c2fd85f112be3ebc0ff81af034e34f464384bd1a7608c67be849a83ff3ebc4b3865112b6201c7eb8cf1046208cc34889cb0b6615544008803100a193c4af864d12d607fc2fe85f106623f6c1b4836d056203141488ce105c2341c10586e30d121acc7ef80bd01c2038c6158cb1180a3f8e0b08fe1809602027efc643143a0fe433985ab1fbb1f543cac7c70f293f6e68c837f19613ebe328895b100e193c4af81ab1f963eba7ecc6e7017a1a3435b4fcb8ca2193c7e54fd78ca23f5614782489fa33d0469e41ff99623f44643819118ca3f4c68c41f783ee00740ff4fd38ca21934164837f06d13f460c78fcf8ca2193c0bfc09702fd3f360e8820a9f9704040c14fc985323f1e05e86ff1f8b1efc3574fc380a602a250ec64f087610dc69a8f7d1a7527ce34c8cc690831944326878f818603141b8469983ae0862349c47f02351a4634886411a311a46349864d144a288432183310d3230144b48593143a155c30d88410f1e1a443eb866e90833f0c2c1469990821a6432d86510c9a27ca349c64d0c860cc47e086930c2e164c50f49f3810e02140b3816301862116062873b87160db234cc5f90bd2013c02885768d270cc43218fc10c9a27cc51188450c6e1ec43dc86990d261e2c39d859312d6287c2ab85831f8630142fc85e907e603b41d98085009e15da7e1c2271a0d3f0630a8fad0cdd3efe00f803103e93ef60288f429f773ecc6434fb98cde3ede3e886990f871f0c32b4fb581d602027d9c6510c9e3ec604b81829f5f05bc6434f2b8c2a3caa1b5c2c71a310da61b580d506d11c3606b836c8d2f1a5c38641e383c2078c3024fad8fa21a643d886369f5713cc29d4fa982620b827d3c6170c6d3e960b781869f4718547cd4fa183ba00ca7cfc61d0ce11c7e1bb82bf0e3e1c1e3e987069f3b1d4c3e387749f3719143384f9989fe198a3d6c7ad0bc93e5e36b87558f6e1d52364c64d0c4219e234ac6950d911d763e9875c9f2b1a4438582be9f27130c2f287610f6e1eb27c8c6051f1f00b401785629f1b0a3c1224f8b851a091a7c4c5391f0f1ed43db87769f0b006c01783d09f0702640ec828f048d3e060ec82650489125624c849502153dfe3308501038206fc0d083829efb026c22383a708213dee08a802d03f53de614d8f778dc21efc37f43258ca20cac1924f758ca20c927b9c64d1ee30cb43314f6f818e035c0df4f6d80e218bc1f74f6b8e6a3da63d086c08b1301c4223858587de16142c486049ecf033406980329ecb18242b68f638cae1e0c3db87c883bb076c0ee86049ec3026c6018f5f889210427aec6411eb705942584f5981d6067c0a481bc9eaf03ac035816101013d56075806b02c6020a7a9c1590961071e06080cf038507060e380c303813d4606a81c29e9f19343288b289e9b01ac0424f4b8a9a198a7a4c5410cc53d1e60084bd18053cee04d83a11e753d162218071073e0fba7a1c06b01da02127a0c1a30a8e111429a4f3f80d63cf607680829e77107c22084089e73130432b875d1e6f1f4c3e14f358c0e18e42b48f338f661e063e387809e63140c3314f2f8c9213ac1fb84c69e5b139c2614f2b8c7219bc794c7b11e4f1f4c3e84f25821205f231ec6070c793c8e30386190c753c8632582a306660c0a78fc1df051a088231bc6070c6d) (ReplayFast.packedGroup 6 0x193c2fc85f10b86323c2d488051ef23ecc016801b03ea41e44004f79a0b23122402c1ff1f5e080c2e18c8f0b52063c10085f90be2265c7bc8195195a2f9c24c822710093de6100864f0bf217c45f18c83044e3df4402c5912015170e10181ff1f5e3f4c7f680cb01b2170c814901e8b8709ec10080670c9e17e42f885a90b86089c400d00b0af217162c88f7d1ef1170e0c7864f17c230040c8841117c600bc7d9420383fe09ec0338faf20c226d409c90770406170c113880102c2055c5f08bef17be02440e880f3024e1b043d086f70b8a08dc831907a8b8b019c35a86e5017a171410848018b86088c11389b50c9e19445f390731912056c6198fe503ea3044014802d030241aa2e1c9b520ee07fc13d820100ce193c2fc85f12016259c40285910b863df47e3907b20b605848454203a0ee07fc13d82010c9e17e42f8864d0ca20ac41b4837306fe080c8058967100a20042c8905b1efa422e2d48ca88407194432682b106d20dfc1b988411f5e088c1138203211642345f7902b19693fbe05e8fef0de54236048827b00ce404c14e85c30dfe08dc378c7bf0de1422e070905d18223f9464450778c9a274a609d0771826305a844c0e5010142160278f3e9e7b01ac07680888d13193c6768f7d19d51a06033827f017a1acc34486e30d5e1a0437f9088936b3f8c03381ff04fe1cec32785f90be23cf4842905d17ce089c8458ca91efa1644653843d0b0220944da8803191e26447e3508b80ce09fc0498439017a1abc35986810d121bfc371908b191e200e04c828f0ca20924126824f0392200a845c06704fe4226328864d1f9a0ac41b4908786e60a7a842c1a11fda0dfc06281bca107019c7e6820f0b0233aa840c7af0dc541fe07b9022a0fb038c0708bdca0f7038c82d85a9180141e6111822717d541de12d825319693cf679e81a120eb0dfc07581bc9e7b01ac79e90738036012c0268fdf20e33044619906b830a31aa830c6510c9a06ac1648fd310820dc406580d9051e4184647469f8f5e1a7a830c99718d601b43278153026e006c0178081082219443278be71952089c2d4899302de26ba82ac64f18023df45fe503180ce089c82a4fe38e763f8c7e98c8c9fc71cec8188fe30c9e19346269061033232347a08cdea0631944045808f012231bc66481a720613f8e06e80e3191a2fb40358fe2a0c31cec626906103fe41ac13f86510c9a32341bf836920df0ac4811408780d60134043506d80ca04a2835c64f087210f4834ccdd1efa336a811c06520453f8e07180e117da3f8c60a506181e203dc830470f8fa61c3a833c0ef20cb153c0e2506381c603844ad8bdca0c33f7c637505f81ae0dc2612c64f01363df42068423184941760718be6a0b73ebc06e80e301c2323c5f78c1700d63f8a814c1a71f9d1aa681486a8a0b3064463550578de640a6814829a982709446095055807201ea829c6510c9a17f42f881a11fda0b841b8505199ba1604698504f8f821aa27e3cfc705353ede3278c6f190616047be8c7e9e6f179432b8f370f5119c67db8670a09b181c7db8fa28293024c0a48067093233bc328864d032a413405e8fc90d660dcc34483690dc60ac4107414980da037407180e1191e2fbc0a48c16a09b06ac24c8cef097a06540498067049e1a1405e80dd01c603845f7901d182d1a16127809300ce194432686b10d661a1434487410dc6083c10682b1002621041b883fd0196104c04f80af182d3f863e086f2829305247f05025a04a1b8a825c067206d3de666e8c01206e038c7bc50498d5e1efc353501d812a40724adc44112b51a3e21c843d1a611a3639c80bd0d1e1ae2002c6e10dce1a04346869b0e6e0012823c689208b1acc05e5043817a1abc35986810d121a6c3998005800a01fa820c7af0e6540fe373876f0e6d40f6033806919b540ee0e4824ca07332b47e98d14a06f074410650358b0240ca4adc0950c9e256a819c39507cd40c67d9828f005a0932817c64f087210f47e5cd031efa33fa4cbc0971f9525ae7be8d328e771cec7fb8faf03fe265c4b58ce499eb193c326843f1e8233ba60ec0f101ee3f7c639496b83fe1cec4cb8c9b19ea07fc39d89971fee0a44328864d03420dc415882d512d63072816c07b0002049a815c04f1e9925ae8158c54900319344b3896b1002170c7e4502b80de40ac0c880f700ca03841298285012240b407780db0866408a816c09b107e16a4688502b9f9e31da814c7c10e0133d60ff873b132e33d280bc09b2023110406d49979fee3ebc148806f0ca2193c32682c71fda0dc410c80c901ae06bc0d3803103ae10446498c8f19524044128825318251cee148806f132e075c80b873b0342326a80ad0150179409e3d786bea04b1ebc35950158d6a3da4093473b85221cec4cb81d7012a01bc328864d06e2036c16a821b0b164052811c0bd0d661a2435f812ca02b17ec2f884450935404e05e86b7053a1c163468704a01b40246428199188940260c8819518c5001600283e2800f09fc32782991f921bfc003806500d21a046278c5d0de23df411b85a918c13d9e047809118e5265e1488095201201bc0ff865b0ca219342fe85fb04da404c80a836d06e20dcc16382d50e76036c7e789971f86042c8068ce518aa33d463b828503223d9a810c5bf13993d9e0478433012a17ec2fc80651f92)) (q (ReplayFast.packedGroup 6 0x6d448b807515852bfe0908c3301aa193c2fe85f10bf631bc646905303460b9466a8cdf15fe430460ac64f0c9a194485f833306722c6a57fcc8d0346337c7d980d50242414c66a8c3318de023c0c780c900c6194460a8cc90492093c66580e304fa404a56ac64f0c9a194456a8b51067a2bfa60ac0d5024232348298cd50506068c66f8fb3199630cc637808f031e030c064806301c6404c127825304a230547ed8cb2a18312f41188cdca13f018c112803b00f5426634f8702a0b7035406486510392074482d502fa05e341a636d099186730cc0d48997211e427c86090c318d9430632785f10bf602440499093846233b2636d08f033a323c0ce899718da433c84990c1034e063c06480630c9e19440c080f1024e1b043d086b5219a02f2867c19d216301cc85850cd850609e467b509f833a06a46565093a12630ce619909ea19733742d48ce09f67193c7d95007851633c265ad08f0d3232d2110c0d701aa033c064864f1a423df42088d1f00620e348038220a1270ac40d4899701aa033c2f885fb2126087a34cc0d5019e1a624f9c2b101aa033c4f950c981ae035406780c900c6193c7be841118ba00c41c683a10442316c2bc90c787e20f8a862c579043543064cb8c33189a423c627816b05d6035c064864f0ca231942d48c61082200bc0c04c33932e30cc0ce8c48986706740398c33216341746494c33833a30cc846c227192530ce858819d132e063c064864f0ca243041438691211a30ca81dc0d5019219447e6820b205b40ec647469180c640b43b786e70416003c0018690a05b018c35186c32059430e21f8a1ca04b409410750c1834e067464f50bf8c9e19343288af1066e2b1a85ecca91efa329a85dc0bd06861ad485bc7a10e3142c685890b6a173089c67b50b7833a265c62450b5817a1abc3df86ff053d42ce3278437087631847be8c5ca16306740d382b7193d42be67b82b718a142b656c8b02a1571adc11a86f98ede1be2854c651196e338c7f9c0991fe5429e64382ff19e142960ec82708e731c7439c5049a09202f2851c05504ce07640fa50a18d6202f284fd0291919425e67182ff19ed423e04c909aa11b04ec624501983ae406283bc185183d418634f86aa9fcb0bfc11a4fdf812208d2175cc2f05d60dd48458fdf03f6265c2fe85f1212e033c06a81a705ca164c10d4fb58c0e4232175cc2f205230bc4cb82eb012e422c039865b0bfa17c47da8fe520c20b9484d826ca0c3196c0d38801051e09b2175c2eb185e422c4bf807320ee427c7da8fe505ce41841638cb3044e32da830ccbd20c232dc14a8a62a0ef30bc845837503ea3f7e4cb85fd0be200b40eb8fdf05c91ed614a837886eb025c3278651211d0bae83b82eb0c0e25fc1148c2f211601cc328908d0f6a1edc391909f1f6a3f941738a4f14c60cdc1ba509fa05230ba175cc2f20520baa84ec65b04e90bae617908b00e63ed47f282eb1575426e328909c9fcb265c2fe85f102d2201416f4c339fca30ca84bcfcf185d1c463e387109f6b30bc488899718db312409d900b186530be635909718da30bc84d8be300d601347da509b92fe425c488807914e9425e6368c2f02be31da83dc05902291ab63b786ac98db31b463b816518d524b68398722924725544918337125931b66368c770c820bda636d08b12fe31dc84d8be320f631b4035865b18ea088c63782c7070e03ac044507ba1362f8c63b907b212d42760ef828d0499425e32d90971eae0e1a84dd08b18ee25fc488813b188a0b346379099844e31d284bc10d0cb217a42fd805d090224440878a92a12b0fc463e46398c72195c3d987c70f891bbe3d386eea127162c24d508f80360602845ca39211e422c326833d157918ee303863aa12308a4636508f8ca2293a845c651149e422c51c508d8c2a18e27f1cfe319951d7e3e3875ea11741dc8468abb0c86423c7cf908b0fa9423e3278a9d0a1a128c553508d8c3a190c30386390f66422e3e387111fa541ee1bf8c6aa0ef193455e50758b2e2ad2839c7b70f6941ae35b80bca0d3181c30a863b8c76116c27487b308ea1d4e3e38752a0b709346734ad986e6194456c905b1e9d2d5e3288b56a0c3193432889e514460cdc4f54b5795b22c0a57cc0670ca23f34105903b18e52b663268ad906660cf45ab4ad98c9a2be419b8ad8a0b70ce45665059834e0dc2814c19d1f9d265e0d28996a017025c32786511fcb03ec0c04fd385460cf41824f4781ce3f0a3e8c7d30fa23e8a101c20312ad211663985a91905080e39d820319a6088c1138cbb17ea40ac06180eb1089144e7a38be282e305c42898c84983b01946778c1d033204b2101c2031fc53ece21d843720d13de6326865103560b241b84f6181ca4072402c0fb1fbd2006326865106e20b9c1b645c380da06ac7b042038406063c2e1806b10023ecc00d88050406170c400818f1f6600bc04b864f139e07fc7d78c8f0b5232a4420c44108212006035818f1002006c4208f79029e3d8616481369083058483a480180d62002402c1611f6920067ab8f79029e0b2442080808b87080c05b818f04f6019c7d7864f0c9a19442e18a0d12ce2794511822720f205c42898bef17c607447d98237005a006c01780f101f61bd40fc8f6117be1ebc2ba8c010d0e2fec1c880470029170e101818f03fe09ec10080671f5e) (ReplayFast.packedGroup 6 0x63c06b80c90c9e09541ce859f0b52169c1cd80bd0d661ebc39985e90462320c7be841118fe199e1c683a1212a0f822f4c39b01ae0324031864f0cd616fc2f481a319523df42088ca7071a0e841f183f1194517a606b80c900c6193c69b8f7d082234cc1c683a118590e6e3278985087e0e6a118c64d05fe19443278b1b186606c48478f67031e018c2f886430bf602f435986b50f5e1e843998719068a0ac42f48bcf033e068c33384ed057612ec1188d36979f423c32d864d0ca21a64644826d15b309444f346678362432463042bb85760ad479b45e981ae03242f4864f0bf21934328860917ae2c8c34c840d08220f0c2bb439d9ece063c32785f10bf6323c6398cf5033e068c05e8cef0d6a1e843b58aff212509567b3818f185e2b641588255191e33d40cf8301a0fe313a12ac18f0186032432782ff1e9e19a4335825506021bcc3e086b1017a26141cdc43d034625aa180c65104720a544c942558c9e194458c8643087212dc25f80bd0d621f043798741047608e400981d503a6093c129825507fe3cdc20980af179d08868478f67031e193c321864d036b42fc64f8c7917aa34946738d23033e06d462b80bd01ee1ac43e086cd0de61d0411085a9097a100c1cd84011782004c0ba839d09f2199c11b830104aa3cda110c18f036a02f435987af0e6641bc110468f8d1e34d421a8d3a989b1abc05e4c4b92b63482568d0cd04fa339a288cf6718e6074436041b58c9e10dc21d8d211efa347a0d8c1b1035606d41dec3bd05120a2c66a43bd99c20a1c69241b58362067c65883bd036206ac2888c330c9e06d466f8d23190a2b4467782ff189610e421e896b92d634da625cad119de07446198c85011e063c06b80c900c6193c05e86b10d661f043d786f30e6608ec2d48d371efa1044699838d07421604616d0c71a552b466198c85011e063c06b80d5019e0324031864f0ca2093401881c903b210446628d37044a10e436085790b020fbc69941b5877a06c40cf818f00c610fc0da8c2d011e02f435987af0e662b4464680d5189a312c1138225215131360cf80d5019219448164b51897a2d42625c43f031e018c04780bd0d661ebc37186af0f7e1bfc32d81ab033e0e1c10582b1189a19ac6258ca9097a3052626c0d5019219446738cf70492093c14d4c4b811e10fc327864d16a2423425e8d02985b06c40cf8c3318d506d60d8819f186606d46354aff8cd612f428d4af98c9e19346738ced0cd612f45de4ad181ae035406480630c9e19441fa841100620e341d0824d19d233245638688836b10fc1de818f00c6023c05e86b30f5e1ccc0d8819f0356035c064864f036a3df4208838d0742018c6468ca719462b1e2c090c68e5f0ae41598f36836b193c32881b5193d1c5e2d48b18877b06c40cf90b0836b32a417f85a9097a2c620d8c511036230cc0c780d50192018c3288c45189a318c04781b521660ef4627824d00620764625822518ca0a2438b86c101c6314238bc0d7019e15e42c083ef18b91b067ec820c877b06c463281b1189a144463190b31866311406a864f0c9a0ef463084bd0b522f043358c5720a631221dec1b51866311404780d70192018c3278f7d081a104462e8413005e007c1c683a10b02316c01e83f107c61cbc39887bf0f821cac34183bd002a11bc07a8c2d189231540ab81168a2306c40d681a3189106d606a80c90ca207240e8824d189d06c62fe85f102422bfc2888fb306620b940da82b720761c5c07b828706620484619818f00c61b040d88d05158e072c7ed49858c9e10e421e90bc836b2bfc2888fb3056e04842fe85f106620b9481d871700c6038c0da86c1130a34f2360c2b720761b0438b4985811e0a1c3288ad119de0bfc4c24ad1831e035c06a80c90c9e194412682490062093c2088fc9087234da0dac063050e0adc81d80e30e2e023c619818f01aa032480981b515a219ac21f90ba95a319447e890a7049e092238bc2871866063c06a80c9112a2be437187af0e2e2b441a1503b9866089c63a82271926089411382b7050e068c6368ac781aa06d417f90a8836b193c32881b5158d3ece57f903b217230cc81d8c7915fe048406a90bf1f66144482d8d25186631e40478121031e10fc84690aea16b16a4673508d8512018c07190b49eef3ddc14f503b81aa048485f8fb315fe414c8468c3318d6023c0c78c9301c632c4649843f10061a046474511824230cc06a8511207631e48298c6aa17f068c0d78c9ea077144457f812101aa40ec1138cf720a6324a81dc1210a220dcc2fe85f120760b9464f8d0d06e6059432082f08f571f1c3d585e4a0b7416c07b818f00c642fc7edcfdb041542fe13d8cf6a0772bfc09080d50c9a194482983690562404c13d8c92a027018c07b818f20763f6e373876f0d8604b27d9cd2320a632b2288caff024230cc2fe85f106620adc1728511112a1b04636898c8d5b1ab4373498d8c9a19444c68337130931b61138d048d830adc14381a301ee063c031812d0d821e84372908d2075225664281a318d5144615b82871866144444a8ad18cd6321a44ac64d112a14240908c33031e018c32785f10bf6126c7be8c83086e2b4405e90230d66003c3d786e318da082a568cc3301c631d2288c331024230cc28481b1217e05bc0dac0f7011e063c326865115a2144428690231592))) (q (q (ReplayFast.packedGroup 6 0x34d46838d2f044e00f41f8807e846305cc04d90c3032a023c031864f06860aec037908f143a0e6c05e8f3b088233a411884108687026c003865101ba037c5e9824d0046404215dc331077a193c0b9809b2186065404780630ca202f435787bf0d4e0aec1a184bb849a00c442044b5806e02821a1c66b0be2193c0b98f7d0bf216443268651143a33242c0816f164d0aee04d808f0c9e19446788249049a093c01881d9081e331c2098423007602846154173897a430c0ca808f1a760d0c0b98ced057634841488cb519450aee25e817319da0d0c13b80c51a762f5c25a84bb21860654047800700c6190c326865105fe19ac594859f0b4e340c07180bd0d6a1e8438c876b068a0d041b98ca91a220aec583814b038a14dc28c4173868609dc06280cb097a34ec8618195011e001c031828f2136348466e8d030cd6038c05e86b50f421c640b9834506820adc1b98c5b160d05ce861808f032a0d0c13b8063097a340c07180bd0d621f0434180cb2136337469d828f1a4219ac06c80d102e6146c2bc90511e8a34a401e83ef071a0054104849120462c1a28dc0bd0d6e1dbc3d185ca868712f469d84b50976430c0ca808f000e018c62a8ced050a0d0c28d8d21196a02f435886b30d6a1f043d787a10de61b8c38c873b0e5d146e676864d0ca20bfc33588a7114a146c06d4343897a34ec62a8ced050a430c0ca808f00c60d0c65a80bc868712f469d8c5519da0a14003864d0ca21acc3d786e3068634841b882b118ae1cec66e43438d6a1e8438c84431a62031c69d8285032a0bfc335834106860dcc62dcca91a22052c8324c55897a34ec8618195011e32d462a8c5a996b038c6814ca399ba340c630c2270d011cbe14280070c9a194466e872f1a420dc41588c568e5f33740e8828517ae0654047864305fe19ac11a823b068a16dc2d3872e98b7018c32880992136093466e8023006207240ec828919860894360857907de414262bc0631f9a089c6814c5581a6033425e8d3b21860654047800700c61934328909b049a337401681c903b20a2466180bd044a00ec35786b30f7e1ebc34d86e300f6082c09c82b1026e0dc458382b71a4130ce34f86f4979f089c7bb8fcc93e7018c21d904713e52c2607180df183527ce03187330dc60f8c1f88cd919f60744113820c80eb12f40ca808f00c62f4c6718689199233a406f80370876089c1f8807501791da61f881b48443193c04d8411004a088205ac6510132093401180b48a3703bc65442218c9e026c094840c816b196c32880990492093406d81d9016906c612882028253114c06d40b581d209d203ac6b30d3e01fa003cc33000e038c63a800701be035c3278651179e06840d18221184a315405a80751a4634dc69e82ff0e2d01d605a8c55000e037c06b8221184a2f3c0d0864f0c9a194428d8b19163601d433589f280eb146c0c78c330362423c7b38c55179e067c0d080b5000e1ae436787af0d7e319407b80630c9e194409480751611146e5e781a10362001c071908f212d02d60d88007211e33c45e781a119ce068c677866b033e313c07b8c55016a063c031864f0c9a146c3b48b710f5e01d47f34c558442035c00380e301be30946818bcf097a001c0d18c5181c63412110c221179d312e4ad8c28985b256c6154343868634da5eacd23183e12f46254bd399de305c25e895b19d92f3e85880068d73319469280f705fe05d212acc5718c209541ce42398d7202f20eac4ed05fe190c32686510b5212f425f8255165208e411d83ff17b219a40ea4b0798c612f46304b038c9e347c6918f7d097a348250ec689097a33ba4f9c5a91a412256335851a908b104c20646998b2607ea2f4c2eb07f72114643439d8b52100a1cdc283200d0d0e28483db0be217ec24d42318d661ebc399838d0062018c1f890c507c5001e0d8800704621cec67b4231800e40bc0d8908f000e338c1418c3318ea0bfc5e98f67031e018c32786430c9a194405e86b10f821b343798741046233fc7be8d0304aa341c2d48b29163208ec11c83ff0cd212dc25f81d583aa074c2de8f3684ab0a0c17f8011002605d41fd823a8463001c649822187b617c42fd819f0346126a0dac0632085001e61981b1211e3d9c0c780630c9e190c326873b15a206d411081b1211e1cec5688c331ece063c031865b0c9a194412a8231017a001c3598c6b191e0e1c3d782ff160e2c0c39985a90bd108c621c839a800f068c0d8873b211e2b44110825518663d9c0c78063017a1abc35a87bf0f421bfc38c80070cd6225467782ff067e0ac434c82311989001e61981b1211e3d9c39d8ad1031e018c05e86b50f421c640cf82210682001c62782ff1889001e61981b1211e3d9c39d8ad1031e018c05e86b50f421c64110834305620d0435787bf0dfe1a6c0cf82550cb6001c65a8699007608a4136829900f6304c09d8f47186d001e61981b1211e3d9c0c782ff05d608bc34c9091000d095661981b1211e3d9c0c78063196233c485381a31a7a287405e86af0d6a1efc3d086ff0e320cfc4f982318452094414c42218362423c39d8ad118663d9c0c780d70192018c32782210462321c65890a7033e068c6328d3d01ee287405e86b10d661f043d786cd0e6605d425e8d3b1efa104469a838d07420f841f88d2e8463018c61981b10e76423c56882211ece) (ReplayFast.packedGroup 6 0x194456386c10562072460a824b049e0a6215dc845011e018c1de80bd0d661ebc37186b10f821bcc36686af0f7e1a6c2bd83db09760aec17f8cd50686089c2c09036857717c42fc859100ea023c327864d0ca22c6458d889d02ea2c5c00780f50b7e08d462182bb049e094c02d8c2b17ab03a405444bb877a21142bd808f00c6194425d8cd519ce0d0c11380990b022ef63608acd8392092c1278fc6897701d4422808f00c60ef405e86b50f421dac2bd8acd19c2332434084bb1777225466f468181b21104340839519b92b3603a85f10bf20f6c2c88845011e018c1de80bd0d661ebc37186af0f7e1bfc2bd8651044e2b3404c8fc7053e093c60a824b056207241054acd87b6193c326865119e2420c2c08b17067a2ef2422c193108a2b322bdc075000e193c2bd8d070afe33fc60e84431416338c2d48a9c94170a3c05a457f8e76332c683865b0c9e17e42f8865107b616042c88bbb162e26b4112857f045a16a41178d031416256c138457f99c60a3c854457b811e018c67b81931a0e0a2c05e86b50f421dac2bd8cff19ee341c0c9807509122254682457b99ee064c04780631a0e0a2c05e86b10f821d0403a80070c9e19342bf908f19c62f542bd825c8aff15fc5eb469380b61a4a60ec64f1f951afe11386be97b312440a38c6497af0f6c2f885f90b22193c3268cf71996341c682866b0b022ef25eaccf71652341a2d3c3bd0b4e07fa593c0d9019a194412682490392093c8004b25888a2c945938bd316521c5a5e9c4431a3d2ca6327864d0ca20bfc3358b1a964f110c69a4b25888633aa583c0bd13261ac238bc64f0ca234cc6778d3d1efa0bfc38b8d3684bb01d40478d3d19de097469b8b03872a0e72566c193032a348a0eac1d519dd2b1e81280bc943b0a047e649f38c9e026485a88d493731cc44c9c7c10e81103604d840c914b018c05e86af0f7e1a6c03f80030d812116327864d1e82327a420c49d07a11da6327872f81361042395c5a915991c66327864d1e82324a0a3c193011e051a370c48919d512ee003864f0c9a12ea35bc48919b51a0604c86b10f821a0c35787bf0d36023c0318651049a007401681c903b232cc01d8229002a01ec03f80f502720fc461a869319b105ce1ca8063017a1acc3d7873302e506d6145808f0326018c05e86b30f5e1ccc6768cc90d0233ac24c81b48d03018c81a407580ea15fe003864f0c9a15ee22284bb8a8614d2110c27d050e332a0dacc4f028f03dc15b902280eb193c03a81471efa34cc0da84bb04ba348c11090392011088669e8221050a10f4047806303a2160463686c084bb12ec047819304b912ee06f8c4a84bb34f4142864f1efa34cc21e809b00c602f435787bf0d4e34144ad8441073630a20dac0751a7a193c0a38f7d1a6610f404d808f19de426c66f82890b0209740ea8d23032606d212ec07518a106d604d909b19be09743278f7d1a6631b40da425d8c9e3df469983f11e7634aa0a3c07518a2051a0b8c5811649051e03a8d3d1a6e10e40a38d2303aa33bc2d4817104431cec66f417180ea34f40ea8cef011e05ac32686511a0a089c4dc868102e2264a0eac00700c61934328809921360a3c7d78cdf049a0dc41b6824f051207240ec82b106e63314112820b0dc21efc37f82991a09051e03a8d3d0872023c0318193051602f435887c10d9a1bcc3a08147211e0754677414780ea34f421c808f0326018c14580bd0d621f043798cdf028e33bc2d482ff03a208ea0a3c07519be34f421c808f0326018c25b84bf1a0a089c0a341738b020f9a0a3c099051602f435987af0dc62f6432186511f8e093c12581c903b21b041058cc50afe15ec159825d1e6d01d60b980750442051c25d80df0e762f5225dc07502e608840a38343050a026c8618195011e018c32780bd0d5e1efc353873b19ee1cac5ea439b84a612ea0a3c195011e0bfc1cd809b0c9e051c06c841100620a0c8618063017a1cbc35a86b70cd61e843b787190f460d142e582b100de15e410e472fa1860a0c03180bd0d5e1efc3538d070136193c616872b84a6110425dc845096908860b9839b02e601d4110872b0686026c32780d908220e841c682771efa430c0ca808f00c602f435987af0e661cbc25d89f30b021afa397c34300c62c0c66a8ac71a391cae116833105251afe7f18cd289770d0c68f8cdb18c233fa110c173028f001c220822080eb193c0b98f7d000e17c432686510bf6051c03a908f19ce0a441b882d5093501d60a3834302e6026c8618195011e193c03a84bb01b209dc14784111606335467b83a10b02038c11387691a3912ee03a84bb02e5169e13f8289199512ee327809b0ca212ea1a1c1ff1a4901d60a3817321860654047806319e23324673828900ea0d0c823823080eb33c4664828902e6026c32780d908220e8403a42318d7e001c326865106e20ac460e8c4f1ef233920a3c1730136430c0ca808f00c6196c327823101b209dc2068411082600c400f838d0742051c8478a1d19d2338c01e83f101c62f4c05e809d0d5e09c43df86a70e5602841df8c130aca07e20a3c1730462036413b80d1028e0e6e4ad8b08828f17c432781731efa026c20883a1005e430c0ca808f02d6001c03185fb017a1abc35a87bf0f421a6c38c82bb0cd6256c0b783450562126c09b814d028e41c215dc06319c2)) (q (ReplayFast.packedGroup 6 0xc0632d82710c9e194460d8c29097a278460982eb05fb013c7ab42eb8cb617f42f882dd070601ca041c4a501050aee2d490ac8307001c327864d17da2f84602851318060adc0c14299800e2f9a12ec2ff0e5505ce0b98cee84ab0bf43348f368463111406d41d5a09202820dac04d009641c20c1c66b15e105c61fd8c2e81eb001c32785f90be219445f68bf71802301417f85a91632144c24c859102e22ff203acced19e210e466480670d661ad43d787a10e661dac03a80f519dd01d66768cf1087201d4639417399e217e42f88ceb0b2206d457c40f5893233ac1ca81b507cd01d657f8ce68023012c8444007800e1cec03a40078462060c04d8173016602e403a8011000e193c326865118de31d40ea8c73051e0db41b8824d06e60ac401880f5082107560088c7518de089c32781831efa0fd403a82eb0bf217c40ff85911f6e26444b2895b1fed060e1188173016602e403a8011000e018c326865118de31d411381d501323ebc147824d049e0db41b881c91f7505ce0038fcf000e01d40c18255046205cc3278f7d00ea004403185f90be231bc63f8c75044e09ec0ff8591087a16042888825100505ce0038fcf00ea05cc00382558c9a19441488371058e004463b417382e6060e11880e3002231d20b9c23100ea0cc40088c75190631bc0b98439068505ce11380111906024c03a880303a901d60088075046231e203ac01102e6060c847825500ea193c7be809b0022001c2f886510bf609741cd8c7e84bb193c7be809b000e17c432885fb05320c04008806304b90a660088063132e097663a8f67190e038c21e80bd0d661ebc39984410cce1da20c1c1730022060c03ac0750892123412e41838442193c0b98f7d01360fd400880070ca20aec60e8c7f19b6038c4cb8183044e03ec14c42bb82e6193c7be809b000e17c432885fb05760e6e4cb8301830600bc208844909350aee11083f50022018c6438c7518de3edc21e80e3044e11043b483a118fa0fc44528005001608320b9c2bb077a05cc1188011190e075463a8c8318fe31bc04984390602065c03a849918890c0611380e3013200440318651017a1acc3d786e30922311415b8acd041505ce0b982bba11e08c40ea4173877a08c41ed868f0022193c3268c87190631bc0b980751e8231aa0b9c093002231d407181728533317462082b702761a4212ec011000e193c326819700ea31242a2853484ab43345688ce28463001c7e741d5802217a20daccf10b02332203bcff10d3501d60cb819b18c6265c6424011800e193c03a801101c606d4584895b196a07fc2bf8cff0886282c67185a9135e01dc5b641b580ea0044071864f0c9a1c6467b8d071a0a19ac4d9801100ea193c326807716e1052612989e080e7305456a40118022193c32690c300e610f421c81491e8226120a4c64f12d501ce327864d1a7a3d04658401180ea15ec00881ff0e76169c0a486bf00c601cc32785f90be21934328898f136626bc2df822f0b5217144d6414980221cec2d381ff0af601d4047816b000e018c32785f90be219340da8a0b1992089c4d989af0b7e26b42c883db0d12052480f80bd0d0a3f1a0dac0110e76169c0ff808f00c611140da80bd032a07520dac0070c9a004432880d906e20ac41b683730af6110c222873b0b4e1acc3d7823101ea1a0466d40f580c6089c59340b580c62f3a008c57b00ea023c031864f108a02d48478ad1017a1ac43e086cd0de61d040da801101ea0d0c68f8f7d1a4227cc2d4839d0802004c2098237049e094c60f80e9015d03d65928ad1108a023c327865105fe2c6444e8175001e03d407b8235049e094c1288c2504ba095459485a90e2e12646984011836a211404780630af602d48478ad1017a1ac43e087410d5e1efc35380750c9e00441a18b031a42026c4ad84410736307a008c1b5108a023c031857b016a423c56880bd0d661ebc39986b10f821bcc36680750c9e193432882ff16322c6c44e81750022003c07a8235049e094c128825d0b7e0f9a12ecc431856331c02c8bd4836b211404780630af602d48478ad1017a1ad43d0876b19ce33940da8cf100ea1b8444a8716836b02d48478ce719e2211404780630af62b4405e86b50f421dac35887c10e8201d432d864f0c9a097460a8ad5070e3d040da425da11e023c15882cd060106d644a825c816b21142bd8075011e018c32783bd017a1abc35886b30f7e1f043d7869b0dfe1b3437987410dc60aec05a81b51a3e33541a18f7d044e348481b839d0af20e447a28d1c836b01d41168b25077a2114047864f0ca20bfc58c8175001e08d41298c2521962114047807505fe05d400080f10ca2193c44d864d1636001c03182271f9a40dc03d82b1162e04e409b86b8816b0aec422808f00c60ef405e86b50f421dac35887c10e8215ec03a80070c9e06d468f8bd319aa339c7be80b5044e348406282991e8a34741c883fd0826115c24485370a2a348a14cc0990ca215e45de41b5857621140478063077a02f435a87a10ed601d40da8ce10d6e2eea0dac2bb108a023c03183bd017a1abc3df86ff0af601d4327864d044e06d414c84bb13662c5e32786510b7e2c6419b829e89772f6469a41b5857601d4003864f0c9a0a4c678868919d62c941fa8071036a1c5c33588d901b603bc6474299813202f435787bf0dfe) (q (ReplayFast.packedGroup 6 0x4012321c0e500963ff22f4c0991f15171604c8f8c8b4f02647c0440981361022058c095016102b604a80ac843301bc10c440b8136102a207c09b081d0876037821c843701bc10d421f80de087a126c0990499091604c8244848f0264123424981320922125c09904951696326867c8aff193433c43218ca20c822bdc64d0ced15de326867a89bb193c26e44df8c9e137a270c64f09c1136e32784da87df01c41f7413780da04da044c06b011102ae04a80aa8153025405440af812a02ba2a2c60f0aed12063088480864f194419343238ca20c8a18fc651063d145e04b8f2482fb025c0be417b812e05ea0c0c0970301138e32784e2897f001c82a44bb81da40aa25bc0511ea910460378f1e8803001c60243f9800e300a1cdc00718010dd60038bfc8687001c5fd4301800e2fc217ec00717dd0bae0038bec8577001c5f5425d800e2f8212ac00717bd08d60038bdc8443001c5f141b580da067c0a581368287067c03681431fad06b6071903083070cb413641739bba0614709417180960394035901a82c3068c2a281be829f14d423284e081eb1dbc38d40858cc20e0a040cf01056e39ba008c08100ea00441ba806b01ea030c0424081802240a404040f59f9e0042040c0110532059c1ba806b0102030c7e74075800e2fd2008c011211e05c403a8d0d00ea004407a800717ee03ac0378161010201340259077187901d60a780f5002201bc2fe85f102e606b40c18f5905be01d468c418381d6060a0d6c0f502e603ac008806f0cb60e0c0c1c161011105ce07a8011211e001c327864d180a3d040c1414f81ea0044847806f19ca001c5f780eb02c2053c040407580ea34420a7c04d009630dc0c28c1681eb004414c81b501da01bc042408383ae07ea008c011010605c463b8007017a2f8a041cc6b0023193c32680111a42020c7a08cd51a4612f407a8d0c8293014479f40f599ee001c5fb82fd197a088c05e8cf7197a196c3278ce704da09444af4083993e0046327864d01063d0400840758ca20bfc15d4073897e12dc79b40118106001c0088c011a7634dc3358073017a3442039c007180203d417e8d1080230044041800702e6053c03a80731806345405ec0eb00d60264328816105fa06b40404073887208840c985fd0be212f433582eb00e60b940cf814b1eb2023c05e80e7037902f6327864d11ae0fe483e80c5017a071435a85370f421dac28b40758106053c0088173030601d40a48cee80eb020c00881730bfa17c425e8b2905d601cc6648075033e0b920c1c00717de144c5948c02829f34140a784bd03060baa0b9c2210326001c2fe85f1180a341c6708d3d01d6019c86184bd05d601cc0b082fd05620b94663819f0396088c0e2820b0a6e1b9c3b7876d0a29004604182210326023c003865b06e60e0c0088c0119ba340c69b806b05fa019c8618cc3044609540b98c2681eb330c681865b0c9a1944676826d05fe2b62008c65b0706020c003864f0c9a03d4008825d17da337c03584bd0cd6235c0b9823484bb00440c18067046a0e6c0038513180619ac327864d1366428c83c42358872060c04c82210326023c32d865107f20344062823502c20bf413a824b003a020212ac25b01c23f2211ac0070a26300c83e80bd0d6a1e843b588948023060c1b982210326023c0038c051a7a01ac0b082fd218608d40088c2a846b331c070825b04b9060e04c80070ca22fc4075816105fa060c0d6c01d009642741254183800e3ff45f840f58cb60e0c0418007029e03d403a8bed19920526200814881eb196c1c180830bfa17c4061819f05ca0c040c182fd04da407203ac083029e06b421c85fd0be201d407a82e50736060a0b9c04b068503d6041843900ea039c04a829300da036c0b9840101e905ce221817280eb019c041814f0442064c04783010292305c0708075017906b6003865b0c9e19446028cf1214e34f417e84bd04da331c12889e0829f104467140839952020c06a80c90cb60e1c2fe85f10ca2053c0d682e5046a09241fc8267191a2f446498cb11892322415b8223131a095212ecce1198e019c1118fc884ab01cc25b84bf0c861934328825516ad08d62fe85f105ca19446468c8f1962312415b825c829f12ec0a740839952001c327864d046a324c25d857b01062f9a12ac5a50b3a2b0412a8adc8af708840c9808f191a32c44c28c1100ce038405e81470d6631243d784990e6640d465344bb89760a64288c0e51ff512ee1fc80d1018a0a6465684bd05d641c40268fd48107012c072844501050fe604c865b0ca23fd412442358526053c14c806b046a02540728230846b3234110823486030c040a484108603196c13885fd0be20b94003864f17de338c6648cef189e12f415b82eb13ae0bf460940838a6a01ac041414985fe08840c9808f0cb6193c328827102920c0412980e113c220cc4f284bd07f2337c05e81d121550526003864f0ca2144c0a48bdc88230bfc327864d1e82001c32d865117e2341425e82eb05fa09b465b89e104ae306c200c04b1ea90e6e0258f56846b019c0c9808f0cb619441388c8f05fe0744649839b1822094c07089e5046a0fe47f743fb8d6a02f20a7c29907f6403c025806b0cb60e1c2fe85f105d601cc172814f21110fee32d8271191e0bfc649900f0737193c32889e104a630421a1c1612111) (ReplayFast.packedGroup 6 0x32ce2db8892996314342614cad8136025c654c46509c11c7e30c82a306661c7a653c32d07152f665ec867e994730142394c9f8cc20e2a649c6070c6e1ecc3c086830bb615a2647ce951bde061471a49a9812e39ea4d1c28d03be086a4cec9a913460edc4ce4c8d8b6e08bc3e1870f060507960f281e70c0932263af8c858eea14ea63ec1d70435100e21a839507ce26e4201467980ce072c33c4c7988720e5463bc58107cd0f962c083e498eb13fc5de4c6d81c2350a635c1a7063605ea632c61b0cdd318e0ec824498c3013c7fe47d18fa21ec262ecf330c6d22ee2aa856a915f312c06d80971ee922b645788ad077222ea457c3bb076a22ba62dc2f50342128c0e24c5784f609fc7144c55891215ea3c5c5a90f15314625e83fc989f1abc37d4c4d8dce1a122e4c5a90b91312e04c828f01b531263908376988b01947f44c4384a607447ef4c4180ba30f62ba81fa986f073412b8fde986b157c318860498670cb4616c0a504e130ae13c81cd04a208da608c447182130a60d3831b051e0d9a613c31b0b8930962d68331045a0c7a60fc347054a0c7a60ec33d1e463ca47cd4c1b8aa615a260bc6e70fb530562808662823f03ec0bd4119823e006c08c4c138daa1dd2608c3a707dd0f663938796879f0f3c00f83d8980b1b843424c038a1a139c29d4b1b8b662c6a600c7530f02159c2ef847297fb11842404bfb866e0c1a5fbc3c709011c7638e877497eb04c45f8c63309352fbe31982de97db1a0435f85ae97d70f1c2a24be78c6604c416f4be38a1213725f0c6cd0d092f7e7c3863697bb14342624bd98eaa11d25ebc28f06d92f563d9863697a715742ad803297a3176431b4bcf88c2136a5dec46509b92eee195866295e313a45784b71925a0dda5b6c30f0cc52d5e35f868096531c3c3694b278a5615da592c1d9048d2c6e049809115f12c5e8398796961313cc047808d03112c0e3b08affa0e618da57cc5550b5d2bc622d84c695bb0a3c18d90588e6f019c39b904104664114005820c95b3024c21c871a95ab006c0fa4ad189fe1382566c05701550d1617f8344958f01640fd43e381de1f4a03bc3e300ee01fa560c1a301de08c23a5c0650e963dac0964a1d8c1e07ea505c0e1082e010c0ea404b809602aa4f9c02102f9278629489d788ca136a4d7c1a5020205ea4d6c62b0afd265e24384da824f065c15b81269323119427d851d09b5263e07d898d833a05ea3c5c2510f15261634d807e92d7158c30249658c5a15ea1d4c3ab07521812040c0811e29257e22183ee91af116c26041578342055a452d0810415227603681ab01b5226e30781f6912b151c0e248338c5614842bb415b809a056a412c4e70cfd200e06c84568fa7151c0e147cf8a0a198a3e6c64109611f2e1b782a51ee91f261a580da8f8f0e3c1f042d987460f52169c2d905a618123e2c03103f51f060ee81fa8f7f41b47b480148f6f110c22b47af84d6198a3d6c0e9085a02aa3d4c70f0f851d9601883d282b7056c7fe41bd832203dc3b2415782ae06f23d3c1dd03f91e9612780a88f4718ac2bd47a1832203dc836479d8aea0f523ccc75d098102b6074842b01591e4e07781be8f2330cc03f478b84f2073482b82368f0b195c1d2c71506ed0e8e1d283a30c091e0e31585210af505560758155009a3ff23bdc6850ef31b9c29c477181de115a3b7c6e51ed204b23b6c0e901511dae31982e48ecb409c09642db85b617dc171475981ee04b219fc6f7216e0cfa0eac08d03a91b0603386c08e9f019c56346718c8a19c22c2c0710b0902d613d80b4800b01a40024589874e16223a6c0911fc90e76049839c850f10fc44a4147850e051a3a5c43720651d1e322904c8e831914795473f80b23dea25ac08d09691cf63258fd28a27001c28947338c8a3f02396c6451f3d01fe031807e80f7018c03d407d80c601f22d8c6470b6116be32385ae8b5b191c2d645ab8c8e16aa262c6490989130632484c08ad718242b5420b80ce082a050c08d014108de048823682eb023c0ba43e380d20f8a1ffc09307fd0f8603483e087cf01a41f343e580d20f92108c06704210836033820c841f019c107412d80ca04b2095c0650255049e032812687fb024c1fe44778c1611da23ac60b08e908ee048823a8807024c201466d8c8a19b2181c64b0605131e32484c689871924261472b8c923cb2184c64b06110c1e3258306860b192c18244738c1611ca337c6450cdd19ce32286728adb18242b645678c12159a2b4c6090ad11ca63db87ac8e171edc38546ed8f6e1bb2363c7b70d8d1c9e3db87828d071f1c341471d8f8e1d1a36ac7c70da919f63d7867c8e371efc62646798f7e19e238cc7bf0f391c5e3df873e8e2b1ca439346fd8e521c52379c7290df91b7639486dc8d971ca436546e78ef61de2371c77b0ec91b863bd87588dbf1dec3a646db8ef61cf2366c77b0db51afe3d387988d731e9c3c846b78f4e1d2a35ac7a70f0917963e985e48d671f4c3c946b18fa61e2a357c71d0f491a4638e87708d1f1dbc3d1445d8f421172345c7a10ed519ee3e0867a8d131f0439646878f821b7a32bc7cf0cad1a163e686568d071f1432b46818f96195a33fc7c90cad17963d485e488bb1d3c22e40158d16005233ec687002919ee34180148cf319fc00a4677851e0d34126466980ce2872333c0f700ca))))) (q (q (q (ReplayFast.packedGroup 6 0x224e314857a911f117c446c6330c0920d62dc883491170ee4444c5550acd22160988633107121be31683530aed20e623284db1822126a41ac3b70acd204e0d08c4a88e3177c238856a8fc31a0435b841c8983139c28684c084c716ec0f6829504c5146e19c837686e3015c05842599e2e36841f88f18840b363c77e83f11dfd056e77b8f010b523c12090c80f0051021630384f30c7100a60ad8085106a221409080cb017e025400c80290432204c12c8205040e228c7a68593114207e40f68d8b1bbe037c73080971d12026c77887e1110a032c064808b056e3bac1b881910cca146c7794259906a025404c8ef71bca094c77c408584b2128c12c808502b6210c22888c1013e20e411788ec9073025404c8de684b3021412c887c906318a42bf471f85460cf438f482f84b6379a40ec1ed0ad909660ad80c9017e096425381bf135205bc06480bf004e006441c849f094e06fc08b88d484b3056c06580c9017e32b466284a70cc20dc40df8384810b056c04d882f10620214447825919c2222c27b8cb30c0e192c0b786570dba1144444809f0311096666a888d02de026404b8e91045e224a042c12102b620bc042886f0c0e032c04a80990052025c276816f0546192c7488dc91c9a096432b86fd060a0adc10c8e8c857f06ec1c54085905e20c40ad80850c0e0afc40e88c7115213e422888b4915308bc2db82a30e3e31c419e816f119e33c4462481d845e16dc1518095004e006404c84f718e220746f381851d6638ac0dd8116903b0a8c2db822f09ee31c40b786070e3e0cf44728cc511a10afe4188869119a20bc0ad80850136025404b84f708a222fc2de809f1b920afc67884df11e2331c65e408582b620bc40e82a30c0e139438f833101092076417883102b622a428184fb117e0afc40e48a989ca22a427f88d102de237c15185b719e922a60ad88b9013e025404c80971bce22a46e44cd98dc211ca664c5bd19d132f62848746906320c44174cb58d06225e3d9863c906313cc303864b106232cc44986830f6618dc30985d90c2a1c7c44b88eb866215fa418c6070c963c8c3d988310d05207604d80950056006404b8dc91d32105c1e88e9682b7056c40e48518c3221363038638907f16d441f481d901e20ba40bc0950032026401481fb04e5203e196814282b7056c428451b8872146a405c68f20d5056e09080950132025c405884d02b6203c6648cb519aa141440e881702de027c6e2480f80320dfc7ab880f02de20740b288ea82b700a4127801903ea056c0658029043202fc00c80991dba32f4770415b819600a410c809902b633646c682291de9336604c8ce482b702fc00c8f5702b6332265ec2271e9a361a475c0c9017e13f427d8cb5037e33223a0c607067a1d02426c22f1016190443e80cb005208641278019109a22a467b8cd903f2224c4138cbd040e164c47548a9845e1394325860711260afc30c84ff117e16f431c484d849e025400c802906fe22a417f884d03ea33ea454c24f003200a466d480b824233b440588a8901f032c01482190132025c7258e8b1d1e3a4c6b482b7101d33be0dd82f299cb08941118d90901f089c407484d84ae09446f6480b87020dfc065802904322134677824f003200a40fa809919ca202c634c60f0cc522a667688a918d133be117887699b733dc0fa8cd89153025404c809719de22a466d8cf7812a025c12b82511b8d22a61bd816f19ee22a46644cef86f6093c00c802903ea33640b78cef19ee22a617f88a899f737841298ee899ef32d4437ccd510c9202e40581ed10dd33d61178c7091ab23541178cc899e3026c04b851f09bd332604c8cc919e206147034cf1812a02646e84cef81323a72634c09b012e198c2f684e110ca025c0b78c6899db032c064809b0c9a0dc40084ceb812a026404b816f013e33646e382511b8933a62db88be99cf0fdc2d54ce59dca397c15b8edc99c7116c23a4cd58136025c27e8cd499c326444464cdf8fd6043c4304cdd87ee16ba66dcdc504b63a3a66cc0950132025c6e18e8504a63a1a66ac46109c1332e01b807a8243048401380c9026e129c43e4cbd812e39da638c64b0132025c1848c710f51221e34086b50acd04860648027197a04841988137110e1984042814b070d332604c80971cf1221e4288121066226b444348ab8d7e16b2443c8ab112e0cdc44348ab86660cf44554cc791260cf44784b578ab21812389c019005207ea0a2cb570b59050e04a809904e1048606480cb10a232f4389814306e2051409042bf82de2352090ccc7198a139409086070c961a0c32b87090dfa0c140b782bf1119331604d8097191f119429584e2991b192c3414831905e16dc43b4145997a21440a28121054632da0a2c661012a026465982711061050e01380c9026e3234330814502860e12646c027115206d404a8097191d0afe30c82be8e3f192c6464713909a0324065836710a2009c09b80bf01361c4c38f8991038622a40a28ec29153025404b88a91cf91c4e30c82a302421c4a65ec851004e032409b8153198a053465e4cc785462132662c493091a32b44288121111a0a8c65b8331067a15dc46c4cb78c3232da454ce0d030a375a38fc851111a048438f88a899871c443844cbd82de26a265bc2bf0c6e1a5e34b87bc8e2705bc1828f950e2532d601380190239) (ReplayFast.packedGroup 6 0x10946ad420b8396082a40cc22f1e411ffe3ce87ff19ea01c42a78e108fff01c43ce853d01a603040368457083e33d46fd8e45033210dc3ff84a100e21fb470847ff80e2034c060845719ea10ac6db864100d601c46ac808d00da37ec0378e2500c212c409c80011c651e760388d691a4201ac3ce8d5700d634bc6bb479d9b86009400b8d6907aa0ecc3ce87ff0b32204440c8829103e18f4277883c8fff12943ff4dc3804a005c6b483d10856104c29e806f00da01846fb8e211b62066401b80df0f3a386411283df1c5d35a623f8e0b0a9e12843f64d219a4238e2697c1591a5d0006071822704f61c6c622869b000201ea6aec0d301a200943b48fed002134f60e886c09a770a048254d3784b612d4830807a8fa31f447da4d35865605ea1efc27b0396096c1ef4d298182005c05443df83aa02841ef86ab19c7420410648c9844631c2459c025002e184430783d4836306c417e48ad915a22cc1db88c88d5b13a4671453d8a7a34a43564d31893a1ffa697c47f0ffd33d623f8cf49a5312746904cf582be1ffa62bc47f02be045a433c59307a914f629e8866907b1ecc3a984768d5b01c43568e470a8614f4356806b00e235640378e2518ae38ca356c6ad07e214f441e828900d6095403782451c4238bc62bc227103d20f62a1854f1c291ab60358d5d0d5a355c0358c568d5b150c41e453d80d614dc356853d1aae20f462bc1651aa120f603587ed1aa114f629b853c8d8f15542d985688a7b1ab4171806b0a7a1ddc83986c7028220540af81591aed205631e87fc8d5b1ab440a880982be34123f7c5530acd1ab6356806f00e238944048e328d5b205467a83f10d1f0914144c025002e184430783d5187d091606980c108ae104c0378017004620f47118e431c62038c11382450512390421084230cc622846da832b038e315c12d81f51c350a260378e230b020a2421e806d1bf2034c06084570826034406780610042008c04983950d1e16a47168247049e0cac7e387ef032205f46ff424580de388c7218581051210f420980d10046091472083950d1e16a41268e2c848b01bc7118e31044e038c72182890826034401184210846198c6da8d31048a38b4129904b0d5a12d241ec413083e10ac21486631a5e20f46988d291a6705943f64d31819e0304127832d0386382462bc0e3044e09ec14d8701209e12d46d3483d819e0304037806d00c2008470f8df51c4e36ac0718c57086a00dc41e824f065a07540bd81c3032239da41ec06f1c52389c0688023048a387412985a9107934be06780c100de0cac19481c31c0a34a66948e169a5700dc7e24d299c261604144843d01a2008c1ca868f0b52091c703481599ea034c06880c100e201bc01188151c7230e4710845707e2104c71b841f085238ec3318e3f086a0e5414485810d1e16a4715824d0656091a40ac8151a4705643f6481585c6348c09c881507e212c423f8ec49a470b8c69187fd1a4b18f445187ba9a471284690479d804a005c3ce481199b62042656ccad001a0f9a663c07100de331c77f4d218042005c08e47a58f4a0a6a68fc5751989347674081851bb53466038806d1cb604ec7084d1589fe27ca5fbc45f0a0a2fda3fdc6150cd91fde32a84e509de1fc422f8481078e1fdc2b385550ff51a3634683e69a230dfc0e24d0d82be11fc2584d07866e3e8a682c021002e0452681c39507f933fe2c085ca99f706447f549f3819e27ca67bc0d1019e0dec1b74cf581a6033c035864d0c9e14d41fc4cf189420bda676cd5119d3350c0c28d668d130a246d040778026000c03b43bf807a01f41df86890d3920762dd881c99cb139c3384809844e2022171c2e30272127c3f686410ffe33860368ce1101b382c09d8e548edf1dbc10847ff8042005c08d47ef8c9e034c0608f9908ad1fb606780c1037d1f9e0358d808ee7367c738813b1c790b8e672863f0c822034037806d004a005c253849f0fea1ffc3f787f10c3613bc29c87731e4e3e6c19882e30fda16643f387f707aa081c1dc8efc99cb129c2cb87f891471b9c7d547dd8e2a1f7242ec0f318892036320880c90470ca41c347e990ba1fa2406c49f1019206e03c8d76902b01c4763480d894e005c01186210b3207ec2cb860d00d61b242bd84830a5620341a988151022336c6c582231b292046037806b1b1e3be41148ede901b030400b802303f61934067802119d20d3415786050aa206fc67288191036208c40688110c16116c30f88a299d3030400b802303f6033c0e2881519cb01bc6708cdb1d5933860358d76902b033c06081c51029336e11382251dcd208600983e6902b009400b83d500e201bc40a88191042208c1dc8ed71d5e16047684cc780e201ac6cd82271e1d331600b8cbd804607ea659c0d3004a10842688408995b09ec39b4c7184f61b02002c0050419307e1268247054a2786195832093530a2410648f18c5a15fa476c27f01c2411226ac4d51f611a3e1ff85c70d1e1d12472c4bd02e91d660c8875891bf119c1d7860491ab13fc20289e0852f01a42c080930b52074414b820d1017202c3744297852e08dc37d880b8d5e171a14bc2971016171a467c3cd00b21512466cb710c79231634086bf0b5523061948c1e917f24340878a8e90bb043c42e48a98f661e042b348a389da1924151816f1f25228632883290cc5)) (q (ReplayFast.packedGroup 6 0x8c35e86671acd008e037806b00c219ec011826903a207346c2426980de01ac6c681cb1b0d008e068802304d2091a344c0c1002e0cac05445c780d635ea050c165019e00843ff80a087bb07d42a242e38102082405c8165048a034c060806b05c60f7422b843109fe27cc67443fd80d601bc6b88d751ace31b413d819110b90f7610485490956198c035860f17f210c445642e385c601ac5f28d0485c7034c060806b08ae10b45f286628413034406788010021071e069806b004a024c0e387690735071e10481c7012601ac171842d08462ffc33142e3838e034c060806b08ae1f8c2558d050fca0ed45fc4209838e023c049808d00d62f6c11a8d411a9a32cc33141c7811e023404880cf00d600840e38d411a8e0c540bd41c7811e024c060806b002e348c05584231ad906b635e906c817302040b281390de209141f880b918863af4037800718863abc65080f301a6030403080e3035a09ec34d86bb198e3b542a18457085a108c3318ed71da6348c56c81911cfd02e637883f1048a00e40408165027201bc05c8eaf1b9e347c12c80df1d36104c75582291a6d02e604081650de209140e380b901be038c6e940b984b2107c0b28139041202e212cc0d30182009400b845709560f4205cc03901e6374c05c8d1f1d3d082601c80f3035a089c13d869b0d461c1414d82091bba347c04983950cf23732104c0f3035a1a6c35d81270072008405c8253030a347c7518e9d18d639d20e3c6f107e209140408165027203cc75e8641035a089c13d869b0d761c644148cc7024e1f4476b843d19fd02e60e58225011a037c84f869b0d763ffc33c906d07ba02e410640b789e614fa050c06b19d102060408245027204344768ce08103020405b80a10d8a1ce4378806b1b320e3c0378d8f00e2096421e8c768143034c06082090a9e115c03580810412153c060806f1b1e01b46b1824501e6049c6cb8bf300ea033c0e38d4b01421084331837d0385071e21681c6841301ac0408d76838f153c331837d038d0286378806b0102367421a80930826091405b8d99008e0e3c0368d6301e601bc6c78bf300ea018404e80a1086219843448d151b2a35ac0708191214102de122806b00da02046b180f300de363c5f980750de2310c6a5803f016e104c20f84291b3a0e5405086bd024e08246cb81911ad6202433140a180de01ac6c780d100c2008c8278cad1b26091c12780a101c23652104c08100d6091403687f71ac502de06980c1004a005c68c40818102038c06f86f107e23c346218dea8103091404086f107e201bc05b8efd035a3c3205bc2450072020403d8d1f102102063d282e30d3a413c34d8719048a00e437880d301a20304037806d0046310c0408e631b82153c22b8413083e39cc0508e6f1cce10f42c0827f0b8e16a412782471cc90206459869b0d76091401c86f100d601d406980c100de01b4079854f08ae107c214866320da04ac05b80bb0322082474c880901010826209869b0e2e3fc434e806f00c20e541fe83e70cf612cc10489f31d191fde079906c85c701ac122810d00da05a437883f101a6030469784570fea395467a850905c620543d987bb0f021b9c3fb85389a5f01b42a18e5519eb091434d86bb01e63b2c663c19920d91e9637883f100de3bf435187050d363ffc068807100d6008c12c8f0d0b0209fc113829b2096093c1238f088de3091406780c100e201bc0368cf50de21e9477f8e6d0276153c6638f191e1e09fc07181ad0d461c1414f83730385346642084569887030400b842b01551e9662b86f180e23afc122807100da396c079806f1d62043467a8d19019e00840d6827b0d361bc435d81271d9e1e946ed8d1d18d605ec75b82f918851e961228cf500e2043468c806f1d6206b4351870504f6089c07180c1002e1e92694c0d1019e0c3c1b34d23819e030401080171a6a02a268acd150cc5348621686629a0b15243314cf580d601c46cd8c571af932b604881d10cf5315e0b288ed819e030441ec54f037d202606780210fff0c3c0bd47ad802e008c3d781f4852f17fc2404245848a1ffc14b806b1a6620223cec4b10a7b141422f8480852f034c3ff80c108ae09143ce853d00e201bc036806b00c2005c03a8bf31b36363c6b18d99087606641c7868904b236542c083e70e72207c6a587ad0846198c6ce8d29052e09a46c947ff848a1ffc035854f101320246a8481f811a09ec07082388fff0914035854f1aed1fb613d82811b21091612287ed0a9e01c470888091d8d1fb612287ed00e234cc4048e108fdb09140388e391a463b1a347c62f09350a2612d80a0848b0a241f8879d0a9e383c1448245027234c2144c24502720fc43ce87ff02721fb4762424587e214f421d879d00e201bc0358061051206641228efd04b23c342c080e3044e32b4000424587e209140af84a50d1d09161f8824508a21ffe682868f800e1a3a144c06d1cd620246fc424587e21e7406980c1048a1ffc2528456848b001c71b8289048a153c70747ff81a6030469884568f3b009400b87ff07a2128400b80250ffe1e7432083d108f214f4284807100da126c31982f28fff1e74010801718ae114403582550a7a1ffc3ce88b307660914035843b00da353c40f841f085606646ad8d3f00d601bc6a980611abe355463c904111d9207e04680931a7e) (ReplayFast.packedGroup 6 0x1a0437e86bf117531de30a8f3498e70f2c60ec03310b3005c42c48a9951e2a4c420c609162d136621184d909fe1014203864f01362c8420f8841183a179c2f9866304ca15144544c1d935e193c63b8c6d135e3072454c873151e2a4c30485b304b12106590841f080a108c27f84070c9e08b463985e70be6198c19682650a8a182c1fa86250c6618ac42088730a7e09643ba8711115131ce4d7864f18e631de307866304ca31342a24c7398da026c4d784d9183b193c60e865f03ca09340688033020e161424d4841911e2102609c53f1826061a637c1df051a0932636c01d0036093406a817a98d70314061824d005a05ea62dc6210aed315e07d811c989b156441c4c43833a070a60ec27503b207ea590c4d909fe1014327809b0656198c590845317fd2c862f388e4963b2c742df8b2093532a8c43989a9154d2ffe11f817701b52f761478c6b034e008406d4bdb951e2a4c43989a98c1226a258bc647135316cc4d449f3949e2af439e8a38935315545f6499b8c8a23b630a863891cb01b4038849a9193185430c8a3c917716bc2f085550612292a459c88f114a18dc3d98711115a16cc5258bfb156522b65278bfb157922a645485b314963c8451a48a9949e3c8451c48a5956216cc55d488f94c6222e2d98a5e90e7192c3238a4e90cf3ed47918a3c90bb19143238abc908329945318a5f14ce3ed42aa8b170b5d20fe43585b310e520a62478c54903f187460e474b80a61db22f4c1990e950d161418344816b038c05a42898b6617a2020c041051120560ca88e4902316cc44548098c22223a1f2c43d07c91d362738bdc82af039c0ab46f185061d321cec43907390a1e0cd828683c30784378480182c60912093c1a9024d1ffe2d988ba8ffb0ce439647f981d202aa1f1c1a307c512d606f84b48fc7023c327809319063df463f809118e6423c6378c870bf217c43f147f58c9e19440c0802f02fe035c39781a7002103960d480e481430a3c05047f38b7a20fa3f8c40d081611843f4c3a109011f9e2c080048fcb13743018f748fc716042c888708fbf195c36e81888f9b075c10c47ad854a0b723d2c35311e11c6619888f08e2f07b42dd8c1a8dd707b42dd822b18361e0437546f185860872355c1d704391aa658b86368d3b0dfc62d407781d202ba002c07700091a261998e0c8d0f14ac5de466780b204722f4c3bb117513561dd83b91335039608484d48097039402545c788c213722d3c1a9023d14662768fa487fb18141d183df8ac200ca134c61504d10d9e0ef85e885970794126424581d602220f7c36d12ca0d9a093c44909ae14d2060c03901c601ea05cc01f022902062dc856680c3185c2a988a90c6d008e2c089a8802f008c00b80810de201b40358d3300c20fc46b040618102008c699806d00d6005c1228d61007201b406980c100de115c62b841300c2310c7288dbf1a3e037c7298e4f0452096c13d812680c301b462b8e588047005c378824500460fc403080b90a9201b4035825d0cc502e603688b318b101862a1854f00c201b406780211cba06540cd8e490ffe395a030c3f10072150c2a7806d00de018472c8e511cba310c21d8dbf1ca6023406f822704f642843438d1f1c9e072c12d81ee8047153c036806b1ac2005e0408c570046091405c8081021a034c060801708ae14f43e641ad8a0a120200bc023048a005c09d87df0de20fc405c854300de018476a8eaf033210ec0008ebc802f02e40118081048a06b43e6810d019e03040358021002e117c240850509fa06fc0be80ab19d106b6011849d059502e6012801707be219c24e82450de2020401183fd017219040d68f8710290f7e1ef83fd98ae02021efc0810c820ecc01186f1048a009400b80b90ffa1fe430b86370f661eec3a986e7035a127442087f1083e26443f982e389d2116c23941ad816e1fd205cc641116603cc06980c100de01ac030813b1ae2310c6a18d75007e31b417184b108ae104c1e380b903590b8e035806f1ae209ec04682e300c214dc68285430fce066421d881f20461a4415882b70a3235e43328cf685c701ac6ae829885971fa412242699f5a19b20e3c1cb119106b66628d6e824f1aa414440b9839609ec111828907be1aac09288a480471bc412280810172008c09381c702ca04e40d64259989a14fa0d6c06f00d635c401f809d01e601ac6ba8d7f18da09ec21a8395035a06440cb8d671af209643988c791b0509660358061004232b46358d72835b018401f809d011a03cc0358021202a06b415b8cad1af235cc6358ce8838f05940358c431a85049e011841f04b1008e05c808102ca04e412286f1038e008c09380f3018201bc03580171ae235d413d82690a8636040cc843b188a31b421180aa84d301ac5f2826906f6034c06880cf0182115c2118d83087a0ff44f9830f1a52135c1b682cb0af509a601280d30ed20304682845704131084331412780d6171c1c78127087a360a011c6f10172071c0408165027209140358023041210d41ca8d7b024f03cc037806b00c2011c6b88d751af209ec0cb8127056e405435e8c6d0cf632b40e58d73214635ba104c06b1afd008e05c808102ca01ac0118d7e81430c342d340238102082437880b9038e059409c824501e60344067806b072a0b8c32f866106f6028469185c7008e1a241b382b10f5a))) (q (q (ReplayFast.packedGroup 6 0xcac267803f04da37161388dc380aa1fe26e0c5bf14c136fe2da85b31741361637084769a9f07ac641c09d04e531ae5408a83115316fc46244cf807e22a43078c6b1162133c307844108160ebc3158d4e98d722a401f859919062a4c2c98599045a0fd46568a7b18d62a42641c8a91906183c6b48abb154e35d655e8d191f6935b668c86369ad313ec4584c83915208b401f83f519062bfe2da860b18d6164c57f8ab699070fd45448a871906357e2c98a829a6b11b40bc84dc97ff110420548a9845a00fc1fa8bff1ace224c4548bdf0c1634d44208a85156a0eec2dc80609aab0d746a6c62d0aed34d65408aaf18d62ab267ac6411c1531ae2da8d6c980b301423b4bff845a00fc195865107ea2174454860b19ea34a427d8bff094e22a43058c6b154e2abc54285b904b131ae3058c6b162e1a1454088bf0dc20ed423b4cf587ea00fc1168bdf1152182c67a8cf7955e2af467b8a8499eb182c67a4c358ca20a9461a4d339b0a2af267bc5b9133533d66358b17197b266c5594c6d874e111c2054c6b8b6a21045404bff9abe29d25efcab110822aea3e5c17d0f952f762d986828ecf05ac262474795162a3c52c8a2f151a2a545498a970a1a16cc19c8746807f00fc3b3842697b72a7c452850d0ef5109e195865104da09c422684270f5e1cbc2f7802f064a0c7c0d3817c8ecf1d9c27f860f116123965ef81f104d9220632385550b6620fe7b185688fcb07ac2b447678ca20cac27f8d29195a239442e8767110220fc47688788ecf00fc195809b080e101432884ff1a521f940bc817711ca2f743b3831f195a05ac5ed827106b202745ff8188985b16cc4cd4bff90ba1b5c36e90730cae219c452476786560aac152876717bf00cc053827097bb13fc202832b0ca2026c7b88c330bda17bc136827109ba0c7c0538177069232f406d48e58ca20cac27f8405007e026c6a68d3306be22c42f685e711ca2f6a462c6470aaa16cc4624bdb985a036a43ac875108221b25ddc5590c5e18124d4c64d13512bfe303864717da19fc2ea8afe95f3191412c47e9813600cc08a87e893e72f7c29d49a98c56181245dc50511671844458c651177522b62508114911f0cb469448498f2e1c9c444463f8c0e182455841e788c2141426e81e701f6107c24041e788c2141426e884918da101c308864f013633dc0f281d903ce2fac7b888ad02d608b41fa863f0c2621cc44788411562181c45988ba911f2aec319888e915b141423084dd1092101404d8c6b17ba1692447ca63149e28e4429c33319d1212632785050c222eea00bc01711611d9e440885310f221243b1c33919d11d860bc8241065611842828bff006602941e48d2309011c6606b81368b63069c1b6411b805e007c08d44d99f4e2ae2069c02501a50f66233803284cb16cc57c425582d62bc211ec61d067219ba069c0d30e5d08263178590807f082426c823d0c1e31bc7be8413049e33d406280d501b209dc147817f0e5e00bc00f83af074204747a6854504ce09942108663044209541fc903d060208d483190c3108a00fc0ea423d98de08b41fa8bdb0c1608f43b0871907b22c5c5258a9b156605bc57887630ece1afc37e8d15060e0c2439e8aad06620cdc2f082a1146a18c452f85b105ba0b9433582e7135e046445f8e0087b3293c54e83d902de1d9c36e86fd115a27cc183888f06620cb41c182e7030e043c48847618c1621cc3e1875d07b22c5c45d8a4b02de2a6a1ecca4f07b22a7238cc60b10e6224c4d48b1714962ac454d8aad02de116c2ab861715e21d843b387290dfa0a8c1838719146926a65278abb153a2ad40b786171a690f660b78af0847b359c30683f5045a2f6c3058cf5018a035406c823d051e1cbc00f83a108a210842118597135207ec84e8f7107b235a267ac24d006232ce226872e87b3070c6aa8b1707b2292c54d8aad066e14342df8f1a8faf32cc3eb479b8c3616fc68a879b0d7e0cc467a479b88b6191c2ab861b1a2a1e5c3cd87290dc60a846ba8af09b1b0694080817c9b0b0ce451c46a98c2a1aa26c0d0730c7935d60b589e09ae3129c08c43d995662a5c1ec8a789adb155c5f64209889a0822260c45b09812c0e30a8b029ad711a43024d6994b6298c52f8a5d14aa299c530850d077216fc78e4d678c4215ea1ecc5b30aaa0f644084d5f962e29c2698cd310af53576234813317e1356e2df87329aab2a745538aaf157a29d428683b91da9354e2ff81330215350e09984690215082619586510412350a6a7c6511a9d350e12084d90e5e007c0fd8d429a9f181418b85769a9b19441b08d329a870cac21182749a8314343e842098c1e082231dc10f0c7534de00f81fa9a6b2c0c5784d338aee34c62f386629a5f0cac11f809b089a1cbc012802f1a5e10843288f710bde114c3e489e09a5f0c6c0be819d070d34a630686629a47016413a4d1f9f0e18f268ccf870a7d0f661ec85ae89b313fc26c8bbc9a2b155c2df85b099ff07642a24cf7849a034401943a5874a1d6a67ac7d90cdd33a65b88f2299c30f2c662c1f30a89136622884d8996741cc7da4cad8c0e182c54a4c87833a036a626c5bf1643164c55244d989b213fc3278b21135e321c307866304ca107c6268544990f0fd411689a897db191c5f64c838c2a16fc2ab86a90b6131362f98c4c98ff1ecc7da48bb8cae) (ReplayFast.packedGroup 6 0x2a3c2288a8d09ce30b2713c4cf1abd37de2868e24975713b42798baa962f3e247da4767854a0c9a3a3c5b318ba2222338c62f1bed00fe26786a90f46133c12a8a8b151a139c1fa8a970a1a19c43b3803f138a16dc3a3476787ea29ec2da87478b263894548467184aa2a342678a8b152e143454a861509ce32b432383f5151e16cc3388b170e8e1a14198822d054a1b8c3b383269c4b16ac7ee8c009c4716ec3414e1f8772387666c88889c2b0ee44088cd999b21e1a709c0d3013616941af8361025138061a685a484ab1e8c12a4dfb9ec622226fbc2190b2133fe2ae8cfe9bb70ee423946a988821aa26ebc7270e45361602e83d4980316fc30d866c9607116c6514aff87763002476c1ed1e69095626788ed0f960952354c4510819095612a84cf11da13dc30583f5153a217455e8aaf139e1aa42dd87c30eba13042288aa691db13dc267803f1abd219e01682468f37043c48a425589ee133c12a8d5f007e219c3cd86471bed1e6e26782551abe13dc01f88670c8e182c1fa867f0f861d543ae86b311da16643cd48678b6e380451b479b8b262afc2d58ab684ab13dc26783f50f360dcc1948d5f007e219c58185550c8e182c58b8dfb0cfe1f0c11687270eba20446c2861515fe29b412a8f749b0b182c3e1875d154228f422d8af10c323cdc0b582a11ee92c0e267879b1abe13dc01f88670c8e182c1fa867f0f8641cc3aa875d11da164c26ccfb509b1219e1fa85b7146e274c30788a10a062c0c4334d5f888210323cdc64709ee182c3cd85b31bb52bfe30582a10e52116c5364867938e13044e4479b8c8e13dc30584cf07ea1e6c01f88670cfe1f0c3aa875d0f9623b627b8a9b1566116c2608aa3094a22fc23a4867946e1f2e1ee84410e5d1e6e32384f70c160fd4206840f01b2035c017879b0f960f746eb47cb87ea103406c80d7081e00bc3cd817d09ee18d4323860b07ea19fc3e190730d661f2c476886707ea0a94192822d15fd23b6323860b11da2aca3e5ca89150216ac6af479b82fa182c2da8dc7197a2a2453e859306562a0c3cd822d0f960c8a354c4f710ba1aa23a4cd850f0d133e267874909fe2db2704c6630c561a1c18785769c0f154c30b8f3496db19442d2857b0bea179c5b684dc946f16cc2db89ca910b1a0c3d98fa68eb7185c51b44cf8e92114444285990eb6133c4e2885d15262a5c5468a950b6e185404248858eb6133c1fa8e07138a2a4c54b8a8f110a16dc363877f0b2e1acc2d58a909c0f2a5c4e28a93151e2a547da87b30f021b1c442c1ed12ed1d6e3a48451099e22143ad8b9f1c0e3802590c5ab1641381e70385991575381e42e84f70c160fd42db86810d7e16ac2cc8593156d38062cc89d0973f166455f4885899e1d2427f875b09ee183c450860b10ba38247008e13110a381c5534885899e1d2432884ff1c2618d43b18b9f110a28e25cfc5b7173d384e31a84ff0ca21d8c4dd8885854a2212700c85d0c16274c55e85b70cfe41cc7004e0989ee182c53389bf14c6381e2db899a973f18543058b9e9c033e9c2c98ab8910b183c2588465110a2d5e3198b569947182c6514b9f89de18e23adc4cf173d1b2e3ad86cb02812e7e42e8b9f139e2af455785bb09ee182c33f872718d62aec4bf871720e937fe3018326973f21745cf4dc19b82299a6fdc5b30c162c5c33f822d0e4e23046fcc81114a92e7e5cf85b309ee37de305867f0e4e182c4408811138207b44b94ddda042274a6edc67f0e4e266c4088a7898d713dc305899a973f13dc30583f51566272c2db86810d7e16ac5568b9f0c6a13dc3058ab31562272c30a85b70c711d262678c6b1bc21d246aa8893138a29ec5498a8f152228bc2db84f90c8e37246b38a949b93187c30486388e9331ac267889307ea372427b8a85139e27f45578ab50776027c2a9841b1bb61d226e4c8931b9227ec27b8df71bba359c5584df79ace2a1a6e4c9fb0c8e13dc30586830f6637246ee8fa7155937267d38a8298d731ac698c4f71a6131ae6358a9318d6133c1fa8dc90b26166454b8647197a2a446568de69b9331ac26783f51b922a5c5478a950c1223142df8597152137d6323884c9bdf181c4764dc98c0e27ec3238a7b151e155433f87271b9131ae2678c6b0c160fd442e8a85139e16f404f86850dbe106c6f6c3b514e9379e34086bf0b5527ee2d989fa98d7133c6358de197fe0f76018801f07b916ae2ab85bf0b5532f62db85b5138531ae65e84cf1b8e191c1fa8de10aaa371c323860b0cfe1c9c63583bb010131ae5448a870b2e31aa6f0c60b07ea375e54089cb013e1a1436f841b076a29c265ecdc71bae182c65e4dd79bba371c3238dd69bbb0eec2aa86470c1619fc6edc7270101375e305867f0e4e20445344d3189f229ea5cfc5971561285e19482a5068e0c824feca170b7616e44fe4a17942e16f45cf49fb8b6e16d44fd46a98c16273c5578a850b7a0eec04f86850dbe106a1eec3af07420f721e8c3d10a89133e26784f31a621aa42288a8c9a6313dc26746a9899e0cac32886a91a62374e27b84f309f22df2354c4cf0d5213dc19584f309f22df4136827108aa374602a80aa8d53133c1fa822d0ca20cac2728d2909ee35a435484f9170935a627c8b828d5313cc27c8b7d170e35a43078b7f0d5209926e4c83514d534c627d8d309b8f16d42d98a80899f)) (q (ReplayFast.packedGroup 6 0x4c416d4e9197ea12c2747c3370605249619989249d173be466d8d9487470abc1d14acf86720cdc5674e89826a2fc207ec0fd01fe18120e2c0c701ae0712067c06d019e0db416d47c986921f22743c3b913f93a162aa883496672ccc1db8b409d030314061836e9cfb3b8c77985a91de139e62278455115d39ce1ae88309ce30d744194e6b877639aa737c521112539b60f68f649c8f391c3e1466f8fba19ba735c3b916c120761db881c9ccf0d7c2bf4e658aae16b238cc40d0e31157e2758b9887bf18bc302855f07bd397e1e084809cbb178c26148ed8aaa16cc4764a218b7616cc5104e578f2a0fd41324e5387760ee45ad47998f321dfa5b6c2a516da1eb26fdc5550b5927f63238dfa915707b4479478787720b8a38ec6810aaa22aa36dc2070b05106638e841887e71e1c36d83f293f727ec4fe48818c122202144c6470c163d8c1444e5181ae115a727c5091acd393619886c888cf119c4d44e4b8c0e266a206c4490819392623386049c8f1d742614e458c92191c5c74e43858e0c7a720c6830faa19b2612c34d184938fe34187d50ce538f6224840a99ef14242bb4b8388b60fdc1da847308321adc3ab4a07970616f42da8a0697072e0c2db89f4997b32f467b89ce9c77116c3954e3382621daa718c5d719452d5e3078b5696b32d642788b648fe3191c3f84cb188b632c24fcce310b6a16dc4fc4e31973216f45094e2d8c2e2ae2704c2ab063d2bde30a86190c2e2bda6e3c40d0892359a69ac6490c8e2a7267bc5bd150932ce27884e714f93196190832301320aaa627c09701320c8a61bc45f13510aae15582ad006507a62ae81e8984b0c842fb8c248e333df42068719093530d63248647177d30b66598430984b0d342bf4c13869a15da5efc3c717b70e842054bc18c1e1944155855d0c09288e51185b50b6e2802511ca230b7a2ea25dcc5570b7e30946324b03960616d42db89fe960728842de8ba6917707740fa47f18c8a19245e047e9854a0d7419047cb854a0d7418f46a98c922c0a030c3a1081d00fe03086a9007e01846af44ab8c8a18542dc884c81a713c42738b8e807f01840f3803f0c22141406984ab153a2aec5538aaf0c7e1f2c45889ce8f97139c32485bb0d061ecc7d3899b156a224c55e44ab807e0184282861111621f2a030c03f093a12ac3f4803f09fa118426e816b03ce2aec5538a8510921fc455785b91176224c55a8fa700c21ecc1d986d50902043445948bb8c0e33da459c4f3030d1fa601f84fd08c213740f3841f090204340b58aa709e6304a1fec65107f912ae24f803e81a7034c28284410e5e00c4017801f075a12b43f441e7807e127c0f386a90f46079c45d840f075e0eb4018840d01b222cc7be803f0c220fd454f8a8715522afc2da850d1c4a12ac55b48bb8f4600fc45d88b31552079c3238a9f157e139c3e5863f17b52ede31885610c092e7627984ed176d2e4e53f84eb153122ce0f388b31abd050603c814096db0d9c18f42158bfe17d410a48b3807e22ec45948e59eea0c8414782469167079c35486470f9628dc43c88a98c0e32d243cc4f309da2a6236cc6d909ce13c45c947618c22141445046d9973a13ac5dc4215842a1642338c607185912ae61a867087fb0a9440441e7807e13f41fe84ab03ce0ff401f846109fa13740b58d3501360fd42038405078e12042c9810d10f22adc3b0845113a238ac2db81870db21afc2d58b6d157d079e1fe803f03ce1fc427e85930caa0fd422884f3154a22cc3d987950b562db455547f1807e22a46f041e787fa191c3f881e717bd1d86195876111c92f7e01f83c708c213f4240810d09ba181c0b586850d9a061a459cfa71549079e3f883fd0b26079c2db89cd1f4e346422889c883cf00fc27e84071a6a026c19581e710b22392435c6150c2e2e923f8c03f09fa12ac1fe47df8b262982255c8b31bc10ff601f8dc707fa118427e8d3509ba05ac32383f50c7e22944e884ab08a238ac55888a50c7e191c33f868517be1c9c36681870312043412b848107661ffa255c16b09562e6c543809f0fbd0ff66e383fd007e118427e8d350fe21954279886b08a213f43088651139230dc7048aaa986f15547da87b30f0215a40f6897a8fe312ac42443fd9b8e28dc01f846109fa137417c83fd0fe121ae24e8aa287fb181c32386850d9a19fc393907308c213f426e816b1a6a184404d8187021a12041d983c91e462224328886b146a3e9c15283fd15591fc651b860702d6191c1fa867f0d0a41cc39386cd0312061c716810d118a210424087f1050a0ecc2198fa713361ffc2e58c4f186d12ae220840b0062009400f84ab0fd138b6540809f139538ae2798aa89c530a941ac831e973713e42798b9a929712844a54e2789e6389a59cc4f309f22ce2713c4f917290ff631883fc9c2713cc27c8b9c9b8f00fc454c4fd1165212627984f914fd133e27c8a80884f13f4230825580ba0164240403f84aa2a4c01f8599007e165c12a8427099e2a2c2768441151e2a44709860907ea22a454b4427807e166401f82550b2e359c1fa8a97151e29ec6e38a9114d616ac1db8848807f095426783f5007e3804713860f1142357c21385030b2638a267fccff048d38a65458a97138a2a3454885b71bed34be2db8682884f34bc2134e279c4e00fc7008255099e2a2c6568a95152e) (q (ReplayFast.packedGroup 6 0x1a8604886a09b9b016c08e4d8985ee2fba2e4c54f09610a1614285c8923306a4266817e922f245c48c4b8181d210b474d4ac9866e0ce45644ac38a6a053c06d48d182ce3cf2463c10702f521de19c8ac290cb16e44f641fd87aa00c40fe485b89ee13e45c040c9819202fc40781c288eb116c087847482e7219442d887707ee05ca45ac4f709f213cc45a8451118d05ce04d8095012e05cc74148b98a0a0f1c7a748b791a222e427388b691a313ac27888d08fbb1f743fe414f8c9e0334064809b012e053a350c2830d4135261a98832918b1824462441d813e10726a3c4f30f0935166e68e75030a380a68ec2a51dc50c9604c8097054a0c92675c1851b9d236668e8e109187351c4618d4504a23522461c25304ae3622453c32b04e1211e45388d9118633ac42350398132025c1ae8766a06f11fc1ea4d878132025c6c34d918132025c19583229b0f0ca41914d479a8e361c12d8d90a06b11942715033806200bc15742978a0a0f1c14b8beaa063191c2da84f90d0540be27984f716253f36017846b15a23f3426d4c6589e62d125dac64d0cc52c5627684f316292d3627984ed1699157e195855f048238222afc03302f23192069c0d30abe2ed2662c3cd19891e8e29587a28cdf0cdc3378ea2a05b13cc341502987762222812d061096940867358a94825703cc095501f956226040f689d0a03b25ec55181ed13911f1602e87c507a9322e1138c8aa03718445465015814a09d2809c42b159940460cb87f6a01f154c4435009807e136a4fec5b313f91b6e298857a89a7187c36d43ad875a134c3975007869a0e0a802c5a709b50b46302859103c60b423b2c01d0ec90b4614882d10431400602980b0996732cc0194fff8c5614cc2bb4697867a18647c586971f693c860d48f2087b311941ec4f8b840e3e2a6b2c06300ca01a46b24ffb83ae2b1a7fac6110c9e13f43314fef8a1a1fea7f6c4fb02f93fae33082708f3310241d08010810313a422d8555077602041fb879898bb31744084fe9867a0a8c1814fe78c16241a7f2cfe51ba903fe07d80ff09b91f9e21e87e69f03187c1038f808fbb1f7428d4e7f8c1613dc3414dd99cfe06146ec4fe5830a39ea7f1ca3503da26ea7efc04f11753f5e01d8fd69fbb2b5408a420d844e0832167c21f04360b3c0f140fd81fa04527edc4b302f93f662c386049faf08a403d4fd58fea08827e9c44117b53f461fa84da9f93006c7e44fcf85460c127e6c1a902f53f2e02e8033078a07f27e4c02f07a50e8e018802f0745077e0ef828d04313f06118821f020a035409b4fbb801a004c3604fb7874238f27d9c4f710991a1e27e868683fb01740fe4faf89ee324e08784769337182464985d50ba620fa336c6170b7e19b2365c6cb08ed06ce0d9835107110cfe276868285f7181c27c899a83a70bec0e9833f1fbd3de62aa86b50d7e3de42b44fad865a0e1a7d4c60709f232d27d2c05d1da91c76304871c974f2f242dc8ba68463078c10e406b81da01ac0d782309f3f026414680da87c310d41ca83e09f2f067c0a581be86fb0df43314f95833204b22e3c4fd0b8d33de1988cf69f271c443908ea29f1b13c43414f8b85460af27c4c16b0e793e1e232852b0935366e30085f305c126166c785811b3519e601d867913093e06151833305793dee2d987810f2a306c7bccdfb03d608b41364f778c020b927b5c2970a890d160c983449bf716cc6fd4f678c9a31a25d5c4f7175522262d9888880830384020415786fe055a795c4fb1e551b963228f288d43019480a420f8b0231e481f820e841b1b94350807b0006083267dc08f19f5388e3048e228a7314e460b8f9a980b182c6024f6589d619fa08bcf85022d1496292857a9eb313b422d810f08ea3e5c28c4f5786ae0d5406d4f4f812a026c2184f37812e026c2704d6b82660b82659c0d11ad51b3e3018bee837b06f43674b9399662e4a354c4e90d513cce19b8a40922f0cdc48b436d835e0db25accb5909de13d45ad4f2d8882115a1e8c55d07a139263198e4884c308bc1304f2b8a3a2ef2406c80d1aed080e180820304693ca63258a529e4b0f142318480967f16f42db8b3e958b3c5c5624ee3812e02647ba482f9e0e20bc7714ed581363b52790c1af06413c5e3278f1693ab0ce419b89d49e3f0cdc18241b1860200440d882ba9e3b13bc29f4f1b85ba38cc17b4f19866628f278bc0d1111b1194446414f829e137a78ac3dd08153c2611783029ca3030c7284ef587ba1cba101cfaf0406094c17e41a5834a040409b4ef1818a200a76ec1a71f612b560168ad49dab0e840194ed1881e156c1d0854487a3007401883d09d6309b41c38e9d851e09323b4ce9d13a106c67af81b088131da400843d9875a1022036c06d020a0f6274ac1311d2a2fbc757c29104353aae22583ee9d470cdc1bb4e8b9c7a138256dc63101a21812567cacf15b52b0e19b8ac299b713c412c49b39d16362c66d8ede935726ac17189b29d3f0314061836c9d3b29441178aba9ad718cc6b546398c0e2bdc31c40d1854e3a72067c06f01a2033a056c05701593a6624984870c093a2e74c8e8a9d3b0aa40194e9b888a115a000c0670001370617b8074960b13c429f4adb960a0cf456d4b1f9b82298a58ecb1d163d2e0e2da8b829d3308a41118d8e9d2f18cc23482a90c093a563198fa89d27) (ReplayFast.packedGroup 6 0x3f5c078c1391b4e09fc8439066814336f42d4882680470ac40da8da2804304e409b401383c6086a006c19903360b52005c02f001636dc0118da5001a10cc21d84351b7636e426b872e801b00346dd80130042009c5608da6802702846d5800b1b6e004c6d1879f01e2052c6de8581001236cc1478daf1b5a2c6469d86e90e7231e456b8db91e7636d2078cdbd0296008c6d2800d1b76135c6dc84b3014236ac0058db70026368c3cf85810012100c6d985a9051e36b2050c0a10046369408481071f8d02860508daf1d02004c6d182911b66065c1468dad01220412050c0231b4a0424017801b0042009c0168c0d1812086410d858715b50036016812f1b560034148876f025e36ac00682910026368c0cc80231b4a1e7c07880a1204602446d6831b18dd028601680a10af2086a006cdb3001636dc07880131b4608447ca86c50e72409c0978dab033201943cf814b20462c040064211825e36ac1588013001614240118da5021200b4347821c825f36bc6de8e810026368c0cc800b1b6e1e7c033c5811632019a06ec5811b79019e39b8fbb07cd008e6de814b001636dc21e80671b5616040098da30322023c032879f20d608e411987391b5e2c6401140a1801636dc0098da301e20084013814701ba036c22284411b7617a46dc406782960284108802d00ce04ba108c00b0d1636da050c02d01420a4461482188143052c2bc8db30142002c6db8dbd087a04be0098da3011e0644078879f204502860058db71b7a10f40098da30322023c032879f01e200bc01682b11b5e3a0410c81df214208e406c8dad1ff21ce417f817509661cbc6dc839507cd002e0098da3005e3034604800b033206446dd8da50896041c084858480170acc6d58daf0f3e3a0477182110af20a7469f8227184e36b40098da3025e0adc6d982b10142002c047837316a9002e74080a1053e002c67187028567162c108429d80361c0211dcdb3189636b2108c02f12bd04be221801b025e3d0c69f412f9b5e00bc23483ef0026368c0788147091236ec0cc812d1ed204bc09c8da7041b03bc41e412f9d0215e40098da30f3e3034604820d1b56163c0838dbd1b4a10fc67d41058f3e03c4016902300cf0ac410e40139b7a36bc0098dab1b62040c082802d059a3f1c10e401396323a042468dbb087e04bc03381011b4a023c3cf9045208241ac11980131b6e1604011c8210045004e00980d9020a040c0178c0d18121612097c1011b4a06540974013804e00840a3801301b6064e0778da680270a746d58013163236ba009c14b002636b4219829d1b5604046d2879f088611146db8dbd1b7616040ca8c2682971abc2e58d3e8027004c6d981931b620b240a5419383261124016803f0499064e0808da5011e1e7c219829d1b56019c1fd86d101e200b46dc824d05f22054097c48d1b75004e0808da5053a36ac0108027028e36f400980dd01b6110c22284411b6e36ec6dc84bd18f20d1414340139b7a04046d28193053a36ac033808f0f3e301c605823b092a41ac8228233208204bc2488db70b022b5c1f283e71b6a004c1cc83970d82084415c82b3029236c42f28d3f0f6201e431b864112a108ee31785791b7a04046d2819306620a746d58067011e0414081879f01e200bc00d802d181a302430285591dca36b419381d105fe1bdc378823b049e16a46dc849507f6309c368817503f212cc6d4880703da36ec2bb866b164512560818101087e10f46dd84951b6d1bde047879f01e21bdc7f086d1214205d421e8439096636dc7be8db89dcb09344f08246853b0a74772458f8b1a163c3024fc7981230343178fd89dcb00b410c479f9dca09dc01682191dca36f4145879e9eab27841b38326842b0a9c10a8bb69dd305348334ee59b5609ec6d74e8181c6369c4008d3e98e3038c7eb479f985236ca0a3c6af1a7e051c6de46af9002369a345c43d1b790d163458734828f369c740819f033a06846d18da51b660d146d585cb028d0d166d38065068a172e0718dae868b06846d9828b034636ec335843f033a3694047818f01aa0fec11c90b70d5e172c2bc821f13460ac41a28dac801b00346d683e70af2268a3b7c2b10431003e3cf85ca8013065c03282b7001241148119081001e0842004c00900161dba0e3c09103a2071c6388da9044e40ac69f4ee39b7a3a0621e843f1b6e12246dd42d59b460b546d9427984f2094414d4d3d826e368a580c09105064112380cb011e7d0cee00d8f54853b0b346d842858b5209e40488c2b04a21bec7f086af0e024284142833b05390eb622483ac98530b1c6d84c27812234f25aacc291b492c6611182271b5212ec69f4b0182ce36c257ac41f1fa5171620f8db4814309ec03386c1038e3f1c0e481d11b52093c6d680a1184e171418b88e48d3b368c24c8dba836b36c40a5cda7036a052c0808da5032a064c6dd8db306fe1a74740852103811e7e345879e95af16041c7843d07cd2b2e36d80da9403191c58c48f991f224de2de893693cf16ec2dc8a0091ef16e447b49df9fca382a4eacaf516aa0ccc591492f925e2b5c19e8b00925f0ce419b8aca924b27544ef833313cd247e48b8925125d245e48b891e9dc303445f74e8391ea043c4e24b198c92192c58c4e759cea3b8413e8ee49ceb09e41418ee88107183c0414e038b22166a6e7c01f07dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f36279867e85d3142455e861505d11bae0b584e08d97268c18f468d8772043c36542e9957a1f3455a87f9157618942cc8aaf12fe1f6c19884a712221a341748a63066e293c15286eb139e0cac18f89a30ddb123417246eb8e2e375c3da42e994ea1b44553885d05d2127c3578a93139e13bc1dc85bb1cd91a363688aa714ea01e43068abd147234cc19e820714c6293c37586510652273c69484e50a761ddc376822b03d61a323edcabd1f361f6c37386d11f562a9a3fcc6d1154e2af458b87e78da213cc55347cd8da22a9c2cb8abb09e62c5a3d3c4a712211e7e2818bb48edf13b40b78e468e9f15645f5472f89ea2bfa082c60b02091bc64668a628da31b4437884a315751bc62288a8509ea29d41da84a51222150c3788893156a185c31b87b30ea6324a378c72f0de22aea397c451150a13e442e872f14e91cde2cc83ce8e5f16642cb8aaf0e0a2ad238ec599155d1c1630485530b723d8c41a470182d63caa37fc61118291bde328864f0fea30bc527816f15391bc636886f11bda114454246f189ee2af430a86370f661d4c23b810f094a2442374ccbd10991b4624e8a928d83109c3d346af865a0e0a0fec05d03f91a8e27f8407078610c234ec08d00c6037c695468f854a041c4c645838aae16fc2c1468d9e92198c5c082748d1718243058b668ac31584126466982060aba2f4c5bd2059046e23f811a8b97153c3b8405b80b640da2e2d0330751045e02d847f022d159e23f811889ab11f408c449985be0b841488012892f05bc199851916523f3a24ac347054a2f9a225c329200d10ce32582a30f5504fe0328063027d106638a8ea2880716fc73243e583ee42940fd43c98b663a1a1d7c60f19c23c5a1cecfa30faa1c443af8e5d060904be224812e870b05ec0c081a909b50d161a283851349046e02d811b07a90e6604e8253105d0e5e53483bb14d50e164ce8345076a267a1a2c4d513390bfe548810f121d0b56199833d16690b2621b8c50858b19fc2ed856685730cb47fa42b3a00a32a214ecbe10a310a1602987f884f3039c02980aa847708ec24f8abe84772af42828a8909fa1fc42da860709ca32d211cc4e70a1a3224261423389e2106429f421982ba021a072c31b01c907e6016801b03f10846325884c841f06bc41841e1875e103a0e3c5051a5106d62d9871c8203285c46083470202268c1724195879206b20c9c5db1e69051e54c8783028d052e2eb85d309ee2f620a3c615154104be1d0872e824b174c454410589ee043c5ec40b9805e02e2078c10f151503762c58c1081430ca41c2407183523ec2033c4610c2a12041d98746804708bc7f4402184ea0ecc0f587fe801b13dc2798bae801718042f982dc801304e408c880c800b245c48f8339067a2482001c193000a36dc22180710d5e34fc6d7800d1b56089c74081470006008c6258dad004215e47a28db5007a00243a1869f210201ec06e8668801300146db8443004215e41f7838d001236e46de814700e2000c0118c4b1b5a16a4771800b073a0ffc25984130f6e019c6dd819502fa3692033c5471b4d00860048db91b7a00146db8443028e01c40018023189636b42d4800d1b563b8c6d7827b0d5e34fc113880b1a75000e0048db9012600146db84431dc601c46d7800d1b5609ec3578d3f044e3a040a38021184e000c11d40219b5e00346d5827b1d0200246dc80930d5e34fc0318ee31b7a2b6437f80051b6e089c0a385791e8a36d401e80f11f89000e7718daf001a36ac13d86af1a7e089c74080630016051c360874f00060ac415b8fc50042368a011cdb3032e066c34e4009800a36dc6088579001a051c0028db700e2405c6d78dbd00460a4c6d983a70136110c7718dab04f63a040058c0d18123db40048da3092e12640f28577006600d40118db3000a36dc7718daf1d0200346d5827b0012368c24c8dbb0cd6066c24b83a708861abc69f822700c63034604858500ce20b47e240678016051c09c8137058a36c2011c0051b6e110c77180711b5e00346d58e81028e312c6d68c110af2071c24884891b4606646dd40058142002c0a38005056204bc0338005004636cc0a381991b76369c6d8854302ca344206ec2b10016051c09c81251a7900163578d3f1b5e3a040068dab04f6089c06e8dbd000a0fc46da820f0369028621a843b1b7236ec22286af1a7e02841f885430b8a115a050cdaf001a36ac13d86af1a7e089c74087e71b79019e6d7800d1b5609ec7408dbd087a019a011c197004501fe01d822900fe1a8c3828278801b00341468dad1b7a36bc6068c09020a36dc2c5895f18220eac6dc85a901421aac72481e11b6102866d686af1a7e36a4137822901410416082814b036b2bd46dc414b801a0a346d68dbd020a10f41488db31b5e3a043578d3f00c6052c1428da88297075c6204105801a03646d38db10c82153c0b2879d08ad02861288966801b01bc6d78e810d5e34fc0318147202e36e404980a11b6e003421a8395045236a46d88dbd18fa40643e682cd04fe15e46d98da3032e1a32050c06f028e110c06d802b0b16257a006c06f028e00346dd84451f3e036c0508dac801b36bc00581471b7a04140068199025f369c6d1814d026d041613f8395086a024c74086af1a7e018c822904107ce09fc74086af1a7e018c56c86ff0d36051c2bc8c7d1b52) (ReplayFast.packedGroup 6 0x299455f8ab70c3616fc337402581fa119419586610cbe00c4012802f003e156c1c28ed50b1e22320f1c5090b11033e07f85990cc20cac542852d0a1203f43d18633154e119479b832d0cbe196c06781e30c02231c654858f07420ebc2c4458f8c0203fc284832b01fa1e8c55384650cc23cdc196865f0cb615143d781f301a21a8c2c4ca5714862a2456b8a8683c72d5c24c40ff81fe198407e832b0d1903fe0f180fd08ca0cac3308bbd135e136c5f880ff01ba0b6a245c65f0cb6163c17241e383c60cac253832d0f46169c52589d51561078e320892881ff03f4232832b0cc22ef44d78bf109b6197c32d81a7118e162207ec7a309160cb4195800501fa0da43448a3d066e078c07f84a70de228ea07fca2f023203fc47e41e3945e128c252811905e2078c47e468989160cb4195800501fa0ccc674848b065a0cac00280fd06d21cfc54b8abf094e128c08c879b03821a2239fc48b065a0cac00280fd054619843ee8509177a05ac7c98f1e89170cb4195800501fa0da45338a2914b20cf42458a65094e128c08c890101ff070407f448b865a28a4533832b000a03f4145c61d067a19843e886370a121ecc5de87111f11078e0878e3481fb28fc1b480fd14a62914513833919d229442538119038223fc07fc10f1c1903f62518a2714a61d8c528400f8f462e8a002c49f06561194002800f0a561a1c4d7882917e1003e1968005065624bc067865b0cbe198407f8a4f03c618cc2328f371272003c0ca8a850066034477082e10216085c2d8400f927224bc330832b094203f4232832d05661cfc007893a850f163c170400f891615e4259848912362ef4765811f034e2264766866b050e10fc145800e927703fc1968005065624bc3308465150a2fc4296893b084609ba49dcbd718de0b6a49cc0fd0b3524be2508929865a0bda48dc5a7121919e64ea8a4a800b0cb4177832b065a1e8c1b480fd000a19e444cc139093a070476140058942001233cc92f0b4f16cc1744005865a0cac3d18004891707044c78f2a800b12740e08369000a3b0a0f1c63308ca0a9c0f18a8505c10e3e7e4848081ff03fc2448c6d12fd03fe330832d06562a9c54e849f150e295c07f84a1150a11945f8838f09020acc05c8e3c871f198419580fd08ca0e3c7e48384871f1984196832b154e2a1454e849f150e295c07f84651f6e2fc207fca89145a290c19b8ce881fb12841968aa701fa0f1c330832b093e2a741e283cd08ca3cdc32f849d150a11fc07f8509071e2a2454387d114ae0cdc19c889915890e3e28483c7079a156479f838f127624fc49e89390b7e09a21c7c32d03820bdc40640ff8cc225fc1958a8501fa0f1c2328a930cc225fc196849d038203f423f832b150a0f1c54e83cd093e2a9c31982f117be031c7fe880d1252246c49f8763127903f623286610902128407e85f3091603fa07ec6610656127c2328481093a128454282b30cbe196c07e86010ab216241c7883881fb197c32d8cc501f90e3e196865f0cb618042ae85590ae20e3c17b8498871f0cac2d3832d05e20704043821d1d4226cc7628ebb1caa39ec7638d771d5a0e3c1f880e3011e03dc33c4adb9e7e203207fccc501fe045256cc2c106d12b5e19b87d09583069c4634abd950a20e255dca4914ba341c5554a85891a26bc5de49d5950a2aca497c92f13a92ad631786250b352abe0b58be2954f16d41744a9d88ca14ac343862b12fe26bc549cc6d09352a163788a5e94eb17dc2f785fd0c060b2a1c2c38509c1298e08381808e5f16e4397447589d211d22c1c61b0b050406154810089df13bc6ed4a4f880e3f32130c5b704c122560d18894831313cc0c44a39886a340a2a0c5411701273e0cf8ee8933f141472f42039fee080a4cec06f1f3d06ce17381b292ff13f45e749678c561b6a4a8c0e9202524b62778e1e851316e414449218b66387248fc355135906c632881b0911b193c4464917865a09d2488c329184921ce2748b82905b13a46584827854e2eda410c0e7159920563038a9e901701647d0442580ae0e8421283d28fff135c40347a78522087a378cea30da324b47da43f386622332174c71d15760ba419883f30de10ba61748abd0c561c7455d86d1154e20c42bb8ab50a1214ac30b8a9d09ce27ca174c71d15761b4455383f314c619941748fb50f4e1eec28686e7153a11943ff8337149e00fc26d84e50a7d1ffe1f98a630e3a233455d47a78e3a1ffc55d477d89de38c4426441988321df238ec71d094e25fc48886d1154e13cc3d347e7982e3eaa37bc61f1f151a363198bbd135e164c41c43f38d1a2af41f98aaf0b262ad430d8599157618dc3dd86e70da22a9c3f3853e8d1b0fcc5578593156a16643d28abb147225fc30b86370f621c1c4d68331069a3e2c52743f387e62aec34687a51472186431586d1154e1f9c2bd850913e51a363688aa707e62aec3f38d7487e7129c4bf8597156a154c37b87e7122229d403c83f3150a1d843468a928def165c37b47a7893e29d454980790d191bde55a88730fce29d437b870515091bde52788730dee2a4c40587a68def25fc30486f70fce071c19689cf0b763d8c38b480b94ea25fc37b87e71eb20ee40878a9d08ee13fc3ab888f0d6a1c5c4e747ff8fce1b4458b8aa68ff314bc2bd47db8a1a14e21f2c3e504e90fce41a83b707e5)) (q (ReplayFast.packedGroup 6 0x181c4fe41738942070442c845f09023c945fb83cd05e205cc3e842f18942070451882f102de39ec728817e8fa3117c068880916ae2f4c31c817f01ae06a41f78e888f5f143456b47a98c7a1eec37388cd19ee14ea3cdc0fd06560cb451f8433865600140068b151492289c5238633065610cc5268d250a1214344498a5288670cac30b89f3119a142428683310aee294a07ec32d065603f451f82b1001a29247918ce90ec61eec219868c8b43155c26944338dce18ac7d585090af503f60068005065a214c07e8b4d14b605bc22d8432873b14341ce44338546192c30c8607109a18dc3d9871108660c242d082e881fb0cb40068853000a0ba431a810d0c3218dc3dd86e70f661c445a6864b109a16cc2da80fd02de2d0c59b8bf7169d03f61588b4d05463f3c184873d0662167c3cd8b4514ce03f429d479b894207041788ecc8ea3166454d473f812a09ba370c16f153d1b4636883768d2f146454f468f8f362a5a338c49d023119be33882e88c7318046a9439d82de13b41ce400d894a00321d2c0cb01a20e921d7cf851b990e9631990031dc1041606f8cca81bb03c4484400d820a0374251849d000a0cac00688ff0de2244a006c3a5075e29440068a46875f3d643788a9e874b2a543788a44820b037424e84a3000a0cac0828a97152a18ac29083f30aed041608287830f3504160828a5311fe291c31585210aee11d419883a4820b14dc1d7862b0a4215dc1988105153e3d6448943af95423d6448a4105820a051c5b88636820b1ab40b787510dc21c3c3dd8bd10609037624e84a3000a0cac19680dd093a296c5338a59147e240432484e908b618ac290857702de11d408283310ea21d7438784c7050f0c1c0a5c5a305d103f628485a481bb0cb452d8a5914ca2404006c10f20d10016196800501fa003406e849d0f46299c0a584f714b1052e7258a6481bb0034252832b093a1e8c00280dd02960ebc0878287152d052e06e800d01fa0cac24e8cad0f4600140a543af922a31ac483414b893a0a1c5298a970c96052c7d942878c8a1bc430a8fb31489037607e86610656003424e84a51e5626bc28e832d0f46119455f80dd0c662fc441c82f7050d0da6489810f15290a1e08c89af050e231c34780c30112203448940dd82320da41788acf122638d44d78e691d8604ec4c6833b1b2d0036196832b01fa0014006863301ba18e433783af0cde0cb4195800501fa003431980dd0c7218bc5528a4914661a5c4bd466f8f462aac19687a314ce0cb4195800501fa1e8c006863301ba18e4337868d9e32294a337c60706d2299c6a384191a1518e63d18abf15522b3c32287a306d218e46a38a648c73342420cc4a105e1037600686330c5e03f4196832b000a10643d180dd0c8a32b431c8d47075e2b3a31cc3af14c91066196832b000a03f43d1800d0c5e18cc06e8645195a29745468ac909ee1e1206ecaab157e3ca42798638801b03743308465001a137407e832b000a10643d186070a122aac52984f30c961dea2e6c64b06661e1220cc7a3157d037600680fd065a0374532866108ca137428480fd0656001452883370b9a106407e8e2a8b9b17347cd87e715511066322877b15510e9e3ba8faa81bb1984232800d09ba1424196832b0f4610643308465001a137428480050c0e1914279877a801b0014006850901ba0e9c72584f3065a0cac3d184198fae2aea1d3c7a3074e13cc55543a786561e8c529800501ba181c3d1864b0d061dd400685091f562aaa06ec0fd0f462afc195800d0a1203f419680dc85171c3c2ec8f1e81bb29445328aa908323eaa006c28b08ca198426d832b135e126c1d3844702d60cb43d180050cbe196c2c280dd0542003431e866f0f651a262798b0c8cdf1c44303866f1556294c2798c8c8cdf0ebc5248f1f14b90036196832b0cbe119432d85850f462b6434780fd000a00345328abf14a20cdc3228c9d0f09003607e832d19e20032143c65f0cb60a1a06ec3a7088e26bc06e858515820b6a145c32b0f461b9433089af02d603f400288390b2618fc3378689155628cc1458a488d1300140ea466f94762afc5548a510e7a13cc3d4458f86663f3a1d7c4f31c95075627988a881fb189407e852b0af504a673f87750a7d03f6196832b000a03f207fc601093103f625184a70382127c08c86410cc22a1431284650cbe196c2cc85971e7a20e440685090a5a03f465483f505d22454712890e81fb231c7c8817a81c313dc63240cf8c3619ba00bc3a90b09003e07081d4800b003c00b8005094e2292037c5b315610016330832b002e03fc542851d0a121e8c00284b11e7a0cb40e08119065619543208597101a01bc2d988bf129225342df8e1680df250c4a789551246186c29c400f801e005c012c6350b35003e00b866106562a1407f850901fa1e8c3198aa7065a003c012860100de1f44198858705c901be2d38ab2801f295c0378ad7001e16cc5d4406f949616cc588402581fe1224296852901fa18cc23286611e6e164403782170251005e07f84890656147428480fd0f4618cc232832d0cb616640678017004a2d5c2ac82c30b2100960128a67163e09a20f1cb470b7e2d22012c0251a4a2aaa012c7d104d23ed419b87bb0dce3eac58e40178cc20cb41958aa701fa1e8c07f802503c6119479b8017075e15642c4c2e914a2) (ReplayFast.packedGroup 6 0x13dc49d867f0eaa29b435684a71371020623b8b590eae05cc345893b14e20c64432867f0e4e02042958c5b11260cc442c87ee86332d64306864d12760cac694850712aa14ac232867f18b600fc271872706320c6c4d4826d0aa21f92040ca6914da020417448599276351a3f7ce530fde2dca34cc8590d311d7642c875c80672164019446b90b211aa405c85910150e9642c83a487bf21641ef46d790b21b5a54ec8591f492a4e42c8aca8abf21642af4a4590b22f4a518c8591585288642c8fca9433216470449ff90b23d5a4fec8591da91f2642c87c893ab216473c40d190b20342155c8590555204e42c8812924f216462548af90b222ba06dc85901b51d5e53b817308ee1a2c53884f70b4e24ec33f868320e61dd47918fa70eae14247d58ae11ce62dca3abc8931aaa2b8a290c78d09a511de2518521165e114423b84a5124d11de59683bb12aa13dc08784770eae1ad473787ef166114860b98a770a4220cc6aa833119d228aa4dcc10f1205263e0f5888082e71e8c0b9498d98da138a432c5bb10c925562dc85b316bd253e3158abc8edf14ac437417394d61dbc5208a6d1eb205ca3b7c76f14d52536126828f0afd25262dd85b313e11dbe520868b14e20ba42d98a6d08b624ec53b8e7f0ede1ecc2848fa7112629ca130c2610d8d1e2638b81ed052a098613087888103393c040472f8e5e225a4a1c0050cc5233e1e688cf090124fe5b48e6b16ed24ee32382e89273147c2bd492f8c562ef40d28838925314ac62d49238c923ce248dc31b02fd23fe27d8c68914b16d46734899869a3eb241ac4fd17f920a628e88388fcf1d1c17447d78c923d92059c0b300f91f4667b8ce88b03160477747cf9ac20fc472d47af9dde3b7c2c0c5811de51ea62768c8c8f370a3c53a4777854628ca3aec44d08a62b0a395c9a30f591b6e1b28ffe8daf3d5c4d646d3800a09b2350c5a91e211a6604b8c868d2f197c1c542618de6098233cc09f000509461288dde8ccf001413a45d1809e3d340628c7d03ae1a622e7c08d0126372a2d1c0f30b4511b6195831e88d7392465940338c9e1814236846b0065168e0cb86a08b1f013c0fd45198cce37342a2442f885e2b32263c05503f50a06322864b165508de0af856683a307441408236821705e4236810a8633069c18c88c6898718443e74497869a0ca418f448b807e25fa219c98307c307b44e943a78af603b474d439f8c8a1c1207eca3913720f82078c0f1174216f450c40f18b7616e44ff406f944228642db8bc8801b154c41a400580de127c1958005001a21e40788a451482182c2cc8a4b07920ba2078c06f093e0014078816f1516129c002806f01e205bc0068909065a0704237810f023233d2078c06f073e0034002832b065a03f42538509093e189408480f105d20704633890310f204644838dfd0792166445f40f18c4a142408483a70382127c08c8dfd01e214340e081191bfa043c6b38a96874f292454c84a71216127c7ac8a8c821306040bf8d8d021200bc06b83ef093503f6037832b000a003407e4173894e240a07ec87905d203f45378173060f166455141738c120f2424f8a8c81fb0ba450080fd0b322a6c30485b30ef503f607e8c84829718244fe40fd8e221d7c71d872b098a173c2f186830b460c2424f8a4480df0034002887901fa0cac19686610cb62aa45328a9f14a205bc0a582e9060e1b54388875f0d2e163c71d872b021a2a542e7817300de3232183c0fd001a052c1d38aa882970cb4006850901fa001454f8aa90a1a2afc31585770662299443c8c49065629440b787110ebe0c1418385d10bc632340a584c6873f03f400680050b2e2aa454f839f0a1214344498abe873f03f42cb832b14a2001454f816f065a29940068aa9073e3124388875f060a178c3954415835205fa1cfca5114ca0cc419b8831157d0bc622d864b17b10a76315839f0db60fba143c877161509ae2bb86e70a123eaa07ec32d001a001419580fd149228fc523826b0e461ddc1bb8fab18060cc428485a514a509ae19580fd065a28fc8398f23086503f6006800510f20cb407e86070c9609ac52e8a99092e05bc28c829d14661b4c36686330eba1c3c39283771d460cc455585770a12130c26285e302960c22135c00d000a21e419680fd04d6296c3788679154109ae28c8d810dad03f6178800d0c6a03f4258423983020424017848a81fb003417880fd0c66001443c879b065a0a1c1358a8d14b21ea411c428790f2296c54c86f10f522a82135c45b001a03f400288790f36192c330865f0cb605bc1438a6f115218f43d987530ebe0b8c57884c3076610541dc83f50a1229fc551843104d615142ff86010ab611342c28bf4850f1e6c0b7800d000a21e43258661050e22a431e87b30daa1d4c3af82e315e220b41d9841507ea2a240c4809d08610a1e00680fd0c66001443c879b0c9622a431e87b30e221d7c5788e3b0a1215dc198828684732a2c52c87af152d03f607e82f1145e0014518832d001a28a4519879b02de116c11c8a3d0c5621e43d442f1801a001443c879b01fa0cb41788a33146228a43d78a3d0cf318ac3d442f18cb61984196832b000a003431a810d01fa1e6c0b982f0891718cc531817f1b1a035c0d48e89034e122c1f742f188be19842408633076621e417482f114be19e43d48aa285e3))) (q (q (ReplayFast.packedGroup 6 0x206c52a42118c6a12c40e086190c6e1ef438a863505ea084450c800506f23a84111826d03be3ab250cc619158225ea108c63505ea186400281c11432297451f84f3042216d464d84c314ad286630c8637000a1eec3738651098629745828a56933f255c40c896e88df3bc410f445d99360ade23e86628247140437f8123056d0ad60628a7504d9005630c86470c6a0bd430386370f661d4c22e801508de046445f8c39151e286415a86ad10a62a6c52584ff116111be30c86370f7a1c543d986070c2225f450c850510a6292c3da88b11395048e0a48074802b117430c86370f66191c31a82f50b66005473f8122802b186431b87b308de127400a81c1000a326c261899e88bb186431b87b30f02297c22e8df914b1117630c86370f761b9c24e80b714b90e4e4b881ed137d0ade37f85fb00ea021c24042b58c3218dc3d986fb1cfd04fe1fa89d68247191c30c86370f66181c466902d0ec6293a00ac45f0c3218dc3dd86950f661e543c086470c0e16cc2aa8b1b11121b1c42883b309ca127424081c110f2043446684b3002a40b44854015809204f409f8123056e0ad475687ab06ce0e4c22e8eb3039a0052527c331152e20cc5464a19a0622a024cfc5b30c8e181c42486828a6314cc298492d8b6639fa3e6c7cd1465246e2db902c82db18d40b641938ba6064a44ac1a712351e6e27f8a4e8ca703bc44a45cf811e173a26ac3170f35118e231899e82b3056426a41458c8e0512162c60905890a0e1968eb0836b191c0da41938ca6064a0e9c28303a5157e2d9892c851313d414444499b22157a205cc4f1431047e2768a7c81af252420580d7023e1122097c0111efa04bc24d49d98dca22a2457c4f313b10d7e1b0835f115d2d2627984f917312c2e27c8b0a968f13b45bd4b3789ee35a20d5c1ab0aed2cd60bb8b3109be180c7904b3182ee1382569c32d15a6060a597c03f09bd2cb6579817c965738146758e7695e70d847ff475b8c321d6a085c2ad02152ba627984f915d12bb627b84f9170d277627b84f315d9276e57989db0b662772579c5b70b762bca594c5b717952b9e27b84f915cd2c9e27584f1176527c6073827093db2c9c4f685b513e12c9e2db85bd16bd2c8e3738b04963b03a413843df8c220f7a58cc95102be120258ac4a105e52c461fb822f013e37a2586c45f09fa136c270873d0a5a231a585c4ed17151e7e307879e960304640014aff95a609b257ec9a304d92b9627b84f315192b8e60e8a451c912b8629584fd10710d8e1b188f093af14ac4eb45ab8b5614247e84a1f909a392c71646eb8c2e287a07cc0f901f61baa44ec455089e2272101c20300212b7e0d7853495b338f401f4ad39ba209c2567c0d110112b2e229844d01b5149e31683650a4e15da564c5b507ee379a562cfab19ee0dda560c63714831eec37380b6946f16e47c646cb854a1b2a4f7c4fb0cc51b2e3658e3292ab1b3c00944498b8e11244a4c46109fa0aca40fc9af20690f9619683e48e7b184432784610c090d6e1ac835b01b51bd637a895516e9131e13684c704e11bee51b82e88deb25542da8b5c8d8304cc08a46918c2a139c28689f2873b11841ce4515835e036a050c34701410e76308864f0d810cce3228fb885ab19143238bca857b0d4406d428781a218120b6c60712760a1c5158abb02da0af45208a7105aa0ae439689490fde1f0a16aca6d067a181c49d816f073a0ccc2dc85b30b762d6c84589ef065a130a15ec49d02db2aec51586191f6a1ecc3d887110e0e290419e82a3103e1ccc65b82bd0e7a3fa40b682d50a2a1a4427b84f316c91a460cc86191276084471185b303a21bd4813906d027212c228ac7111fd224ec5b38e7f0b3e2dd216acfb50f661c447f4873d02de05ac15187b10e0e186419e82bd103e1ccc21f8cb70332142429b8a7105aa13ec5de42d58c3224ec16a82111c4616cc0e885150d221bea143c081050e2aec3688a549577020453c48778b663de2396c33d1e4e1c3c396850910ee3f3a4dcc50d19c921de0b585c6866705bc27687c30e1e1cf216ac4f709da2d8a143c28715a60a1c16a8afc850f0a1c199887715c922160f2824a8dd73d5417246d79b1a0b920b9c609110d0206040849f14ee02044dc8173069a184445084e506521b5c4188abb12762144303893b110a2b8a0b9ca7102e616ec4e089b914e205cc3268081065a2b020b9c9b90dae2b140b98a710c0e26e4040893b1592290453784f30f861c3c51582a3138229b423084fd05d215541178bed06120fd43754ac98102184449d82b91ee62b7c2728850958b26e456286d786a61b5a562ca4114e2181c49d816f09da28ac3e1870f1f9e0cc44188dc914e52b0e66183029577020432684c312aa020432684c316ba16d45ba49b994ee05cc4dc84f309da1e8c5b549b982e602045388a550c9a2aec315800513722b062618954957718ac4a489b98c0e24ec34187850f660cc47d388310aee2dcc284877a929f147c24548658c562c9a42cc77f0d6637ea1efc45f07bd1fbe2798a6e8fcb13e42798b5a8eaf14ac4a74727818a3d42298c53101b51c7676e8fff1f6105ce24e8081810205cc1a686c902e602041a686d79062166a24bc9670dad0c662bf85f7092d02065358a5501021d5c0b983190a561a2e27f847788ca402218cc68b14e20c642d9871c8633) (ReplayFast.packedGroup 6 0x20fa290c5551ef61482567c039070d2b0650385bd0b6e0b8c5c74aaf88ca26a216ec5d105ba3ff249fc9d7127d0e3e22f838e949f12342bd4a3f9bb2383a51ecf5f0afd15de061817a834f05fc0d381a90aed28a63a58c2c90b7289c30b885a944f181c426863708bb2cdc27b845d0f650b7674f82dc9423181c725884d0c2e21ac66d8bc493cf279c508402b80560f547a7475789fa1d5a50cc5b90cad28465d185bd143528165bc8b6107ee2dba4fac1a5091a171a4cfcd77133e3b123e7c7cf1cb117d676b8edb07e2360a1d8c5f50be60ec23cfc6030f3d11c63408c0519461ad423849ef8c8a390241bc8370b7216ec4fa49d793ae27bc5d84837940a16f45bf47f399921fcc41b49ef876a0ee45d049d7876e0ee45c2498d8912263249bc5bb126d26de32789ee933f0fc4763498989da13cc5c4483f8c1220fa0a7c79b09fe053c60e4961975a0ed45ca4939876e0ee45be493588b63852305c60b02b524ce2ba859a926324c449a850d12651c6638c802f081d222e4458cec8e931d244db49258f923a72480c02f07a91036206857a91af41e417548b98aba1512445cd45044a2caa429c0390711206628284308ff714047b847939e961e4a210c4211e591f7e21483ce8fa33b7c6f282571ded1a861aa8a928c17182c11389008c173c1c3508f12853f10845ff407b853e426403d42f19e1e3c341f88d948073031406a81be806f182c1784003807200dc001479f8c020ec23a4c9a707ee26c23a0c4f7021e0ee43a488108d1b036482f43c98c120f2228dceaf05c113865228ace89832c9c5c684e7172d11768188b46823f13e408f43a189f213b44fb42c58c5a24e211ec4f709da2a2a0f1c46108ba0e8427041139a3e2c1200aca190029044645c829717d604440898a44802b0054519899f002a18f43dd86e71e3a28ba00ac01505d1048e31b87b320e61e0416240e18c96214200ac0e1002a078c25081230982129428d823d124a33a211ec6190c6e1ec4383862b0b2608f44f18a111f02258228dc6190c6e1ecc38886470b6e206481788508983262407081e30246130430c86370f7a1c541bb851b0d191306002862b0f3e164c30c86370f621c1c11e8a49154a3e044bd423d8c3218dc3dd86e70e81048e0708015047a129426081230b6e1d8c4e944c18942186431b87bb0dce191c31584c1109a16dc3a089c8898313945d589d70a56079a11ec98903c61944307861901c218dc3d88f27000a3cc426087d11556313411e47d18c1e19440028f310c562bcc73388691595130600a898903c6130432a86191ad909ce04c809504e513063078651000a3cc409141e3802a078c25286190c8e128457286fb1099078e00a84a503c6005426080e08e831f447d544c18c32191c2508ae5109a16cc4298a4a83c7005425280151312038430c86370f7a1c5409185b303c6001440b862b15e6399c565412389422b9409141e38a362aca070c01503c6128425280e10c8e26fc2db88a883c70054252888b002a1284323861901c21d043ef8a670c6e21343d987b10ebe3c9c0f184c10b261fea260c59d14ba130452d41e396862d140f18fee8fbf128430c85930fbe18dc3fdc7b90d7229842d089708fbf18ac070857b0a12296432386190c6e21343d9859d0ebe235c52d4741911600144c484ff1ece005430c84a101c2191c31b884d0f661ec43888f2714ce1f7c3fd8741147d1fee2cf8fe9147d1f7e27f84650fbe289c3fd47df8b7e1f7a0f1cb4b0b26078a513c50903ce136a445c015094a267c07086470c32222c42644d38aae16fc2694989802a12944c44a19894a00524c4c61913123c8c3dd86e70f7a1c54323899f1ba621342da8a7f1f56146c466850915120cc42d2499f894200524c4cb390c8e186442685b514ad261e1e18c7292b317dc26a857e925b19847b5491b99aa22da480cd9d1b4216a46c948338b6a3ea23e6cfab155e22ca3cec647123511d6323860717b911762308e8b0b8d08461d9814a824718646fa401585d2005447e8211002a048c22e863d0f7a1c543da89ba88bb18f43d9864712b216dc23a849d08b9048e00a863505ea048c08c879d0c1e28bc0878e0b187607042a589428f3b18f43d98647146a24b4517445d9cfe261a091c63505ea048c3e680150c7a1eec34a86470c6a0bd40e0845d115216d44b68a2d14562fdc086814088bb184457483c70f3a001422e47cd8c22005410887cd0a0222c451388cd0de20cc451e883100491f3600a87cd0b6628d23e6c63d20e6191c30387cc88eb07544c442119452005600a821108ea20cc30c86370f6624043de87150c0e40c43da84511385253e403803e92031c443238957133e16dc73f88510ec625dc2768983129e25e2419c4750422186431b87b30c8e26fc2db849d1cfe296223ac2110c6a0bd423a860f0c3218dc3d986072062214c4668763066220cc5298a8911ff140c45844758c3218dc3d987531202048c08c8a59021e11d40028c3b11fe296a091c0050245084630c86370f7a1c543d982111432293c3da83770ec60cc44d689d2949f191c3038957123625ea50cc64714ba26fc2db81d48423070430786190c6e1ef438a87bb0dce18d417a8211210a28646bb859309621aac0028ead08ba2fdc527822706f1293e4bd8b0512e9286610890850c6a0bd44b881c11202)) (q (ReplayFast.packedGroup 6 0x39ec76583a116a111767098a2314222d5c3238b05178d02862f481250942035c043860f0c6a1174002847315fa1274319863507160bdc28e800b06621ccc0508e4b07422c7a239c0050bf218cc307826d0132045c2508133071511762f480871f6a1ecc06b8125093a18cc30786350c0e1174260849509420e2c239851d816a123424544c199aa246c2604495879a3ed43d986330c0e2914099847b08fe18e424a847388e6130432a8988898311cc3228e4b114627e428689f6892b19140bc88390a12228c56b868888e7191427c8e4b114627e42da85bd0a1a283222ecfb50f66181c59c8e4b167e27ac81889e887170bdc07f40d78bd2049424e80870c6a15141fe83cd078a117440482a701a2246c25082f70716035a22ecfbd094237021f9c62d06560d7439587ca875f17e42a243a186ee1b4439190730c6e185c43585b5179908e631984fb150a11ca092c125047218d42584239847200141e8812515fa18d404382f70bd20fcc1c5c00504ea02540258075074215141c583ae8743001457e83a100150fce3078005136e17a431982a5064a2d5417083591139049611c80050bd218cc1e8845d024a0d744a6826c824b12946e98125010e08e416785e907e611760028afd1c661b2c30082b504ea2b342a243af8c1e151402b846a87433a74136438b856a2b32167caa714ad08e611c860f010e0b3c65e82f18c0e18f422e81b6859f26dc28e8991007e0cba11cccbd1ba62d720dbcd3511510496092885d109906c606c870c81ff17fc2fc80fe822f0f341e284e081af32f44ec40d385ce1252043c593010d02d606b88348143034c36c8d5b0981021e05085e9010e02d424e8117065a09b435781b711723a7208bc2e7065a09d43f9828312a222e205ac60f0ca21fec1968275075e17cc4a88544810f02842f482cf0f5a021c1a9886f0712127401c848d17de0b6c153821a810f183c2f480a1059e37843d685230dd2021c0d887f3071619843f2863308be0e24414807706e60ac437583a1105e230c08b85451172180475784990fa2124405a82f0822f08e408b89de8fcb18cc22f8a8501fe2c323d6c4a101410b3e2f482e70142183c6f085230dd21f94326836306a618b443787ad0cc2200c50085e90c1e117c167848d05ca18042a288cf078a034445b8b4a8f5b21bc316835306c6193430782e708be0b3c3d6848d1eee15123f2c5230c1e17a417386e90fc920a677882488fcb1b9465e884911511bae4f687e487430e8430a86ea9007198432d860f01ae11841c2892d0ade3a5a3f9cf6f0ee11eb60a4847b036231a2374c65106520d1c50b83870a9b06743c94523893a02821d0c6e507421ba2161c3471d39028631a85e901420b0c29184b107a2183c09881b31d2a180c30082a9118e151428c854d0a0e1eb47de81688f5b3a542fe81b906fa3a4c401821a8a9b04c47de81690372263474d8e908a4718d405085e905ce12c2161c63306520b0c13a83af9182090408083291a3a0d1c152860f15fa1eb45aa82e5169e028c7cb8fac858718cc50b88c106520d1c1528b6d06ce0b9c1728d8d08ca2f045678246814302842f4860f0a8a17e4300855d05860ebc196826d1ee23a742a6838688e713ec41443af8c1e17a405085450c0217cc2fc85ff075e126409980a10a8a17e42f9860f0bfe17a430083af093204c423943af875e028430785e90a8a180416182e7023211cc2f9863902fe148c0844473875e028430785e90a8a18041618d49023215142ad855d00ee1154044805f183a22d43f98e4b108d0ebe3078abd0bd10b0e1948347136e0b0c1c142bf85ce0afa161c32915822d8a050c455159a245c2b785e90c1e2af41d78f8500ee0b0c05081810a9e277a161c5e91a9201dc3078abd0fe2357c1d7863307660b9c0a481b108e60b0c1528a63140e2ae430b86370f661d4c445854b070231a2239c7f10c0a11645038aed1572185c31b87b30ea611cc54b488b911626aa503c6151f6a1ecc3a98a06957b18cc4db84fb0a3a0ca455e4821854a22320dbc32d04ea20841c540a19142285c05081b71fd92d8e1528347142e1dae6c6876a95cf247c124489985460c222f4c899145a0ba42da85e915ce2d725b0c4a51209226630c8b610c6e1ee435c85930bd20f4410e80150c6a32f417489170b6a012c54189751366134c1798165151222641414b618bd234c45ae4b5f8a5638022f4cb5f002a17a431a8917030614440ef8b1513652d7e24e897b022625d25aec93b115117a6303849d197a18f43d9884912761a0a075c5e912e9021e0a48089010e03ac496838a81af02e406b4b5b869a26b25acd0310f65262672289890d052d5e30386831c96191c5d44aaf8c5614ac5578c13055d041681281048fcb24ec3f288a8883713e420d41a98352036a5aac6d713c12b064d18e4293ef27dc2db8b8e940f289c5608a0705c627dc2da8a0c9423384c508495d8b7216ec4ae49a5893617fc2c8496392c616f44d2468989f21a22507ca130b66283a5a7ca450065228e31e88a90f76228c4fc4b4d9b863faa2bbc0b1015e006c2bb4b4b8fe622a24a0c94107ee24f25a3c15309352d164d3809f12d1216642c86c692d707744b547098d061c247c04b439b7e2e9a0f2c64d03ca253259bc35510612cae062828f15fe10b41384b2789f213b45c84ae983da) (q (ReplayFast.packedGroup 6 0x1cb2073c0e71ba1088e0348093086a4112105c27b0446082a1c9c39314bd1fee6e78f3e8fe7022479f80c3003604da275c621149d0bee27582fa8fcb261c06847d197462bac19c8b3a8f97251c48e833912551eb646f8bfe838b07143b8475d803624023abc64304e91d1e3d386c8892b37cc6a583f11be10a5e24a8eec80170a5c005473f9efe327a21dceff08763c0a375c4ff083e32a2367c9a30436031457f40d18dd61512043c63301a2021c60e43a582661b3c1d2821a8e5f15740f885448e5b27c457f472b8c9e13fc44746cf8c661b3a143c60f0ade0a1a391c2a508d519e61548d42815f23ec49e811906d202bc33c470d95aa41ea380c55702891be608880a08dd7017c522447987860f2c0684287879a11e41e282868dd3182451b44718c120ee423846278c4e18344aa82da8db322ac47a46cf855235aa2eec13503461b3c5f844638172118a0ecc27104ea076416145db877229ea2b5c0550ed911c623885db0bba33642b5414b82960ba2368c4f7120d0d961b28aca8d97329c0dc8ad28d130064015463991020ba2317c0990e7d17ee0188d36899f07dc07042b38b762ba20efc16f105905b60b6801483a31be40e841d5800a130a0d6c649154105b626781ad0bf614143088f730c5e0ba42d9864702da18e20d6c62f05d216cc323816d0c722d6c31782e90b66191c0d6861903a906b617485b30c5e17ec26781df0a0a16cc323884d0c6e1d1c43c87b3076611843ca81ad04ca0fd415941df8c8e02140ef89c88c732aac46480848bf718bc17485b30c8e2b9442881d583aa28ca2e9ca010d0505b67da87b30f020ba436381eb0c72133c3448fb50f661e0417486c703d616cc31c832d099e1e5431a86090aca060c48b8451045a029413283f5089a10b40b688110ba6130c2fd80111026329c58c82f28ba73ed43d88f270f66191436585d3065a185432786630bda136c2848f9b067a40bc4f98b128d97277472546898ca20cb44078183122e08fc052844d085a198c3e485ef1f5a1a64190466f8d5e33bc7d64639899e18bc36586890aca18e433785e91c9616cc4ed8a0f141a0cf46a046cb8c5e133c36586898ec21a247da87b30c8a182457286828d973ed43d987b10c8a182431c866f0d1239fc34188af0e5a13cc50146898aca1bea337cfb50f661c4432286090b7640b41748023146518e67da87b30c8a182431c89e513c616cc81646399f6a1ecc32286090b7640b4524462f88a2133a2f4c4ed09e628222e9cbab0d051696017817c899f133c5168619024607ac31b85238f661e0428ec6c705d1133e27c85b9024607ac4cd44c190922132091c48b0142048c540448b8246028422e82e90c8e3ea2178c005065d048e2d38123036f21245ae4123893a048c0db82e914fe0b1632385b303a906de24584c1036e195457682c505e106de245812309822a2417482c50b6606da260cd310cdd098e04f8262824713e405085b91c96048c1db8aba895715e42cd448b81c20052091c607024617542e9888688e70d1c365445d954e2a021f0c64b107d0e2e2d285470711078e27e81e285f7191c564412989ea04a2156c4510eb9019e27e806681f30ab407c42bf8c562b8203fc0e300fd054e3088c3681c3054c0708917101e03a424b40e182a61e9407041df845e2922070c1530142077c15f884905f60e2c4b780e112d90bee0ef815310920bec15f83f307c207b44cd43e193761864426899b0c9607b44de42fb82a61e940ef8153057e028471389cb150228d452585bd01c10afe31a8283869a361c194849708960bcc0dc838683bf054c73780a1004906ee17383470d5d054e0a98a8909f206ec5558d190c7906ee0a98a8901422acc397849d152d062e46b830082a70f8422e818b02a60ba47da87b30f2a1e040c182b9045a09940dd8a7f0d2229f20ddce8507ee29b20a9c18b02a6060c48b80e90156115c00e80d9049a0d1c7d686af05ce3dba0a9c18b1f6a1ee43d98781014218d41748889065a060c48b887703be012c2df84cf01d21edc74d8345136612c40a9862f1349062e1968183122e012c0c586ff05d2423c18082bb05d616cc11182fb12e9062e48b809d065a06ec15f8d311f6a1ecc36a8615095629ec482810f0c76062c3808a7c8377245c02581831f6a1ecc3c0832d014218d40ef82e911121154055801d068a26cc17981bb070e0a0c147834b062e275222ec0a115022a9c17d43e1814211cc22e898307c2064c54489d313ce181c27c8f63103a29e222ec47308ba130424e848a88bb270c2dc845c8917122c23944cf95060eec548447381422acc05089cb0c2a191423984cf109913067da87b30c8a212471144959b160fc4777448b87e634c472544738b7a2a0222ece4b09f2270a1f9c5bb0b72270a1d0c93912c10e2e4ae8962824b23e449b88f681af392c55940a18b26002a043c1330931002e05081250016127404384a1059e035c303863d13121eca06bc6070c7a2d6406b42cf8eae14ac24540d7838218d45a488a905ee3262050c1250942021c1678087001617a43168125093a18f43de87150f761b9c22f860f0c6a028400282f707e6079413640a1958a27e2005c125010e17a430786350c66127406b84a10c7a07043d987bb0dce028422e800508e60e2c17b8afd0a3a002c64c8ed11b1a12341988a111d92) (ReplayFast.packedGroup 6 0x243212fc48d132d090e33185ef063d00ae00c8cd5005508260bb8dff166103e632f85ef1ee90266104803f0a5a193c1768329061a0c4432f820904be00fc1d6823f06ce101c04c82fb0486108c20f83e304fa2ad430285630b2e03e478d82ef052e0cd602689de81f32ad460e8f43052e03e433c4297802a0bbc80f89b3052e268217dc09915950bb632784ff041208fc12f8663007e17bc472824301323c84565425f89ae00fa104c4ff0c9e08243318315195108262f684ff09b62cc42268453133a17ac306859b0912082211fc25f09fe0cac327866318d2205c59a8d2905da08fc56542ed8bde0cac40b827108da0294228844d15960d6c3e4872705de325a13bc4a108c509ae16b801284bf1a2c19584ff0c9e135c2028663065617bc79089e11eea114c493420586d22c020e7c10f145d07260b78fab03122bc4285850f06ee0de419a825f141506e617d82e88347233431e833104d61eea0cfc1a309e6067c48541a38346244c2d98e4b02b624520d1c1a30c72001436c41a38da213cc254890a833f1274368415b8fd605c40ad419d8a0a13fc28189071212157c485417186c60d94478415b82b6244c0b6890d0b2605c448788fd11e60bcc1038041043e1e9c06280d507120e2c0df417182b60054489415b91fa1fac2cb890f11e61d1c103804105da1b24229844d13fd05662ca890d120e240c1dc87a30d52242207ac599121903960718c2b00761e4205dc9851b4102ce7d686af05e606e424b4073866e1cca034c5970e8d011e70c8e2f0452355a022c6170c3d01060238d8f008a000c780809302b2388402080691e0610dc2488e6301e606640b8827680d31224022404781763ab2022cead0a9e3ab4022819f080205340df4045808e02cc0018f011dfe039435e8993147212cc0228f03097a3a34756819d067605f2022ceff00063c041ca84351cc602cc10283e701ca1af44c983ff0aae28e436180f5008e056471080f300d2024c2008ccd19a23c140ad85c10afa16742df902b1dbe011433d81cf034601cc74641a380d2000c780809302b238840798395008a19ec0e48ead0346264c51c84b3080204ac77d81970fa60dcc1a082f902fd04ae18d8e9c81cb000c7808eff1cc602cc1ca8435008e056471080f300d23ab4049804108021fdc0958cc70f4240440c782b11e063a3477d902b1dbe011407283ff0e8619f40e68ef710262b7418d852f02fd03960018ccf01c908160ac8e2101e6000c7808395086a010466787310e6a264c7b483ff0256331c3d0901105623c0c7468efb01cb056c0728add063619d40f24047808e05647108d8f0166398c07980031e023bfc1ca84351d5a024c020854f1e0a08147818199198e1af436289930e720ffc1f385c104ef31140718ef8840b056471080f31d5a000c7808093008210046678cd3059210ac21481711bca037c6228cfb032e3a3477d837d1885011e0ac8e211b1e398c0018f011dfe10d402080471df902ce0ac8e211cc6000c7808eff086a010420982771dfa105c6f2804b1b1e011e10280470f8e1cd439c8f690d4a02cc3fb42779cc6104c77f8ead12a2379413b84b71b1d0b262a38e9a84ef037c0ac8e2101e6000c78084351d5a024c02084010a9e3a6c781819902e231120c2c1cd0f7d000e75680031bca110421185ca8007000c05dc4010885000e04e808d02b2388402084011b1e037c0c28e8d0006111c24484910d323c0c731827701e606641648c448007363c2478efd02b238840208eff040a000c34d8ff10d761f1c05d843b0fee0ef2247c441083e172c756444382c6022213ec4430b0905660ac84a50ce105c6782827f1df105660b881591ae105c60ac817084a705b453b4219891e166a0b8cf531d590566020840102b211fc0b887b708ae3a6c781897f043208142508967126105c60ac84011e59056620084a11d5a11fc28281bf038205840ce81a10d5e171c2318f471859010625d8d8f1d5a100409c854f037e067c731813b1c4206840e0803902e237946678e5108261abc0ac88a11df209f425a804104a63b7c6318ef684fb3ab420081390a9e06fc0d08efb0976363c77c827d02c23c0c0c781711bca037c031808d0d4e1c6c164c43f1e0905c67568139080220f40b88d8f00c6254477e8ead031e06740d181a1033e3a347818efb1cc6023c09d8e2104f23be4209842301c609f47808391086e2c1c16444bb82721004044448f8aea26ca00bc48f090a005a200c0ef1d590ef62468e62873707641c1423586c6036a0ffc1f103e62d3a0e8c64f1a51010e27286550b5619b2007c6590c9e1944209824f03a231bc0ff81f10aea099c74e8431077a0fd47be84bb097e40f41a18fd5060208d4200843d0086211400741ff8cb617e42a2842b04e9074632d826d0cb609c42ba864f0c9a104c127888f12b612ec7a0801106863f5417e839b07f21cec1c882c903fe0bac3a285a903a1223e25d82988abf116c2af488b8bae26e2443c6511596348443bc23f04e11f6e27387da81031664040461f8c3e186c57d4515888a1452219c433156521465948a1a908f183c571483983d6038240ec81d0d5d0cf619e86f6905b0a9423648298c1229c2224c1f30891207617982ef03723eb2334cf3314a901f60f981f11839000e001807c85570aac19341db83b619a2401cfad065a))))) (q (q (q (ReplayFast.packedGroup 6 0x67e4758f08833b0d1c07e41859c9a1bda0adc05704e9056628f8893094a056c28f815882b7147c27d892e82b3355411c412985ee146a07ccbeb014103d6001894e801b03d40ad890501f224340c28913001a242c2788205120503e6482803512161664089891281eb03e40948159121a00d40cf80f502b306144898159030a128c489412981f2245448281290b3208240dc890e825303e448a812905d103e60ce80f91209067624f8913030a243401a819e81f303e448a89030826070c486819d0b32244a0cec63512260614486803512163ed43dd86e7160a067c4824129922606144868035120e242c322819f025105660ac819d122904a648285b50251056607a82e902b624142da8ae5120e3f9c32383bb02b2403c487419d85d2242c2cc890d033a084a0cfc90b05d2067c48684b102b62454174845f17ee141424f810d0b26244c48786150c6e16fc3d987bb04d21b54373850d0f9a24220cfc1851226127c0cec1851226240c0cf890b120e157c0ce81d11211084e48689030387241427885650c8a070c104c90d030a165c48941b9921a240c48384f5073d061631a81b8801b06144818905001a1ad43dc84a31f4e244a102c3b70295070e382890e837306e448a8897038607a623a82e8838713cc3c1890a8373244c17485b30c8e18543f389030772241c24e8085121506162cb890e81f3127448540af8b520ba201ac4510c1e00d44db8991000a113c78a403585d2114401a849d0b2602bc32380f90c8e287c2da886b14fa29ec31d8b6081f3195442d40af88a200d42c980af0c2e191c4198a82815f00d431b87b90dde1ecc3a9864708a202840f580af093a164c2a18a270b6a03e46a6886f0662233452b40f992ea29f453d8a2d05c62a0c1038a6907e208aa01ac5990b26127407c84510cca00d207cc783173d02be057859318220614228860f08aa01fc4af801f0156080c68280051f7d02be252854f0b3202bc31982f31d8d02be2a1849d030a0dd4228854f0c1e11542a48d050f06001403b81190b32164c30780af01f206e434788a105ee38e2057c369015e29dc1028d5900f22d120dcc10911b106be4a08952830b129479e411d8b6e392a07ec2a516a903e608f8cbd1c95039617485bf157d032e03f8fbf12bd02b61ee880680ff257c7a2807e806b32b401a8ab681330cbc634409780060cba03fc3ab0a8900d65438abf03722a7a001c4ff005608fc0fb80030aea00d2001c4ff005608fc0fb860f114215c42c9859910420054355809705de2adc04c82070005011e3078bba806b15ac218402b89fe00ac30788a1006a01fc0bc84770b2600542cc8ab705de114404b8099040e010410e8047003a3d0a04cc0151475011e177821f043a1c9c2ae8beb0a32011c246816906d1025e00a898080ff13fc015860f114200d400a85930c9e2cbc2cc82ef156e01fc04c85ff0be6156c1188eab0082025c4c040998b2613fc30788a1002a2cbc2cc8ab705de15141e183cb1d56260404b80410822087c3d380cb0555025e112858080ff00ac27f860f11422cbc2cc83e3006a13fc015860f11420bbc03f85930d46257c00a8ab70dd622e410e80bb066a3d0a03fc4ff084632a201ac035054a13fc015860f11421134229807f1e9e15141ad85f30b323c6a03fc2a509fe193c0158c6915ea0f0c1e584651e6e2b4418a817903d2307201ac2a509fe00ac30788a10c9e31a42c9823f1346026407c809702ee05e4187803509b625fc2ff85190a8a2b2c0568fbd04261f9201ac0970b32164c4d184ff0c9e31a430784b308262b2c109845107c62234423855b0ade00d475584310e963d84496811d0562159424684b102720614072807f1afe03f46be407f835e3b0403f8eb8835f0e4407e83bf01c63afa072cd7b1d7a3ad476b8ed3045216a407241859aca17d43e781851af63af475a8ed301c608a43c54185835e35fc6bc8d511ae6024c1c8819701e606120d7c3f11db23afc7678eb71c2210e407185a2823b3aa47538ea51ade0fc407e40f989fe137c3b3835d035e0d6415640999346183c1ee803f0ffe0eb43b3835904d500ae32784ff0132070c203803f0ffe0eb407c88a1023a00ac10482a50ece0b5c1ac8fd904d5082601f83ad04120f8c121420981f208242fb86230f4e0c9a104c597046100ae08e84ff0132070c01f84070ffe03e44508509047e0e4c0158015203e01a41048432823b070c01f852b047e026408e84ff038600fc20387ff01f22284015839308661424104c7dd1fc625b2015c099038600fc20387ff041200aa08ec0990386101c01f87ff04120474015c76700560d64565411d842e082427f864f0132070c01f84070ffe03e433188a1075a00ac56583e305260c2c55a86050486165c24f85631f1e007408e8d4484870bbc75042178846070a104c1c30a5a00fa02fc8d102be017a0e1c099005613fc0e1845301aa05dc104851509bd00ae27f802a8387026411f84ff08a2114c565825f04860ca40e1832919520c3c14b821705250a5e2cb801505de407c75042438132193c27f823f1a52198c714824306920bbc00a901f1971097e32784ff1952097c2f783130cc5097e27f823f0132193c5658ab51952166c3068d29061e0a4c12f821d04620074230876d05b210c212fc4ff1952193c694830f04be190416f427d8db2) (ReplayFast.packedGroup 6 0xb7c02f82d7046a18b4326860f01d20a742b787a501310a762ba8666813315fc74b835d022e19342838098852f0bdc4ef405f86c6164c0bd805e84371284283417b843631f445c405f853a18b402f82a506ba0c9c14b86d680bf23c4018862d0db6017c0bd81331aba3e1c20a405f8c5a293c16b82df006218b4307864d05a61eb46478a0106a60b842cc805f05ee057c33c405f85ae08d4074862d0b3215ec17b82fb0ae2017c52242fb806212846568ae50a120b5c16f82d30c1e119c2a2807d008632f43bd42d3846a03bc076862d0c9a183c3018601055215142bf87a305820b4c6af879f101605a60b482ec853b164c1b189a319fe18b4397894d054a0d743768d5480630b5c11a859312ce18b4326860f053a0fbc018801f0ab60ea42a281f5000a256458e42ed901a003216fc2d702e10b7617485b713810b6653a827085af1e9442b82d70c5a068c02142d78b3221f2164c55305650ab613e88bf1d0607b412142ab987230ec331427982b60f520e7c1cf11f902a636980a882ab329c1cd815504f201d426141db88c628a205cc0b907dd01b609881db00da181214bc63312521dbc78d429589ea1a0a11ac9670db608d2149ce9d05c90986273850d1c7d097e2d98dee8487043c4bb423f876e176a07ac0f515b105460a887f2847306842ee40ff8be603fa0e1c4f9038508ae07782c8842f013c16e4213968e12c20e8c76f155d042620a8108806f13a401b40ff8bd603fa0e1c5bd083906ce242898c831700d4538413f8aea10bc48b4067805601a40c28aa900ce04e44bd8043146605b41798aa30b262a9410381c2808706145548069031606cc55181d100861d8400182e9027e2a620d9c18b154a01a40d987a5155608162df82e883670614554818b154a185c31b87b30f2a0814015864f001e06ca102c18500ce04e4554818b154a185c31b87b30f2a12c40c58aa5005601a419682b9098606ce54c8a7f05d2155c452418b8b2606145548067027201a43d28aab1f6a1ecc3c0861512f600ac1968aa303a20ba43638a6f03d6317448b81830eae406c690908f0315019e4858185155208140d9816d00cd06ce015806910d206cc17386af0426085a102c90b040a25ec552821700d200ac5198207038608bc03481851552085c070802b154a25ec1968dc5066228cc0c28aa900d208b4115834d1556356c174422b94921ddc56186f6842f0614554802b00d2074417380e10d962a8c35781f105850816015806912160814551860f030a2aa4552861712f621a410b8a33040e18dc0e187b10e0e08ac117c1651f5908ae19683310dee29241a58886842f00ac485806910d206cc17386af04270d3c5654205830a2aa40158069065a05b42398042840342143ab41c38d5e1e9c020413f94de2b9449a8a8c80d301a45528067040204fc55481c305d1080609f8aa905d200ac0348aa50402164c55185b30a0a184432388a910f2193c4a1420194de2b9454683c900cd04fe09f8069830a2aa400a8579030a01a455484d90f721ae45558a5d0056081417485bf0b0616d40398733040229fc5248331000618cc07e4205805615e40c28069155213643d987951556297417485570b7e16b40398733045a29240e3c331105906162cc8aa305d2127c5378ae507922a32034ca6f030a0c1c0c2864d040a00ac00281c700d221e454683b91532116c49082e8840b06142cc82e9030a2a8c1028a6f151a129c3a0800c840b2a8c0c2897b14fe15e42568a6f001a07041db8079059e0ba453f8a991b8e0fdc76981491afd061655486070c2e061457286370f66081453f82e90c8e16d434142098b6a3372102c869155205c400a41d585d2067e3238bdc830b2aa43038fa70f66061453f903105d10616015816f8c9a0752033c593154500ae0158aa900ce04fe2cb8aa480cf019c01585991551019e1748aa3203a019c44082091491019e4e4822f0aca00ac554897b203a1c5c3c488590efe29742df8707155606143d28a32805727240cf8aa500ce2a8c2dd82e9027e191c30b8e07109a07ac424802b10f1025e2de884c80cf019c0cf8aa50c2e272417486470b6e08140b7884d09ca21e404b8f6682df08141748067033e2a9430b89c9042605bc5ea421380ce18d43d2828282df1e5438885570b6e191c30b860714921e943bb822f06121eac2d7816b02de11641fa8ad1153108164e482e90b6e191c0cf8aa50c2e1302033caab0c8a272417480670b6e08246f7419f8b262a8c0b68593154627244bd901d033e1e944188a5d06ba0a54524826105d1067e2c9897b13922a8c555861511da0ba209fc0670c0e27241748a490b6e191c551816d0c5a04fc32b884d0dfa17640cf413f95ca21e40338aa305d215544e48a49045e16dc27e8d810f2e04fc2d7406793920ba4524822f1556081430a8ae510f2084c55180670c6e252472b87b2842727241028ae510f2212455582e90b6e2fdc4a483f51f6a1ecc3ca8b20841321240018878840b0ba42db8e4b1555010e3d28aa5155613643d987b11e4e169c3ca8a490c0e1ea46468a9915ca118402182e883a31e9453f82e90aaa16e45548aab107231da034c06912f616645518597154a000c524864f09fe34a43b78a5d000a0ba43c489c880d325ec2cb8aa5146601a410386410081070e53f8849131e122a0dcc32b10ed)) (q (ReplayFast.packedGroup 6 0x55e0ab887a82b7129c0064157830a16642798093012221d20aacb0f167a3a8c5d2412f8aca07da08bc5bb022e07b40f58109024622a4324864b12f2000c4b741178b76266c084c4f300cd04061a48039104503f61a7885281f7184425840d1869e0af2061c4ff1ee501461ab86a08097012c24e82248097001c1778c9b01a2012c00c8007000a117c24e84a103820bd464c8c951baa014476480fb018613f44fa8385106a2cd4778814906de203400a8b431d861f2c5cd82588187001c00c849d09420bd40e0804b1baa014476480fb1ca2030a07dc2f503823f2476284171ca23bc41b78ec30fa205b45434051800e357c1fa849d09420bd40e084fd13ea20d41c783b30eca27f454e8051024620344a58945127a16e411940c382fa277a025c285000e106424e80070942012c0e080c301f6094c53840fb933e03a43db40c38382012c7e48acd018604dc176407d894227d415f4019893e001c22f862b0c9a001400c80150986128430882f300f90066250800705e6006205ac40b0b4a0c8a00cc64d000a0064261862b08be184403ec44b03ca015e3968ca6803312743158007000a117c17a81c10032069405a816f00fa3fd407d871915b6015a05ac01b00fb00147fa8b2d0e39006624e81c1000e0bd43438e7b016a01f400c80e680fb001402c807c803302d400c849d0382001c17a862b15e6399c54980a313bd039e3708a50816b184422f8687093a001c3158005016a14145da40b583820bd438c80571d92281479f881b0e91029e8528274810f3a74567824c80af0bd40e08015035e3b22003c047000e039a027c64d0ca2085c03a40078942015c023849f016a18cc002845f0c22001c40481dd010e03f400d849d00ba0164213804f04aa01540ca84e5014e06740c081d9098e3eb401c8c1e814f18cc78d82f703820cc46cd8491091a224c3f8899f0dea18fc45480a681fb117c3088007008e18cc3e08056810f001c05a85871011001e2508057008e18cc22f85f90cb2001c07e8591010e3fec24040fd80ae128422f8659008e421403a80fd1ff60b1c3cc848081fb001c2fc86330b21021e32785f90c66031c63080750b220b1c166812e800f001c32c864f0c9a128402b82b108be0f6c1f583ed1efa1024043849d09022b7c40284910fc64214806825d097e01d41fc8221058e10dc07b820305d6099c0ab87ed06024174811408788be015c32c8255008e0f4c3278f7d09424214215820280af12840438047093e001422f80570cb2120413a82b101fa190c6e040fd849e0dcc1368275211e190c21282eb057601d41808011041609ec1bf907920ba0daa02bc00500ae09b2053c7850d0a2d4c5918b4080af00141398101016a20242c3845f0c22209c043810907be15440808005010e1274023849f0c6609d402b80a7106a048c5c98c35022e03f47788560822f2d0c31f833105861e1411b8b3302e5042631981330cf204ac1724101808e039e24f859a810f021c068c0050c220ada043c087000a1d5c23f849d05620aec1a1825d00920194068838d20161f8c110875901ee1af433d81cb039a0bac84782fc81a3193c32680d1100e00442228ade81a3097403a864f0c66117c24d83f91efa066400889b50601021e00286c100fb014c13a4047816a039c40484a100fa001413980470266156c270849d010e170c09a849f04ea028c0df829c808f0014073804708f631a2023c0b508be039c0238809094201f40688005010e157424f8633106a0bdc57e8183033a0a4a03ec0b501ce20242b980870ab6117c023849f05ee034441a8101101e01f2080c6330202042433c40d181ce001423e8c68810f02d407388090ab6157422f8047093e18cc002861109323a54099815b0a02141427e81e1017e021c08b807d15fa0804068805302aa0572068c005016a039c404855d08be011c74a849f0ab6184431984990266056c2808505017e021c100807d022e04d4005849101a2028c0df80cd933e29da05fc0bf019a115a0adc0e7000a31a2073c4a10bf2331424f815b1e7e039a0adc00f0c9e357a073c07500220bdc064c37f053102d624f81fb01ce180466284a11e7e056c24e80c905520a9c152800508be164c01880b5022a1b3c240823b03de329c1608fac83df00c417b82b514ee267c24884891de239440f782da856b2e4c372863d11521eec373806905d216d46018a7c83f707ec0adc0e70552056a14ecfad05ed07ee24e82a7054a17f4319800508be18442638ef10595056e0fd84a1022a14f2073c0e7054e0aa40ad8095183a17f408b85fb07820a9400282b5015508de5e18cdb1741056e00280e7054e30f413a40e7800a01740ad40c98192128424e8601198a039a0fdc00508be029c6918194819312741128005054e0a9406484a1007229d40fd826c81cf0a9c15285fd0c66001422f8611098e00e416540c9819217f400284c305520a9430081170a8a039c11b82e700720b6211bc60101920aa42fe81170a8a001426180e70735032606485fd046b001437f4225894207020aec12303820bdc0208ec51d4235dc7648dd5044a105c4d3412986d2382a02dc133055200b431981291b11009e2b38237055200b4013802f08d2006c02d815d0c1e01d40238086813314ac40f8f8680630b7c4b3862d0062017c5ed80990a563e1c6aa881e8133) (q (ReplayFast.packedGroup 6 0x141c59580a3036216c41b6801703de138a051c0050b2603e40038afd006a00cc0508599025204fc2a286011c66183c2fc86630a0e04c46cd815f015a17fc139810b148a028c1ad852900fe3a4209fc00512a209d207cc59900660bbc01a859308de03e4288866681f302842cc859301f208644c040f98b261cbc10e859900660bbc050804101972adc059c981040e28ea056c0350e5e09bc13a832b1de20932055c26900ce143452d8073148d021e31e87bd0e2a1eec37387b30ebe1d4c36a8ae5035a2a8454b806714ce294c43f81c905c5011600e80ab014d00ce01981bb065a00d4065872f010e3bc402280c7049a2bfa043c033065a183c00780871a420b9c1cd408781961cbc01981bb065a00d4307800f1a42021c138404580660cb401a877108ae3eb407481d880670114019800f015900ce2cc803300af02cc357403380ae0a3c019860f065a198c0228599006a203c7f9834b1596141c03680cd81de2c54653406d89420bcc39f404581961cbc03685990b26015c01a806700660cb430789170a8a03a42fc86010cc63484055850702463bc4728801b156e09340be823b008a0c8419887db15de26c45df81571721032e2ba8951122d030e2888916816708bc1794057806a00cc196860f0306166405980ad00ae198c10d82f281670cb4138860f001e3482019c60f065a193c3318f99019a183c196864f0cc602cc5958331006a0ae45728f9900da203c2cc80cb09aa04fc18d824100ce40d42848541122e07cc2b880330c2614e44f98abe816700d415c80a58d5e3d747d6406d814a2194052860f01860ae4407808d0c9a0cb41aa834d0c56032c2cc818300ae0bcc0f981f10ae201b401981d11f0e041c0d940a5901e125c00c80350c1e3dcc19685071866029405385990cee02ca066cb4d0305032e74e8ff307a102b63278d5f0022370c7fb402b85d227342db802b006a0ba4323884d1bde1d6c0188ab8805700d4279802a80fb1924412406180c200d401880150b3221f4315864d08be183c01a80310b2608c4056859900fa259c78a80610196166401a84a108fe3cf4800815c819700d4018806105de01f4315864d08be183c2c98231015a259c78a84a11e7a0334065801b0206054c058856f02b903360e28168819712340d58136815b164c03080350062005422f89670c56193430781dd15aa3f7c7df8a2107de128424f81c105ea033203ec593078e00d401889670a7a01f477a881908a63f0a030c593059e02b423d80ad078e01842cc856f0b2624cc07c83cd0162183c4508ae7012102b62c982cf123e33fc056834d063102b605687a50052166401a891f0b2605ec307862b092e117c22983a700ee032c10b85450142083a10bc64d1175083e2b884a105e629dc4d98b45092902b63d280290b32247c67f820f0be615ec056849708a601dc2b880a10121083e3d2801d00360abc0a941af800606ba0d6c63d0f66181c3418e4b0359013e2fe804f197502d621384e0811718ac1948e0112220d345af8e670a6605f443380b48003022c000420b811619ea100c08b07f507fe045871a83f7022c82241ef87b22fc2059c7a5016507b611f839682af16d40ab41e5841e224a0dfcacb0c9a1834364828f000a348413841b9893e128c5458a6d07722b940a541af83ee048a0d4c82f0732095c7734195814e163a0bcc445035105de01a8b42816b05fc0be801b016904a617b8119038204a20abc4d30f1a1ae43ca87d91771024e543809f13a102461748a87153e294458889d0811f16dc201408b8116055c1748b1b1b021e5a045c157011605dc4778fb50f661b54473803516122372045c17702ae022c3cb90731f6a18dc474861702f1022e0ab808b06e600540bb81af10e218c43238607011e024c04881950b2623a445e8fb50b6a1ecc2d787110ebe15442ef8bfb1e5e227c46982a50e7a0a54465419582ae022c1b9801502ee06bc43881950aa217542f086370f661c443af85930116023c049809111d23a3c44f800311a62bc41fe88ca832b055c0bb81af10e2024c04885af0b6e164c474883b18fe0654045808f01260244388875f17f6227c195800311a62bc43a688cb0dfe236a0d7c1570126024430b8d150c6e23a43d980350daa2c24471417790da055c0458373002a023601a8030811702340ab8177011621540ab8fb50f4a220a046c08b011a055a0bcc59310e105de0b6808b1122186431b8156811b164c7d388708117215404587b30f2a21b458d82e8811706fc3d981570c6a079404681af0506000c0ab80a11b86183c450813f0116173a09fc4cb007d022e19482710372055c00180a10c1e228431a808b15ba134418e817702f2112440e81ff01b604fc1f483b0835f1ecc3af860f1142139401a8067011e024c43184c50a1a14247008882811b055c30788a1006a07b404681af01423e0c592882301b21dc20d7c3290ca21d7c00184c3035d0236049808d012237a4216807683db0f7407a41e5868e285c46082a502ae00d40dd836703c20284001876a83c30d1c4608329164a0e0c17381008377183c50b8347065219447d681bb0a9906fe3d981bf006a1ecc02186d5161106be0478093035d06fe388808f0122212c44c884e835f217c5788862834b1fa42668d54833b182450c41958fea1f8a0abc157094621ea0b7c10f0019) (ReplayFast.packedGroup 6 0x1c202ac055027201c429b806301ba296c54f823d028e025c31b8aa10f661eec37887630daa1a540c3813d032203dc0de817480e3015454f881510f20ba469a863d0f661a0c03885b3002e2a6a031c2e900aa2a7c0128aa100f6271c03180670c2a00d454d88ed12f1020e00088fe80f701ec0198a9b08a2015454f8025023e29f42dc81ac80f7018c033407185d216dc4e340638a6e015454f802515421854322887905d2021412f85b7153600cc4e3405d8a2209144ef405583721d4201ec5bb1a8d005600a835d11e100ee15880148003000407680010112059c0008163192d000609480010912020400085090c1e1834308803b007a275c2a18ae5010e0e8201ec60f0c220f3c000822b194100ee040803d00760fc46878111194900ee308860f0cba1a24000860d19f2349c2a1845301c612c4696848d027209fc21e8c5919f631ec0bc803b0452089c65f8cd7051a017201dccf91a5a09fc09c800100aa00ec03d837307c6328202acc5919f234b413f813901c6114c00084450c22018c61080551136093c14d8c570e0630fc34f80c080c733e4696827f0826197430785ef0cbe0274082869d0862093c0cb812709ae07e468d835f0e3900f620980010c1e1834308806319fa150c21584b1184604e401e8105049e096c0fe8cc0807b33f4114803d1981018e228845300021834308860f0cba1a242f585e700c626b429882911c05018e00084450bde197c03180031e4214d2031c42b01be107c00084450c1a18442588139091a183c3ae850900c614d456f807101aa063c04180fb0c222b94307865f0c1a00f413a82491cea407c80e8b17086503ee1ca84350c1e183408982228107340469c8c5f190209fc21e8cfa80c7107c308860f0eba19742f683848003184430780fb000217b42f3860d079e114410981111a1a04a425881390922018c04140fb8002044409480fb027e11440408c9107e23294307860d0c22166c1a2858b191504fe0948001010604442f3860d0c2217b410984b1092204e40af806380c632446238c3101c606643fb8caf204e09fc21f81fa81f704446504083800204446554001992e00044e786970c1a020c2a780fa8107053434b407b81c601ea000c1291a2618343088c5319e6066468b827f087e000409c85c9192d00060318cf301c607fc34d82011ed2197432f8c710fee000465c82ab01060102094cbf302222f92089d04109560f9a02ec60f0cbe075c02e41118c1a18442a78f5a81bf038c06f8c18807700ec5fc804917d1017626381f6807b0174307865f0c2207dc2fd8a1d07ae10ac053403b807a00ec65f408380b2020a040c081022629ca057c3370a1a195c49189b904c21bf42ec80af06050206088893b0252053c12780810c3605141b9832d05d2155c2df81530e5629b409f8a71105216cc0da88c50f8627bc19984b912e617940cd852103a5054e088859905d2051453485b5010216fc0a7861b025229c441481b5066608b41988802828b0ba40a989730f1a051404084d31455054e088859914e2182409481d4828b020430d814f025204442cc8a711052154c0aa82e90b6605140a98333045a071a0aac2050101054e3348332829f04442cc8129127629c44b982c9138104fe2cc8110810304440408a788253044427b849f14d5044e2cb811194ee0444089893b05d2062c2b2825f1575044e53b81111276195431e87b3093a39fc53541118fde29dc0888607127618f43d982dd0d050446088801714e1044653b8607127618f483987ef0b4e19fa04bc097022618f408887b28227044c065c08d0195044e04b862b004a032c02181a314bd044657281e8812f114404b40f9847a174a04bc0f902b208f4088803502da28d454d89cb1502186432480968223056411e80f90c7a1ecc7388cbd0217181c2e940f98196009401a80f9102e40e417840f981960d8c31585250a4e115406d40cf824607ac31e87b30f02147422e40cb804a0052050c5530aae2f22014c82f035209446f54025805200cc0124029804a02345ad80a10c5600a403940ab97ee128438680aa80570ba401585a1137502b62db82e881571d3c088850500160f1c0ed40a38c920cfa050c025006a1e8c5ad8a01172632f445440879a3e14ea028cd8504f1009601287a5010e20c41a68121166e18a409184cf1fe60cb458e8050810f1e940128831069a0484314807392ce15fc22989fe80bf018400bc0ad001f166401980170b2602840438035006616640078593000e2b9465685890dca13643d987bd0d061c5403482e900be16d40aa8a8914ae16fc0394087802e15c40f881f30c1e19440678599002e00cc00a8593156e003c0f8832b0d9e0bbc059804080bf044c521400f8146005c2ba803500be032c01a8033002e028c07c800f0ae207c40f985930c1e00140038e9715ca053c0d6808701560a840a1846a815718f43d9871105d202ac58f85bf0b3e3a3c52640f98146003c00b857103e207cc30780ce8197028c00780170ae207c40f9860f0196033e19287228197164c2cc8ab70066299452880ad157e039406740ad802e00d4051857500bd028e2cc8033002e164c050c6ab00630bbc02080150195005e00b800f0c1e00146908666802f03e405085990b2600cc01a860f000a00c4003812902622bf409f85450bfe17e430086631c66)))) (q (q (ReplayFast.packedGroup 6 0x130c3fa8ff712b61444289409d81ca0502021c021002e010a010c01705d2002c2d9863f0c8e000c06f86570d021ad404e802104ee03d204ec6dd0006037c04e81630a7a04340c641638006037c10840218656008440c400b80162ac2071c00b01c5028600580a08167002c0594091801602420a1c00b02ed024e005809281cf002c07340e5801603920a0c00b156d04a6005901e824b002c3b44123801638aa08fc00b204104760058b42822f002c593410b801624fa084c00b13ad03e6005828081e3002c07840eb80160da2070c00b1605037e0058b9c81af002c5cd40d1801621f2067c00b11c1032e0058a86816b002c5a040ad80162992055c00b14a1028e0058a3a812f002c54a4085801620aa03ec00b142901c60058a2480df002c421406980162afa031c00b1329017e00589d08097002c4b4404780162602016c00b133100ae005898a802b002c046806e8023194415280ec801f14440ca400b8022164c01580150022011c00a800f0c7a1eec34a8011009600b400586f9010204340a0800c805b005466a864f0056004456a8fbf0169003e00780110066015431e87b30c0e028c00a8011015632f200ac01500550096016801b005e0e9200ac00f002200cc31e87b11e4e1ecc3af802515ca005431a860710ba0ba4031805f023a1a0c4e282f905d2019c65e81df00aa1e6c23288d50b2627341f78c010a123a42031c2e910ba34bc4e9405f85d2019c019863d0f66181c3ce89bd03c21a440c88122801f004400a863d0f7a1c5402f8063001e0ba42db81871379018e02f80250022005400b8cbd002e000c02a806905d21a44031405f804a06dc00a863d0f66181c02f81ad0d06000c372405f8212009601a801180e2017c0128015002101c602f80250df6392a02fc4f300be127403340118c7a41cc00882d50c0e214433f405f802a017c03e84f700e101f60088a8e80e3004406b405f804a004405689ca804b0054012801115650096002802502ea017c2288fb50f66004458580cf0215017e0128fb520e60044195808302ea01c402a402580ce29047da40158196025c326801508a2048c11a81f6802b019c04b80190c7a41cc04b860700be015403e8061012e00944fd85050029017e04b802509fa01840d7819a809702140658983010a005c322804b0c0e017c31e87b301d6255a02fc04b00be000c348805480bf021406f80d100be260a068c63d0f7a1c544b78ea312e218f43d980850096181c06840df92de00444be80971306012c3038fb50f661ef438a8ea312e2034601980df05d10216008897c8097019c008803512f9010e1b9804a8023010c0088122808707ac291863c802305b431e87b30f2a1e0402182e90a3a22240f583b301c203e40428183122e4054116826507ea10b422680f701a20042042c08500d20b14174408581f205b417485b30086140c0ba8157010903e6002804281c3010c0a186611e9d021631e87b30c0e001c07c404385d2010c31e87b30f0200942b286c708661854021863d0f661e0436381eb01c216cc323808508a2019a087c4db00a9010e31e87bd0e2a047c29b81170f66010c19781250252192c374810f0a0a058c0c3c9bf1d46274a094c11f0a6e045c02189bc824b047c29b8117008626f408f8537022e025c4e9811f0a6e045c31e87bd0e2a3a8c4df411f8aca019c37d811f00860cbc31e87b30252181c09241298c9e0532092c0a300a9047e31e87b30f02048c0f5810f0b7204bc2b6410f82da048c0f581930c7a1ecc3c0856507e6306c4e18a831c4618c408f839d1a61010e021863d0f761b9c3d981170c0e043c0cf853f1425043e0218117035617a2021c49d021e015427686490c7a1ecc0218e230c7a1ecc74189c50ea61ab2087c16d054a010c0948f2b0aa205ac24e80030c7a1ecc36a87810aca048c0f585690caa20dc092810f030d04be1db8080808712942508097025e048c0b6863d0f761b9c021800300aa06a40d141ab8aca06ba0d4c117008614344e941a395ca14ea00ac01503370cbc0b1419783c620d20c8c00300a9063e322877a8317090c4794001800217120bcc00104d5004e000801282eb00044db4167800225aa0b1c0011769057e0008e9882b300043c94157800222c20aac0011109054e0008f72829f000424c414d80023cc20a3c0010429051600082d0827f00041d1413d80023f0209cc0011d2d04a6000888c824f0004413411380022282088c001135104160008f7081f700040ee40f78002198a076c0010c09038e1748ab10ed238ac42040c1803a007c2b1403b89fe0152015c03b0b2600ec00b80c1012e00d43038af70c6e1ecc3dc86b900ce0ba406f879d1bba00aa06fc79d12ad030601d80c100c2164c57b80350c6e1eec37380dd816e019a060c0170075018e2db89d2807705b4031803b1469018e040800102da28d4031802515663ed43d987110182133c4e585031142292c011c02305d10306000802502da2acc7da9073065a26dc02a845100e3181c540845d0fad018e0008025156619140338063065a1a4402a864f0572198c54784ff15020ed422e877c80c7009455980670c8a186437d808480ab01c402a8063095e2a7a043c471010101ee1dc808080c701c403d8063047a025c03881ad0b72114453e405580aa003203dc0351535015602a8063893a) (ReplayFast.packedGroup 6 0x191400b863f0cfe1d5400587290546028c003809709de020201ec033015a01a419b8005005a005c00586450032175c2f18f9b060a3a3c284816b045a16a463a85c70196047c0368d4f083500c600c80690c8a00cc00b863f0d021ad405683370062019c44580ae8063005c005849d012e2044040402d806602b400b863f00d200b400180ab066e191400c80090f860ccc073828a805b0ba401980ad002e18fc00580690c8a006400180ab066e002434187c3118a0ccc3ea870f07ea19cc2ec8509016a0c12015c0b71f3a3eba010c7b5008d006617485b70b66029c02f400385d2191c19586510002005c034800b0c7e16cc2aa80090d061a043ba86bf003208b400180550412032c0a68c0300cd000e0198009002e002c174863f0b66191c34086b5015a0cac00181750196010c814809680330004019863f0c8e002c2d980090d0a1b3434187d50cfe1554056806900420cac191831f02d60a8415280a30c3a0ce43fe87290a12079c00c805512fe000c0ba806d00ce07ac641818880330004034832b0ca226e422d80670dfe025a004c009093a048a00ac00502e9002627b809680031e8c00480150b3226b419880550c92000400c80450f062ab43048185139a00f45304009802a18842bd85090b3226b4198801900021e0c004901d072613cc1bb87790e49002600a86210af6122400a80190b3207dc02280090e8e19043d74015935a011400080090f4e00b2000c0190012022c0004009803223c41ae80090f4a066a004c62d18aa00ac36d80810cc2023431680450c9a012c02a80310fd2259402e84c3091a00643168a3d011a1e0c3d28015094e19040fb8f3d05d20704004827d1cf9005647883310f4a006404680450f06005202ec02b00961e0c28380190cc2193402286db011a18b401887e900ee00643168a3d093e024200ac1410016028400a80a48097198431681a5013100ae3d1809b0c5a05c420640198c56012c000802b003215fc1b081bf00410066025800102ae1e0c00c850710ca012c00081570f06006428387f900560d8473380db02ae0cac00b80450c9a03a42bd88a704ea132418b85fb02cd012e00b804b008a166a025c0170f06193400380050db634a440b81bf0f46141a018c17d0a2e041c018402b802e0cac40b400180561884022864d12ce000402584830af5000600083ee809700ac310804b00c213ac24d805d010219043298f3d133d0176015805d0c421664022864d027e1d741ea801d055e03040884061894e00aa02ec49f0055012e015849f0056188409080730f4600ac31081a700961904253811900b9012e0158599079e01143a387a30f06141c0a981f70c8226cc1a284a70232062c71b40319f1e03b2015c04500561e9c4d6402b805601140a080d101660104177862b00e500ae065802b002e018404082e9012e21cc3d18054805b0114018402b808a0504005863f0b72012c0948033010a00ac05180ab015a192c384402b8066018c01585cd0059012e00585b9008a05042a9878300ce02ac27883e0808b20c40258593008a0d340358597001604a43d182e900aa1554363877f0d66032c092820880d701142cb8032808b012c2c9806b0b2e021444987831d3603a4022800a810b1e0c06b406b80d6165c068406b810a012c41888930f060254778806a812b165c0fb8831112618a432680471366161c2c58483028902162cb82f702ca07dc2cb812905ee165c02584a101020f3c0848ea480df164c00581290c71012e04a883103ca1e0c326844d08a6165c2c9892700160ba432385b30aaa012c261827115ca04a441f404b8b2e164c00581e505d2155432387830cc2012c56580cf0d121c4c0428cd50c5e015403784e70565012e2cb81e5089a20c42298927012a0d541b182ef009640ac014826f00bd012e2cb836310620d54177829103ca113422989270b26025400281f7005226cc02540959062079404a85970a2205c4565842306aa0a4414782ef05d2182c02340b582d640d2041c41307ea0fdc02a8949032d01b60058cad15ca01b41448082814f005c00540a58aca32b43248ae50cfe05cc3aa83b9014a2a32041c083151901460a080b300810086174864700a20cc401980810042005c005863f023a155406b806d076e05ca010c05101020cc4001805501be00cc1748647002e0084005863f0b6619fc3aa8067014b18fc00587870107351c52c406d8f0a02d202bc0e50e010146195817500aa19240418117006a002c32886ff05d2050c2aa811f02e5011633381eb0c7100ce028845100a2015c019810b079e01147d686af1006152c08280bd06850116028832d101e113c22a8aff008a2492028c05100ae0cb401983cf001e042c1a180f70a0e1e8c02b80a50066166c0288057065a0f3c007810b068603dc283806d15fe3a6c3db8421014e051c16140a795ba40d2036c0570066014408583cf065a03a40778271122e029c0958ac7147d01460368057065a00cc028801f12a20f92036c057001e0204019800b00da0ee404b400f865a00cc00780c280db0cb41a180f7085a245c01983e500b20cb4138834301ee13fc0368453089a03243578813194d03260b28387112a28fa036c4b100af001c19680570dfe19bc7fb8511019201d202bc0cd065a0ae402b801901ea01b408940f580aa1a343c78adf08ae)) (q (ReplayFast.packedGroup 6 0x260048030804700240d840038c4e000a010c00914b100762538002803700240e040178b32000a005cf3d001500562cb8002801f128c001400b80d6355a004c003001e00240018641002e01d2004c0030b3200040ad806b0012123424884870c82165c00a80171b3e002c5598aad1b4219ac05d802d1b2d005e00184a71e79002e0018009026a19042cc84a70946001c00b8d990236002c6ab8cdf01fa2b2a00bc003094e128c00381ed00f6114c226886101fa036a00ac0030b2e19042cc815b00d6002424884a70c4a001c0a8813d136602ec3e28aad152201ec6cc400f800e25dc251806702b6166400d40098006056c2518067001e190400184a7000e04640048f3d1019002600184a7000e046425180391ede20040778771000216640b08699001207dc3b98015002d003e00184a70032003a00dc97d00f600aa007c32d001e1abc65380750342056200cc6410005005628684328027365c77582291e15002e39b8003800e000a004c03b0095000e009803300122b940018cad0002006400580eb00be01a417386450146195c37e8023002a02aa005c00b002600cc0048ae5195a000400c8015003602ac04b80670d0a00dc36686e70076010c45980211f55002e009803300122b940018cad0002005400580eb00be01a417380ab01461c7c174400b8002004c019801b00122b9465680190d0a1b34049818c8013114401a8013006607dc094807902160f3c70d90010126378a001c009002600cc00a8003004e07ac00e85930015009e65680130066000400c814105d2049402b400380062b94013800b005e0072013c047005e32ec00080690c8a000c03380d1012e004c019805f15ca32b400c85930282009c342867f01561b7c371870b03be0cf405180430c6612c409880ff029e15141d984790386032a017c013006604a42c98141000201a4322800300be2b9465680190d021afc01382e9024a023a013c01300660052001c001006a000c03c8e19094a0462010c5090041007604b8019010d004e00980ac8037005407c40179b16398409d8e18802b00040348645000e025c00c8cad00121a0435a80150036164c0058129002d006e000809c802b00640048007195a000403486450f861acc3588f27002a0ca4174801b008e05045dc82a50b42028a00dc00900dd005e03d856c802b02b40038013995a0052003c49f003a005c009800b000e114425081c105ea326400c801a803b005c24e849f00260024005800100661d8402f80f91c461dd406e4017893e004c00580170012052c005401b8012182434286e70a7e019a00bc12f0195004e2508007093e004c24e8bf70b26005c2ba801b02920bcc03a856f02be040c72881368037052417981690072087c4d98046802f127c0098bf7093a001c22f84a109020bcc32c8661002e394479e815902d1005e009845f09021964250859317ee127424f8007092604f472886610cb20bcc00b8137003600bc0588f3f15aa0a7c0ac8c9f02b9004e250801300b2005c7ee4013894211fc24f800705e622e42c9821d00a1001e01f8599094200fc0038013078e0f140a4849d06e202fc00e803d00c6080a00ec03f0c660a1a009c45f000e18cc01f801d009a127401385450aba15640a0804f008a0154009404f807e117c0038633003a01342a28559028218041d782e9001a009c2408f3f022a00040898c69026600940aa804707020dec03582e502f6031405488c300e216fc6c1404d95aa07d408a80fb0cb2120200ec49d007e0f3400e8027000e117c2c980550282016c026805317ee12042bb804e80b700fc2c98141000e127400e802700aa117c12a80450027004c027c505008a0004070823b05d2032c03380831bed013600e800d04963cf4023806b1186017a013c03f004e1274250804f009a01640e083cd0b260bdc7628d7700fe01b4763404f807e009c1e6845f09020114250849d17ee001c0e0801b1ca201dc7ed8296804f00fc0138bf7093a12840038009038202c4000805f0196019c03485bd00e62be2013c03f000e22b4013804f0ab22b542a2404f915a128402d403f893e00fa009c6590c66013c02a891900ba26bc0308bf1020e04e417280d50b1a004a02ac0d311820404123404f868e0d44030403f807e141400380f10c7e002c00380450c92140427286850dce013c05b807c809f011427285050196192404f812f0fc100fe003845f093a127c005863f009e16ec02a80090002019c034818f0a12143401f810e80ab002400585bb000218fc07c806700d2388c0c787751806142408783f501c5013e24f800700bd012e02180550096013c5184079894a127425180ea8007000c09440738126303a008c633002100860b58054802b005403980cb0042017c0048001006a01a40058645033a1bcc131804680e71144010c0210c8a00040344021802a017c0338019205a1c84010406d87e20202035c0790101018e259840e80c312cc0bf405d8966060202ac4dd00a9013e2948054809714b402a404589fa0152021c46500a900f63278054806317c4027402d8f4e0a440bc40158002000e00180ab005a0ba40728141001200c402a80150062015432780170c7e01a4322803300321f0c38786810d6e1a0c3ea800b0aaa02b4033800508ca00f402185d90c3a3a3c051822d024e131a021c0690032) (q (ReplayFast.packedGroup 3 0xc04480748037002c15880b907de007c1c68f3f1b32358c6cf8d57009201940cc80f3025a1af410581cb039a01044d18d928013002c0048d8b00061fea009c00b03d617ec004800307dd001e006801d1e7a004c6bb40058016009400b800d003a001c0a486930f8a355c6c582ad003a0524003801700ea00143ef80f6801b006c035800c80370074003801a8027007400582390419000e00580d90046000a006c01d0019002e003801d002a003c00d800100160bfc0e78021040e010401387a70d56004a005c01b0232002c006401b8232006c0c58e0a804f190c20885d1005209bc74140218d1e073c19c816f0041) (ReplayFast.packedGroup 1 0xc8001001e0054006801d0016005c00280070922121424480ff0022004c004801b018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33492 : (runProg 6 (evenMask 217) (s33492,get4 s33492 0) p33492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33492 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4121 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5267,Z917,Z917⟩,⟨Z1895,Z6008,Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z7065,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4310 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5367 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z6270,Z2187,Z2187⟩,⟨Z3318,(R Z7300 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4786 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5515,Z1464,Z1464⟩,⟨(R u126 Z2386 126),(R Z6510 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1644,Z5712,Z1644,Z1644⟩,⟨Z2632,(R Z6790 u16 16),Z2632,Z2632⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4166 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5308 u117 117),Z969,Z969⟩,⟨(R u104 Z1952 104),Z6070,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z3045 121),(R Z7097 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z270,Z4400,Z270,Z270⟩,⟨Z1235,(R (R Z5396 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6318 u16 16),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3355,(R (R Z7401 u16 16) u28 28),Z3355,Z3355⟩⟩,⟨⟨Z493,Z4813,Z493,Z493⟩,⟨Z1496,Z5571,Z1496,Z1496⟩,⟨(R u107 Z2433 107),Z6580,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3615⟩,⟨⟨(R u71 Z739 71),(R (R Z5136 u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2726,(R (R Z6847 u28 28) u119 119),Z2726,Z2726⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R (R Z5328 u26 26) u90 90) u100 100),Z1054,Z1054⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6144,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7146,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4548,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1368,Z5418,Z1368,Z1368⟩,⟨Z2316,Z6374,Z2316,Z2316⟩,⟨Z3427,(R (R Z7438 u16 16) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4881,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1577,Z5606,Z1577,Z1577⟩,⟨(R u104 Z2482 104),Z6715,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3663⟩,⟨⟨(R Z807 u78 78),(R (R (R Z5196 u26 26) u90 90) u100 100),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1743,(R Z5834 u117 117),Z1743,Z1743⟩,⟨Z2838,(R Z6907 u28 28),Z2838,Z2838⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4276 u26 26) u90 90),Z88,Z88⟩,⟨(R Z1098 u30 30),(R (R Z5347 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),Z6212,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),(R Z7205 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4668,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R Z5447 u100 100),Z1391,Z1391⟩,⟨Z2346,(R Z6448 u119 119),Z2346,Z2346⟩,⟨Z3498,(R Z7501 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z589,(R Z5066 u84 84),Z589,Z589⟩,⟨Z1595,(R Z5661 u100 100),Z1595,Z1595⟩,⟨(R u121 Z2548 121),(R Z6749 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),Z5964,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2946 57),Z6950,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,Z5285,Z932,Z932⟩,⟨Z1919,Z6030,Z1919,Z1919⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7071 u16 16) u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4328,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5372 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6296 u16 16),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3322,(R Z7310 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4791 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5524 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R Z6533 u28 28),Z2401,Z2401⟩,⟨Z3574,(R Z7644 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5095 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5725,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u116 Z2647 116),(R Z6795 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R (R Z5314 u26 26) u90 90),Z982,Z982⟩,⟨(R u104 Z1961 104),Z6092,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3055 121),(R Z7106 u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4440,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5401 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2280 108),(R Z6328 u16 16),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,(R Z7405 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u43 43),Z4827,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1530 126),(R Z5583 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2438 107),Z6608,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3620⟩,⟨⟨(R u71 Z746 71),(R Z5151 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5749 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z6887,Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4254 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1073 u117 117),(R (R Z5333 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),(R Z6176 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7173 u16 16),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4566,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,Z5424,Z1373,Z1373⟩,⟨Z2322,Z6404,Z2322,Z2322⟩,⟨Z3437,(R (R Z7447 u16 16) u28 28),Z3437,Z3437⟩⟩,⟨⟨Z577,Z4889,Z577,Z577⟩,⟨Z1581,(R Z5613 u117 117),Z1581,Z1581⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6720 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3674⟩,⟨⟨Z811,(R (R Z5201 u26 26) u90 90),Z811,Z811⟩,⟨Z1756,(R Z5858 u117 117),Z1756,Z1756⟩,⟨(R Z2849 u56 56),(R Z6922 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4288 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R (R (R Z5352 u26 26) u90 90) u100 100),Z1110,Z1110⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6234 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3229,(R Z7248 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4691,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1427,Z5457,Z1427,Z1427⟩,⟨(R u62 Z2354 62),Z6464,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3506,(R Z7513 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z593,(R Z5071 u84 84),Z593,Z593⟩,⟨Z1601,(R Z5670 u100 100),Z1601,Z1601⟩,⟨(R Z2582 u52 52),Z6767,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3753⟩,⟨⟨Z859,Z5236,Z859,Z859⟩,⟨(R u107 Z1802 107),Z5974,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2950 121),Z6976,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z3986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4134 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5293,Z943,Z943⟩,⟨(R Z1923 u117 117),(R Z6044 u16 16),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7075 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4347,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5377 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z6306 u16 16) u88 88),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3333,(R Z7333 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z470,(R (R (R Z4795 u26 26) u90 90) u117 117),Z470,Z470⟩,⟨Z1478,(R Z5538 u117 117),Z1478,Z1478⟩,⟨Z2415,(R Z6548 u28 28),Z2415,Z2415⟩,⟨Z3591,(R (R Z7691 u28 28) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z5110 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2665 u119 119),(R Z6818 u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4196,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5319 u26 26) u90 90),Z1038,Z1038⟩,⟨(R Z1975 u118 118),(R Z6110 u16 16),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3059 121),(R Z7120 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4506 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1341,(R (R Z5406 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z6348 u16 16) u119 119),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3384,(R Z7416 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u107 Z529 107),(R Z4841 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1553,(R Z5593 u100 100),Z1553,Z1553⟩,⟨(R u107 Z2444 107),Z6632,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3644⟩,⟨⟨Z754,(R Z5170 u84 84),Z754,Z754⟩,⟨Z1706,Z5777,Z1706,Z1706⟩,⟨Z2745,(R Z6891 u28 28),Z2745,Z2745⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4260 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z5338 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6192 u88 88),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7189 u16 16),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4624,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z5430,Z1378,Z1378⟩,⟨Z2330,(R Z6411 u28 28),Z2330,Z2330⟩,⟨Z3446,(R Z7461 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R u108 Z581 108),Z4896,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1585,Z5631,Z1585,Z1585⟩,⟨Z2507,(R Z6733 u16 16),Z2507,Z2507⟩,Z3707⟩,⟨⟨(R u1 Z823 1),(R (R Z5206 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),(R Z5894 u16 16),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2937 57),(R Z6934 u16 16),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4295 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z5357 u26 26) u90 90) u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2145,Z6245,Z2145,Z2145⟩,⟨(R Z3234 u64 64),(R Z7254 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z387,(R Z4720 u117 117),Z387,Z387⟩,⟨(R Z1443 u90 90),Z5487,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2362 62),(R Z6492 u119 119),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3517,(R Z7525 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z615,(R (R (R Z5075 u26 26) u84 84) u90 90),Z615,Z615⟩,⟨Z1605,(R Z5686 u100 100),Z1605,Z1605⟩,⟨(R u116 Z2590 116),(R Z6780 u16 16),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3757⟩,⟨⟨Z897,(R (R Z5254 u100 100) u117 117),Z897,Z897⟩,⟨Z1822,(R Z5988 u88 88),Z1822,Z1822⟩,⟨(R u121 Z2954 121),(R Z6993 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z5301,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1945 u40 40),(R Z6058 u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z3022 57),(R Z7085 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4378,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1203,(R (R Z5390 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u107 Z2233 107),(R (R Z6311 u16 16) u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3341,(R Z7356 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4800,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1485,(R Z5562 u117 117),Z1485,Z1485⟩,⟨(R Z2426 u43 43),(R (R Z6568 u28 28) u119 119),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3610,(R (R Z7753 u28 28) u119 119),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),(R Z5125 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R Z5734 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4224,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z6130 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7130 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4528,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1359,(R (R Z5411 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2306,(R Z6362 u28 28),Z2306,Z2306⟩,⟨Z3390,(R Z7428 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z546,Z4854,Z546,Z546⟩,⟨Z1560,Z5601,Z1560,Z1560⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),(R Z6670 u119 119),(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,Z3651⟩,⟨⟨Z801,(R (R Z5189 u84 84) u117 117),Z801,Z801⟩,⟨Z1726,Z5822,Z1726,Z1726⟩,⟨(R u62 Z2789 62),Z6895,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,(R (R Z5342 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u126 Z3198 126),(R Z7194 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4648,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,(R Z5439 u117 117),Z1386,Z1386⟩,⟨Z2339,Z6420,Z2339,Z2339⟩,⟨Z3455,(R Z7468 u16 16),Z3455,Z3455⟩⟩,⟨⟨(R u108 Z585 108),(R Z5058 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1590,(R Z5653 u100 100),Z1590,Z1590⟩,⟨(R u121 Z2535 121),Z6741,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨(R u65 Z843 65),Z5215,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u100 100),Z5942,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2941 57),(R Z6938 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3884⟩⟩,⟨⟨⟨Z161,(R (R Z4306 u26 26) u90 90),Z161,Z161⟩,⟨(R u7 Z1132 7),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2164 108),Z6260,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7295 u16 16),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z5505 u117 117),Z1447,Z1447⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6502 u88 88),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3524,(R (R Z7578 u28 28) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z644,(R (R (R Z5080 u26 26) u84 84) u90 90),Z644,Z644⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5703 u100 100) u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6784 u16 16),Z2613,Z2613⟩,Z3762⟩,⟨⟨(R Z913 u84 84),Z5261,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,Z5998,Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z7045,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4122 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,Z5270,Z919,Z919⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z7068 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4311 u26 26) u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1143 7),(R (R Z5368 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6272,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3319,(R Z7301 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R Z5517 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2388 126),(R Z6512 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z651,(R (R (R Z5087 u26 26) u84 84) u90 90),Z651,Z651⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5713 u117 117),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2635 u52 52),(R (R Z6792 u16 16) u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4170 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z5309 u117 117),Z971,Z971⟩,⟨(R u104 Z1954 104),Z6074,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3046 121),Z7099,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z285,Z4404,Z285,Z285⟩,⟨(R u57 Z1248 57),(R (R Z5397 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6320 u16 16),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3357,(R Z7402 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z496,(R Z4822 u117 117),Z496,Z496⟩,⟨Z1497,Z5576,Z1497,Z1497⟩,⟨(R u107 Z2434 107),Z6592,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3616⟩,⟨⟨(R u71 Z740 71),(R Z5138 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5742,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2729,Z6884,Z2729,Z2729⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,(R (R Z5329 u26 26) u90 90),Z1060,Z1060⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6168 u119 119),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3124,(R Z7151 u119 119),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z320 71),Z4552,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R Z5419 u100 100),Z1369,Z1369⟩,⟨Z2318,Z6380,Z2318,Z2318⟩,⟨Z3428,(R (R Z7444 u16 16) u28 28),Z3428,Z3428⟩⟩,⟨⟨Z573,(R Z4885 u117 117),Z573,Z573⟩,⟨Z1578,Z5609,Z1578,Z1578⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6716 u16 16),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3665⟩,⟨⟨(R Z808 u78 78),(R (R Z5197 u26 26) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1744,Z5841,Z1744,Z1744⟩,⟨Z2839,Z6918,Z2839,Z2839⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z6224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7217 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4671,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5449 u100 100),Z1392,Z1392⟩,⟨Z2347,(R Z6452 u88 88),Z2347,Z2347⟩,⟨Z3501,(R Z7502 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u108 Z590 108),(R Z5067 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1597,(R Z5664 u100 100),Z1597,Z1597⟩,⟨(R Z2556 u117 117),(R Z6754 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3738⟩,⟨⟨(R u65 Z853 65),Z5228,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5968,Z1788,Z1788⟩,⟨(R u57 Z2947 57),Z6951,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,Z5287,Z938,Z938⟩,⟨(R Z1920 u117 117),Z6031,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7072 u16 16) u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z194,Z4332,Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R Z5374 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6298 u16 16),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3323,Z7320,Z3323,Z3323⟩⟩,⟨⟨Z436,(R (R Z4792 u26 26) u90 90),Z436,Z436⟩,⟨Z1474,(R Z5531 u100 100),Z1474,Z1474⟩,⟨Z2403,(R Z6535 u28 28),Z2403,Z2403⟩,⟨Z3575,(R (R Z7688 u28 28) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5100 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R Z1658 u88 88) u128 128),Z5726,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u116 Z2649 116),(R Z6796 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4184 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5315 u26 26) u90 90) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z1963 104),(R Z6100 u119 119),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7108 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4468,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5402 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2281 108),(R Z6338 u16 16),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3375,(R (R Z7412 u16 16) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z517 u43 43),Z4831,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1535 126),Z5586,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2439 107),Z6620,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3632⟩,⟨⟨(R u71 Z748 71),(R Z5156 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5761,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2740,Z6888,Z2740,Z2740⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4255 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),(R (R Z5334 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),Z6180,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7176,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4567,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1374,Z5425,Z1374,Z1374⟩,⟨Z2323,(R Z6408 u88 88),Z2323,Z2323⟩,⟨Z3439,(R (R Z7450 u16 16) u28 28),Z3439,Z3439⟩⟩,⟨⟨Z578,Z4892,Z578,Z578⟩,⟨Z1582,Z5616,Z1582,Z1582⟩,⟨(R u108 Z2493 108),(R Z6721 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R Z5202 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5859 u117 117),Z1757,Z1757⟩,⟨(R Z2850 u56 56),Z6926,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4290 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z6236 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R Z7249 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z365 71),(R Z4696 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1430,Z5458,Z1430,Z1430⟩,⟨(R u62 Z2356 62),Z6468,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3509,(R Z7522 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z599,(R Z5072 u84 84),Z599,Z599⟩,⟨Z1602,(R Z5680 u100 100),Z1602,Z1602⟩,⟨Z2585,(R Z6769 u28 28),Z2585,Z2585⟩,Z3754⟩,⟨⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨(R u107 Z1805 107),Z5976,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2951 121),(R (R Z6982 u28 28) u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4136 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R Z5294 u117 117),Z954,Z954⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨Z3018,(R Z7076 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z6308 u16 16) u88 88),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3335,Z7334,Z3335,Z3335⟩⟩,⟨⟨Z481,(R (R Z4797 u26 26) u90 90),Z481,Z481⟩,⟨Z1479,Z5544,Z1479,Z1479⟩,⟨Z2417,(R Z6558 u28 28),Z2417,Z2417⟩,⟨Z3593,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5111 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),Z5731,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6819 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4197,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R (R Z5320 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1977,(R Z6112 u16 16),Z1977,Z1977⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7121 u88 88),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4514,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1352,(R (R Z5407 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2295,Z6352,Z2295,Z2295⟩,⟨Z3385,(R (R Z7424 u16 16) u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u107 Z535 107),(R Z4842 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1554,(R Z5596 u100 100),Z1554,Z1554⟩,⟨(R u107 Z2446 107),Z6644,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3645⟩,⟨⟨Z790,(R Z5171 u84 84),Z790,Z790⟩,⟨Z1712,Z5818,Z1712,Z1712⟩,⟨(R u62 Z2777 62),Z6892,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4262 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5339 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6194 u28 28),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 Z3181 62),(R (R Z7191 u16 16) u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4627,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,(R Z5431 u100 100),Z1379,Z1379⟩,⟨Z2332,(R Z6412 u28 28),Z2332,Z2332⟩,⟨Z3451,(R Z7462 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u108 Z582 108),(R Z4899 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1586,Z5636,Z1586,Z1586⟩,⟨(R u57 Z2509 57),Z6735,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R u1 Z828 1),(R (R Z5207 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1761 u100 100),(R Z5910 u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2938 57),(R (R Z6935 u16 16) u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R (R (R Z4298 u26 26) u90 90) u117 117),Z141,Z141⟩,⟨(R Z1127 u118 118),(R (R (R Z5358 u26 26) u90 90) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2157 u44 44),Z6248,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3235 u64 64),(R (R Z7256 u28 28) u119 119),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5495 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6494 u28 28) u88 88),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3519,(R (R Z7530 u28 28) u119 119),Z3519,Z3519⟩⟩,⟨⟨Z618,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z618,Z618⟩,⟨Z1606,(R Z5688 u100 100),Z1606,Z1606⟩,⟨Z2596,(R Z6781 u16 16),Z2596,Z2596⟩,Z3758⟩,⟨⟨Z909,(R Z5257 u100 100),Z909,Z909⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z5990 u28 28),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2955 121),(R Z6994 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4158 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z5302,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,(R Z6060 u88 88),Z1949,Z1949⟩,⟨(R u57 Z3029 57),Z7087,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4390,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5391 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2241 107),(R (R Z6312 u16 16) u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3351,(R Z7398 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z490 u90 90),Z4802,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1487,Z5565,Z1487,Z1487⟩,⟨(R Z2427 u43 43),Z6570,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3611,(R Z7795 u119 119),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5127 u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1677 1),Z5736,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6841 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5325 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R Z6132 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7131 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4530,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1360,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1360,Z1360⟩,⟨Z2308,(R Z6364 u28 28),Z2308,Z2308⟩,⟨Z3422,(R (R (R Z7434 u16 16) u28 28) u88 88),Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4855 u117 117),Z548,Z548⟩,⟨Z1563,Z5602,Z1563,Z1563⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6672 u119 119),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3656⟩,⟨⟨Z803,(R (R Z5193 u26 26) u90 90),Z803,Z803⟩,⟨Z1729,(R Z5828 u117 117),Z1729,Z1729⟩,⟨(R u62 Z2790 62),Z6898,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4272 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5344 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6204,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),(R Z7195 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4651,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,Z5441,Z1388,Z1388⟩,⟨Z2342,Z6424,Z2342,Z2342⟩,⟨Z3456,(R (R Z7473 u16 16) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z586,(R Z5059 u84 84),Z586,Z586⟩,⟨Z1591,(R Z5656 u100 100),Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z6742,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩,⟨⟨(R u65 Z845 65),Z5216,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u57 Z2942 57),(R Z6939 u16 16),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3885⟩⟩,⟨⟨⟨Z162,(R (R Z4307 u26 26) u90 90),Z162,Z162⟩,⟨(R u7 Z1135 7),(R (R Z5363 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2173 108),Z6262,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3260 u128 128),(R (R Z7297 u16 16) u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4782,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,Z5508,Z1458,Z1458⟩,⟨(R u126 Z2377 126),(R Z6504 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3525,(R Z7588 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1633,Z5709,Z1633,Z1633⟩,⟨Z2626,(R Z6785 u16 16),Z2626,Z2626⟩,Z3763⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5262,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,Z6000,Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z7046,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4123 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,Z5271,Z922,Z922⟩,⟨Z1899,(R Z6028 u119 119),Z1899,Z1899⟩,⟨(R u121 Z2964 121),(R Z7069 u16 16),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4316,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6284,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3320,Z7308,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4788 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),Z5519,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2391 126),(R Z6524 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R (R Z7596 u28 28) u119 119),Z3550,Z3550⟩⟩,⟨⟨(R u14 Z657 14),(R Z5088 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1655 u128 128),Z5715,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2642 116),Z6793,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4171 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z5312,Z973,Z973⟩,⟨Z1957,Z6076,Z1957,Z1957⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7100,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z289,Z4418,Z289,Z289⟩,⟨(R u121 Z1274 121),(R (R Z5398 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6322 u16 16),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3359,(R Z7403 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z499,Z4825,Z499,Z499⟩,⟨Z1498,(R Z5577 u117 117),Z1498,Z1498⟩,⟨Z2435,(R Z6600 u119 119),Z2435,Z2435⟩,Z3618⟩,⟨⟨(R u71 Z742 71),(R Z5142 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5746,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,Z6885,Z2731,Z2731⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4250,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R (R Z5330 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6172,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7152,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4560,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1370,Z5420,Z1370,Z1370⟩,⟨Z2319,Z6392,Z2319,Z2319⟩,⟨Z3430,(R (R Z7445 u16 16) u28 28),Z3430,Z3430⟩⟩,⟨⟨Z575,Z4887,Z575,Z575⟩,⟨Z1579,Z5610,Z1579,Z1579⟩,⟨(R u108 Z2487 108),Z6717,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3668⟩,⟨⟨Z809,(R (R Z5198 u26 26) u90 90),Z809,Z809⟩,⟨Z1746,Z5846,Z1746,Z1746⟩,⟨Z2842,Z6920,Z2842,Z2842⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4284 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R (R Z5350 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6232 u119 119),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3211,(R Z7228 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z361 71),Z4672,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R Z5453 u100 100),Z1393,Z1393⟩,⟨Z2348,(R Z6456 u28 28),Z2348,Z2348⟩,⟨Z3503,Z7503,Z3503,Z3503⟩⟩,⟨⟨(R u108 Z591 108),(R Z5068 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1598,(R Z5665 u100 100),Z1598,Z1598⟩,⟨Z2560,Z6757,Z2560,Z2560⟩,Z3739⟩,⟨⟨(R u65 Z854 65),(R Z5231 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z5970 u16 16),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2948 57),(R Z6961 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4130 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R Z5288 u117 117),Z940,Z940⟩,⟨(R Z1921 u117 117),Z6032,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7073 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4340,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5375 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6300 u16 16),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z440,(R (R Z4793 u26 26) u90 90),Z440,Z440⟩,⟨Z1475,Z5535,Z1475,Z1475⟩,⟨Z2404,(R Z6536 u28 28),Z2404,Z2404⟩,⟨Z3579,(R (R Z7689 u28 28) u88 88),Z3579,Z3579⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5101 u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1659,Z5727,Z1659,Z1659⟩,⟨Z2655,Z6806,Z2655,Z2655⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4187 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5316 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u104 Z1965 104),Z6104,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3057 121),Z7110,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z296,(R Z4470 u100 100),Z296,Z296⟩,⟨(R u121 Z1280 121),(R (R Z5403 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2284 108),(R Z6340 u16 16),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3378,(R (R Z7413 u16 16) u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z519 u43 43),(R Z4834 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1541 126),(R Z5587 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),(R Z6626 u119 119),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3633⟩,⟨⟨(R u71 Z749 71),(R Z5167 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5768,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2741,Z6889,Z2741,Z2741⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4256 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u117 117),(R (R Z5335 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6184,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4576 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z5427 u117 117),Z1375,Z1375⟩,⟨Z2325,(R Z6409 u28 28),Z2325,Z2325⟩,⟨Z3443,(R (R (R Z7452 u16 16) u28 28) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u108 Z579 108),Z4893,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1583,Z5625,Z1583,Z1583⟩,⟨(R u104 Z2495 104),Z6725,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3677⟩,⟨⟨(R u1 Z817 1),(R (R Z5203 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5865 u117 117),Z1758,Z1758⟩,⟨(R u57 Z2933 57),(R Z6932 u16 16),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4291 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u121 Z2128 121),Z6240,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),(R Z7250 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4716 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5466,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6472,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3510,(R Z7523 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1603,(R (R Z5683 u100 100) u117 117),Z1603,Z1603⟩,⟨(R Z2586 u52 52),Z6773,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3755⟩,⟨⟨Z877,(R Z5247 u100 100),Z877,Z877⟩,⟨(R u107 Z1808 107),Z5980,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2952 121),(R Z6983 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4142 u84 84) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5296,Z958,Z958⟩,⟨Z1930,Z6052,Z1930,Z1930⟩,⟨(R u57 Z3019 57),(R Z7079 u16 16),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4367,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R (R Z5380 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u107 Z2226 107),(R (R Z6309 u16 16) u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,(R Z7353 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4798 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1481,Z5559,Z1481,Z1481⟩,⟨(R Z2423 u43 43),(R Z6560 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3596,(R Z7735 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R Z5113 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2694 116),(R (R Z6829 u28 28) u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3803⟩⟩,⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨Z1044,(R (R Z5321 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6120,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),Z4516,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1353,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1353,Z1353⟩,⟨Z2299,Z6356,Z2299,Z2299⟩,⟨Z3386,(R Z7426 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u107 Z538 107),(R Z4848 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1555,(R Z5597 u100 100),Z1555,Z1555⟩,⟨Z2451,(R Z6652 u119 119),Z2451,Z2451⟩,Z3647⟩,⟨⟨Z791,(R (R Z5183 u84 84) u117 117),Z791,Z791⟩,⟨Z1723,(R Z5819 u117 117),Z1723,Z1723⟩,⟨(R u62 Z2780 62),Z6893,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4263 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1080,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1080,Z1080⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6196 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 Z3191 62),(R (R Z7192 u16 16) u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4636 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,Z5435,Z1384,Z1384⟩,⟨Z2334,Z6416,Z2334,Z2334⟩,⟨Z3452,(R Z7465 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z583,(R Z4900 u117 117),Z583,Z583⟩,⟨Z1588,Z5642,Z1588,Z1588⟩,⟨(R u57 Z2512 57),(R Z6737 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R u1 Z830 1),Z5208,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1762 u100 100),Z5918,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2939 57),(R (R Z6936 u16 16) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3882⟩⟩,⟨⟨⟨Z159,(R (R (R Z4299 u26 26) u90 90) u117 117),Z159,Z159⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2159 u44 44),(R Z6252 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3256,(R Z7293 u16 16),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4768 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1445 u84 84),Z5498,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 Z2365 62),(R (R Z6496 u28 28) u88 88),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3521,(R Z7567 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z625,(R (R (R Z5077 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5694 u100 100) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R (R Z6782 u16 16) u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3759⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5258,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5992 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7040,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4160 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5305,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u40 40),(R Z6064 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z3031 57),Z7095,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,Z4392,Z247,Z247⟩,⟨(R Z1206 u56 56),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6313 u16 16),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3352,(R Z7399 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4806,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1490,Z5567,Z1490,Z1490⟩,⟨(R u107 Z2428 107),Z6572,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3613,(R Z7816 u119 119),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5128 u84 84) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),Z5737,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2722,(R Z6842 u28 28),Z2722,Z2722⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4238 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1050,(R (R Z5326 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u7 Z1996 7),Z6136,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7134 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4531,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5414 u26 26) u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6368,Z2310,Z2310⟩,⟨Z3424,(R (R Z7436 u16 16) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4857,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1566,Z5603,Z1566,Z1566⟩,⟨(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),(R Z6708 u119 119),(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64)⟩,Z3658⟩,⟨⟨(R Z805 u78 78),(R (R Z5194 u26 26) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1734,Z5831,Z1734,Z1734⟩,⟨(R u62 Z2792 62),(R Z6900 u119 119),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4274 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1089,(R (R Z5345 u26 26) u90 90),Z1089,Z1089⟩,⟨(R Z2105 u43 43),Z6208,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3205 126),(R Z7199 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z334,(R Z4659 u117 117),Z334,Z334⟩,⟨Z1389,Z5442,Z1389,Z1389⟩,⟨Z2344,Z6428,Z2344,Z2344⟩,⟨Z3458,Z7489,Z3458,Z3458⟩⟩,⟨⟨(R u108 Z587 108),(R Z5062 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1592,(R Z5657 u100 100),Z1592,Z1592⟩,⟨(R u121 Z2542 121),Z6745,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩,⟨⟨(R u65 Z847 65),(R Z5218 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z5956,Z1768,Z1768⟩,⟨(R u57 Z2943 57),(R Z6940 u16 16),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3886⟩⟩,⟨⟨⟨Z163,(R (R Z4308 u26 26) u90 90),Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R Z5365 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2175 108),Z6264,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z7298 u16 16),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4784 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1459,(R Z5509 u100 100),Z1459,Z1459⟩,⟨(R u126 Z2380 126),(R Z6506 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3534,(R Z7589 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1635,Z5710,Z1635,Z1635⟩,⟨Z2630,(R Z6786 u16 16),Z2630,Z2630⟩,Z3764⟩,⟨⟨(R Z915 u90 90),(R Z5264 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,Z6004,Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R Z7053 u16 16),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4124 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,(R Z5273 u117 117),Z926,Z926⟩,⟨Z1902,Z6029,Z1902,Z1902⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7070 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4320,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5371 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6292 u119 119),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3321,(R Z7309 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4789 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),Z5520,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2396 u78 78),(R (R Z6532 u88 88) u119 119),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3572,(R (R Z7633 u28 28) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5092 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5716,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u116 Z2643 116),Z6794,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4176 u84 84) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R (R Z5313 u26 26) u90 90),Z976,Z976⟩,⟨Z1959,Z6080,Z1959,Z1959⟩,⟨(R u121 Z3048 121),Z7101,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z292,Z4420,Z292,Z292⟩,⟨(R u121 Z1276 121),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6324 u16 16),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3372,(R Z7404 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z514,(R Z4826 u100 100),Z514,Z514⟩,⟨Z1499,Z5580,Z1499,Z1499⟩,⟨Z2437,Z6602,Z2437,Z2437⟩,Z3619⟩,⟨⟨(R u71 Z745 71),(R Z5146 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5748 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2732,(R Z6886 u16 16),Z2732,Z2732⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4252,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R Z5332 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z6174 u16 16),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7155,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4564,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,Z5423,Z1372,Z1372⟩,⟨Z2320,(R Z6400 u119 119),Z2320,Z2320⟩,⟨Z3434,(R (R Z7446 u16 16) u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u108 Z576 108),Z4888,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1580,Z5612,Z1580,Z1580⟩,⟨(R u104 Z2489 104),Z6719,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3672⟩,⟨⟨(R Z810 u78 78),(R (R Z5200 u26 26) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1755,(R Z5849 u117 117),Z1755,Z1755⟩,⟨(R Z2848 u56 56),(R Z6921 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4286 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5351 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6233 u16 16),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3228,(R (R Z7238 u28 28) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z362 71),(R Z4679 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1426,Z5454,Z1426,Z1426⟩,⟨(R u62 Z2351 62),Z6460,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3505,(R (R Z7512 u28 28) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z5069 u84 84) u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1600,(R Z5666 u100 100),Z1600,Z1600⟩,⟨(R Z2581 u52 52),(R Z6764 u16 16),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3741⟩,⟨⟨(R u65 Z856 65),Z5234,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z5972 u16 16),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2949 121),(R Z6972 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4132 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z5292,Z942,Z942⟩,⟨(R Z1922 u117 117),(R Z6041 u16 16),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7074 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4344,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5376 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6304 u16 16),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3328,(R Z7332 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4794 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1476,Z5537,Z1476,Z1476⟩,⟨Z2405,(R Z6542 u28 28),Z2405,Z2405⟩,⟨Z3589,(R (R Z7690 u28 28) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z705,(R Z5107 u84 84),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5728 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z6808 u28 28),Z2659,Z2659⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4192 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5317 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1968,Z6108,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7118 u28 28) u88 88),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4490 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1282 u90 90),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2287 108),(R (R Z6346 u16 16) u119 119),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3382,(R Z7415 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z523 107),Z4837,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5592 u100 100),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2441,(R Z6628 u119 119),Z2441,Z2441⟩,Z3642⟩,⟨⟨(R u71 Z751 71),(R (R Z5168 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2744,(R Z6890 u88 88),Z2744,Z2744⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4259 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6188,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7188 u16 16),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4588,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨Z2326,(R Z6410 u28 28),Z2326,Z2326⟩,⟨Z3445,(R Z7454 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z580,(R Z4894 u117 117),Z580,Z580⟩,⟨Z1584,Z5626,Z1584,Z1584⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6731,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3703⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1759 u100 100),Z5878,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2936 57),(R Z6933 u16 16),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4292 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z5356 u26 26) u90 90) u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨(R Z3233 u64 64),(R Z7251 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4719 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5486,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z6484,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3512,(R Z7524 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1604,(R Z5685 u100 100),Z1604,Z1604⟩,⟨(R u116 Z2589 116),(R Z6779 u16 16),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨(R Z885 u26 26),(R Z5251 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1814 u100 100),Z5984,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2953 121),(R Z6992 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4148 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z5299 u117 117),Z961,Z961⟩,⟨Z1931,Z6056,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R (R Z7081 u16 16) u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4368,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1194,(R (R Z5381 u26 26) u90 90),Z1194,Z1194⟩,⟨(R u107 Z2230 107),(R (R Z6310 u16 16) u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,(R Z7354 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z488 u78 78),Z4799,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1484,Z5561,Z1484,Z1484⟩,⟨Z2425,(R (R Z6566 u28 28) u119 119),Z2425,Z2425⟩,⟨Z3609,(R (R Z7747 u28 28) u119 119),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),(R Z5114 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z5733,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4212,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5322 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z6124,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7129 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4524,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1358,(R (R Z5410 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2304,(R Z6360 u88 88),Z2304,Z2304⟩,⟨Z3388,(R Z7427 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z540,Z4853,Z540,Z540⟩,⟨Z1557,Z5600,Z1557,Z1557⟩,⟨Z2454,Z6664,Z2454,Z2454⟩,Z3649⟩,⟨⟨Z794,(R (R Z5188 u84 84) u117 117),Z794,Z794⟩,⟨Z1724,Z5821,Z1724,Z1724⟩,⟨(R u62 Z2781 62),Z6894,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4264 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5341 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6200,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7193 u16 16),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4645,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,Z5437,Z1385,Z1385⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,⟨Z3454,(R (R Z7467 u16 16) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z584,(R (R (R Z5057 u26 26) u84 84) u90 90),Z584,Z584⟩,⟨Z1589,(R Z5649 u117 117),Z1589,Z1589⟩,⟨(R u57 Z2518 57),(R Z6738 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩,⟨⟨(R u65 Z840 65),Z5214,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5930,Z1763,Z1763⟩,⟨(R u57 Z2940 57),(R Z6937 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3883⟩⟩,⟨⟨⟨Z160,(R (R (R Z4300 u26 26) u90 90) u117 117),Z160,Z160⟩,⟨Z1129,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1129,Z1129⟩,⟨(R Z2162 u44 44),(R Z6256 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7294 u16 16),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4773,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5502,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6500 u88 88),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3522,(R Z7568 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z641,(R (R (R Z5078 u26 26) u84 84) u90 90),Z641,Z641⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5696 u100 100),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R (R Z6783 u16 16) u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3760⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5260,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,Z5996,Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4162 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z5306,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1951 104),Z6068,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3033 57),(R Z7096 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z267 14),Z4399,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1207 u56 56),(R (R Z5395 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6316 u16 16),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3353,(R (R Z7400 u16 16) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4812,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1495,(R Z5568 u117 117),Z1495,Z1495⟩,⟨Z2430,Z6576,Z2430,Z2430⟩,Z3614⟩,⟨⟨(R u71 Z736 71),(R (R Z5132 u84 84) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5739 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2723,(R Z6845 u28 28),Z2723,Z2723⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R (R Z5327 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z6138,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z7136 u28 28) u119 119),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R (R Z5417 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z6370,Z2313,Z2313⟩,⟨Z3425,(R (R Z7437 u16 16) u88 88),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4858,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1574,(R Z5604 u117 117),Z1574,Z1574⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u44 44) u64 64),Z6713,(R (R (R (R Z2480 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u44 44) u64 64)⟩,Z3661⟩,⟨⟨(R Z806 u78 78),(R (R Z5195 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1735,(R Z5833 u117 117),Z1735,Z1735⟩,⟨Z2836,(R Z6902 u16 16),Z2836,Z2836⟩,Z3866⟩⟩,⟨⟨⟨Z87,(R (R Z4275 u26 26) u90 90),Z87,Z87⟩,⟨Z1092,(R (R Z5346 u26 26) u90 90),Z1092,Z1092⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6210,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3206 126),Z7203,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,(R Z5446 u100 100),Z1390,Z1390⟩,⟨Z2345,Z6440,Z2345,Z2345⟩,⟨Z3489,(R Z7491 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u108 Z588 108),(R Z5065 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1594,(R (R Z5659 u100 100) u117 117),Z1594,Z1594⟩,⟨(R u121 Z2547 121),(R Z6747 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨(R u65 Z849 65),Z5221,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z5960,Z1771,Z1771⟩,⟨(R u57 Z2945 57),(R Z6949 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3895⟩⟩,⟨⟨⟨Z164,(R (R Z4309 u26 26) u90 90),Z164,Z164⟩,⟨(R u7 Z1139 7),(R (R Z5366 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2177 108),Z6268,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,(R Z7299 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4785 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z5513,Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z6508 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R Z7590 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1638,Z5711,Z1638,Z1638⟩,⟨Z2631,(R Z6787 u16 16),Z2631,Z2631⟩,Z3775⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5266,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,Z6006,Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z7060,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33492 ok33492)
