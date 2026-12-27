import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 972881979022901310) (lf 57349)) (node (lf 88859811120682653817520134) (lf 8486421093999130017820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 8265060189303468556360) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175128777) (lf 6272559594774731063308) (lf 16175128777) (lf 16175128777))) (node (node (lf 221195) (lf 10469212167) (lf 221195) (lf 221195)) (node (lf 26941055115281) (lf 1026932871938015272) (lf 26941055115281) (lf 26941055115281)) (node (lf 51133264076869) (lf 1117004865827848268) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 8191029990041315360788) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 1035937874518523976) (lf 14161191059) (lf 14161191059)) (node (lf 1432179319744348190) (lf 109962706092076) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332287332425) (lf 8486529217773582450784) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 972878684648833046) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537050976269) (lf 1106026) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377182341) (lf 963870381855916086) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269340830) (lf 6124994647185017716744) (lf 123160269340830) (lf 123160269340830)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3309935) (lf 8781650096957661364312) (lf 1204359)) (node (lf 10994736874783047434250) (lf 9150548916650155622428) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472097415308) (lf 1117002666804461640) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194667) (lf 7453160222693544607756) (lf 7584194667) (lf 7584194667))) (node (node (lf 112711552868493) (lf 327691) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 7114276904) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 14227816532) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 8191102047635353419796) (lf 958565) (lf 958565))) (node (node (lf 954848892909928580) (lf 13691314252) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 8855392013067104190508) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622493385) (lf 136354743648356) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326221) (lf 792718200034033690) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 1008892084880736284) (lf 4228128799) (lf 4228128799)) (node (lf 127007083520195) (lf 1116992771199942710) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709958095064) (lf 101164196823048) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408201) (lf 7969885243834116915238) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 15906218155) (lf 8855473069064303984668) (lf 15906218155) (lf 15906218155)) (node (lf 16040714439) (lf 136352864600136) (lf 16040714439) (lf 16040714439)) (node (lf 1080994217999302828) (lf 7453232280287582666764) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302667) (lf 954863185621057590) (lf 1302667) (lf 1302667)) (node (lf 135802505339063) (lf 868392) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511405016791359471638) (lf 1008923970718351446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 7453376399873705295892) (lf 2039929) (lf 2039929))) (node (node (lf 2214780949) (lf 1117010364392734806) (lf 2214780949) (lf 2214780949)) (node (lf 14161584323) (lf 8486529189186280128556) (lf 14161584323) (lf 14161584323)) (node (lf 6510321755) (lf 96765278027808) (lf 6510321755) (lf 6510321755)) (node (lf 3326235) (lf 891803990382395424) (lf 3326235) (lf 3326235))) (node (node (lf 6509830173) (lf 9150359765465805717532) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964745) (lf 7896161332227578953792) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 8191102041038283653128) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 7969885249331675054128) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 1105931) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 1080958476085461032) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 1026932871938129996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1080995317645164718) (lf 101164465651724) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 1035933476472012864) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 8265006130714777223212) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571270) (lf 131955757547606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007725) (lf 82468741054486) (lf 1007725) (lf 1007725))) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021381) (lf 8265006136212335362102) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008927826794610844) (lf 630578719991365640) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195179) (lf 12348686368) (lf 3195179) (lf 3195179))) (node (node (lf 15369347235) (lf 8486367050803601473564) (lf 15369347235) (lf 15369347235)) (node (lf 14564270217) (lf 8486511185782886891584) (lf 14564270217) (lf 14564270217)) (node (lf 13208400238163494748198) (lf 882780299124572168) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490139) (lf 1071964475802632260) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3359079) (lf 999906875724660804) (lf 155659)) (node (lf 819750800901554310) (lf 112160655638556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939107644646129676) (lf 9150503904843137646664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16711983305) (lf 7231790286609372577804) (lf 16711983305) (lf 16711983305))) (node (node (lf 1269899) (lf 94560953106443) (lf 1269899) (lf 1269899)) (node (lf 35737416572945) (lf 963886874261880872) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 136353133035596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974899) (lf 7969687075554907602964) (lf 974899) (lf 974899))) (node (node (lf 945840594210685075) (lf 13422362631) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106115691372719) (lf 8265060173910305767468) (lf 106115691372719) (lf 106115691372719)) (node (lf 5973385289) (lf 1080987063388291168) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 16107044875) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412670170696942895236) (lf 117659958689846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 7969786164642314584102) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 85769021243420) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 9150593976835685220424) (lf 6376005711) (lf 6376005711)) (node (lf 7584194661) (lf 828747003226963980) (lf 7584194661) (lf 7584194661))) (node (node (lf 6346382602072256233604) (lf 900814492534374444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 1026943867054456872) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 972894631594852500) (lf 1026937270387376212) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147479) (lf 7969786154746709934100) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691241495) (lf 1026937272333533268) (lf 3691241495) (lf 3691241495)) (node (lf 1153027620231119024) (lf 8265105209906579554348) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008925627905638600) (lf 1117024657037197418) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3260687) (lf 972862187813208090) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 6715389547731715719196) (lf 6375596059) (lf 6375596059)) (node (lf 127008023109831) (lf 136351656640566) (lf 127008023109831) (lf 127008023109831)) (node (lf 140752589652184) (lf 909801896485847048) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162443) (lf 891813892698193962) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 10469851164) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 8412670172889455689804) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929839) (lf 7305676342096147333132) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433735) (lf 1026920779659116598) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 7379517379178834346028) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 1117010363385856086) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307144792) (lf 909808493958610964) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5972959255) (lf 126452897726554) (lf 5972959255) (lf 5972959255)) (node (lf 15235342531) (lf 125355869110316) (lf 15235342531) (lf 15235342531)) (node (lf 6510321749) (lf 101166881873968) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 1071947978161569824) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 7527091322972686172188) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852041) (lf 9150539929242110165056) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603345246266892356) (lf 828759097586614280) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3391829) (lf 882809992917844030) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2751537157) (lf 900805696441352220) (lf 2751537157) (lf 2751537157)) (node (lf 12819243183) (lf 1008906378532012072) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 8412724216084984234060) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 7969903243938975268876) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 12886040640) (lf 5436219409) (lf 5436219409)) (node (lf 12752076954) (lf 8855301941074556616748) (lf 12752076954) (lf 12752076954)) (node (lf 9076798002144061472918) (lf 1080987063388209242) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 892989) (lf 747680006884605974) (lf 892989) (lf 892989))) (node (node (lf 711654513434574986) (lf 1035953267681312868) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 112713432342723) (lf 7896107283534492270646) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690034719) (lf 6124985639985762959368) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391789) (lf 891820483057057824) (lf 3391789) (lf 3391789))) (node (node (lf 1876101) (lf 105563585773596) (lf 1876101) (lf 1876101)) (node (lf 58829979639883) (lf 123158187999296) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577847527) (lf 891787498379329544) (lf 16577847527) (lf 16577847527)) (node (lf 3277151) (lf 1071965575314260038) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 8781560015069509140550) (lf 548883)) (node (lf 26940786663433) (lf 8412670146501176623132) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 8486457146985404858440) (lf 130305886871693) (lf 130305886871693)) (node (lf 136354878750920) (lf 7969660049559096819724) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 42334217805837) (lf 112159246352424) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 1080980466318344232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237843) (lf 963886875604074580) (lf 121510599237843) (lf 121510599237843)) (node (lf 811059) (lf 882786895388737556) (lf 811059) (lf 811059))) (node (node (lf 5704425477) (lf 954875280248963148) (lf 5704425477) (lf 5704425477)) (node (lf 864796144030826654) (lf 8855355984270085161004) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8120967257) (lf 136354475212896) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 891795194960723990) (lf 3482023) (lf 3482023))) (node (node (lf 86321998758028) (lf 16643981323) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 8191029983444245594120) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195205) (lf 891813892429758502) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 8412724189696705167388) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731147) (lf 9150611991234194735176) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 747674506507845644) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980775231620) (lf 94565113888779) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1507476) (lf 15033172008) (lf 1507476) (lf 1507476)) (node (lf 52232775721031) (lf 1035944469642133588) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 972878684514615316) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 1117009264881107028) (lf 118208171532435) (lf 118208171532435)) (node (lf 1597507) (lf 1008900880974168108) (lf 1597507) (lf 1597507)) (node (lf 1117015867454554312) (lf 666607519493423112) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277079) (lf 7969786158045244817434) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489772093574) (lf 8412616123096857378880) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6778806339) (lf 1071931485487104008) (lf 6778806339) (lf 6778806339)) (node (lf 3342667) (lf 882806693846089776) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 819749693805658152) (lf 3288719403) (lf 3288719403)) (node (lf 44535388905489) (lf 9150539935839179931724) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503521126143666995246) (lf 828759097855049740) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 1107989974287311014) (lf 8486322023603420708908) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 8781623037976501747732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972860937) (lf 737291) (lf 5972860937) (lf 5972860937)) (node (lf 1613893) (lf 1116987273641803820) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 891809487940616224) (lf 3227943) (lf 3227943))) (node (node (lf 6644097059) (lf 9150404801462079504412) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 8412679173491640680512) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 891813890416492552) (lf 15906676933) (lf 15906676933)) (node (lf 3539285) (lf 972881985465417790) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760605864921497911300) (lf 963856091493089308) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 105559156588584) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 8486529206778466173004) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792527724592) (lf 6124994653782087483412) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 96766755176584) (lf 963880277192015879) (lf 96766755176584) (lf 96766755176584)) (node (lf 4094009373) (lf 7822320301741961707564) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882133) (lf 1080989262411497562) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105565) (lf 7231916392896497319958) (lf 2105565) (lf 2105565))) (node (node (lf 33537319477275) (lf 1117018060974129252) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747322053) (lf 7822338321638029361206) (lf 117111747322053) (lf 117111747322053)) (node (lf 105784551419033653416149022) (lf 7231790284410349322248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 909835981346619424) (lf 3178801) (lf 3178801))) (node (node (lf 56627600613411) (lf 900805693421453340) (lf 56627600613411) (lf 56627600613411)) (node (lf 927853687049044106) (lf 126456722931776) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781927) (lf 8191264170624869285896) (lf 16577781927) (lf 16577781927)) (node (lf 3408225) (lf 118759604551760) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 8781623065464292442182) (lf 1138821)) (node (lf 162730942472200) (lf 9150539909450900865052) (lf 162730942472200) (lf 162730942472200)) (node (lf 990904631520952460) (lf 8855401035659521736776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 109412288176133265261609034) (lf 6272568601973985820684) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017453136398098442) (lf 125353386082344) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030849709) (lf 1080981565829988392) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330785941) (lf 1008922871206723668) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023635) (lf 999880487445200916) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 112157300195335) (lf 10537312389) (lf 10537312389)) (node (lf 1441187619047702576) (lf 954857685043019820) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136903762043093) (lf 1117018059967381604) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178765) (lf 972859988790345750) (lf 3178765) (lf 3178765))) (node (node (lf 120956816359564) (lf 864776894657396764) (lf 120956816359564) (lf 120956816359564)) (node (lf 98531217821735768226848774) (lf 1026920777712959542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944727638820388896) (lf 8191047997842755108872) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227975) (lf 999900283486847014) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 123155772080156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13893198023) (lf 1117002666804592712) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 882782497342226444) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 11543085067) (lf 1187975) (lf 1187975)) (node (lf 65424633159703) (lf 15301640232) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 14227947604) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 7969849205141493235732) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 117656804606038) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5570617411) (lf 1008900881645305900) (lf 5570617411) (lf 5570617411)) (node (lf 104576584825608357357895706) (lf 666609718919331852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 7969903251635556663322) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 8412490002516081475612) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 8265060184905422045248) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 999900284157935664) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 9060024331) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1008900880973791272) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 8412679180088710447180) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503516619794991923246) (lf 7969786150348663422988) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 900825483422728203) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 7379562415175108132908) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 125358687682646) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711884985) (lf 101165136347158) (lf 16711884985) (lf 16711884985))) (node (node (lf 1261056276323024904) (lf 123152416636935) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 55530505183301) (lf 136350985551916) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101304989) (lf 6493884492663606050824) (lf 15101304989) (lf 15101304989)) (node (lf 3408169) (lf 104465953177632) (lf 3408169) (lf 3408169))) (node (node (lf 11476983971) (lf 7896071240443822080028) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 1008911876090445888) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 1071957875511640072) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 909834889216999492) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960357789828) (lf 1035913685262712860) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 1116998268757737512) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 125358016593996) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 7231799298206673846292) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812127763) (lf 1008916276754251848) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211743) (lf 8486403088396713525292) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288983) (lf 136347495776346) (lf 6510288983) (lf 6510288983)) (node (lf 17249018081) (lf 855785094336987158) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537319477269) (lf 15301959780) (lf 33537319477269) (lf 33537319477269)) (node (lf 117111478853765) (lf 112162400469046) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025162959) (lf 7969660047360073564168) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195197) (lf 118753162035232) (lf 3195197) (lf 3195197))) (node (node (lf 56628540137507) (lf 9150485866255372320796) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263322349706) (lf 131954281152576) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175128805) (lf 5534689831825006821388) (lf 16175128805) (lf 16175128805)) (node (lf 3514795) (lf 1071975470918910040) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3457381) (lf 891820483728162884) (lf 90117)) (node (lf 88859811120685952419553286) (lf 918820093004709916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 8412634141893413404744) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711999689) (lf 6493920523659648335884) (lf 16711999689) (lf 16711999689))) (node (node (lf 352267) (lf 10470088732) (lf 352267) (lf 352267)) (node (lf 62125695672361) (lf 112157300195368) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 13691076684) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007735) (lf 6125012668180596998164) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 109960491778120) (lf 10403111059) (lf 10403111059)) (node (lf 12953575607) (lf 7822338316140471222316) (lf 12953575607) (lf 12953575607)) (node (lf 66526963769429) (lf 125359358771296) (lf 66526963769429) (lf 66526963769429)) (node (lf 1157561459784024256) (lf 999900282413105174) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85837127663781805736280084) (lf 868363) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172896167502018) (lf 8265105215404137693238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123160269275294) (lf 6493929528659879837704) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 7231889380094826070054) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 117658213859356) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 13422510152) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 675616915288408076) (lf 7315742821) (lf 7315742821))) (node (node (lf 112710479093893) (lf 1138728) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607889) (lf 131948912263208) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 8412724220483030745172) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 828759098391920660) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 13690830859) (lf 1237015) (lf 1237015)) (node (lf 141300197744825) (lf 9150539918246993887276) (lf 141300197744825) (lf 141300197744825)) (node (lf 136904298930389) (lf 15435907174) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 101165404782618) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 1026906483658653724) (lf 6375612447) (lf 6375612447)) (node (lf 118211393167559) (lf 12214681654) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564942040) (lf 855758700152094728) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424585) (lf 972868784883367974) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 126454307012636) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 7896161338824648720460) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 7969741114352389636108) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 963870384875814966) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 1117024657037197352) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110882003) (lf 1026938369496268886) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 891794095449096212) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675913) (lf 14362402902) (lf 1543675913) (lf 1543675913)) (node (lf 15235326147) (lf 1026915280154820652) (lf 15235326147) (lf 15235326147)) (node (lf 6241869909) (lf 12349038624) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 909818389160312864) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293661) (lf 94568469331996) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 8265096213702441074752) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382426180) (lf 6494019600652427411464) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293521) (lf 7969903263730184568880) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1368199) (lf 85770966990876) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 1116987273641295912) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298487312) (lf 112157300310092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131957436039342) (lf 972878683977744396) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5435957257) (lf 1035933476740448320) (lf 5435957257) (lf 5435957257)) (node (lf 12819194011) (lf 8412580083304722071596) (lf 12819194011) (lf 12819194011)) (node (lf 8191327264458147414166) (lf 136353804124246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007709) (lf 972859988789952534) (lf 1007709) (lf 1007709))) (node (node (lf 10404368998033136959498) (lf 15033171975) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926090784102505085681668) (lf 105565330604086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 118759604551712) (lf 3244331) (lf 3244331))) (node (node (lf 1876131) (lf 864776897476165660) (lf 1876131) (lf 1876131)) (node (lf 972888033719779464) (lf 1008911876761583680) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911075) (lf 7969876220142187741192) (lf 16040911075) (lf 16040911075)) (node (lf 3539291) (lf 108863999836230) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 8191327254005001420868) (lf 286731)) (node (lf 1035923583015338118) (lf 7896161312436369653788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 112163608428616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081609) (lf 7305577262904345001996) (lf 16712081609) (lf 16712081609))) (node (node (lf 1400971) (lf 100064618266664) (lf 1400971) (lf 1400971)) (node (lf 62126769446953) (lf 1008922871206674472) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974708232082422267924) (lf 963886874530332756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007715) (lf 747678904554356756) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 13422878792) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 8412634126500250615852) (lf 106115691372703) (lf 106115691372703)) (node (lf 8120901717) (lf 15033253984) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 16107266160) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 1026920777310224438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018385) (lf 7453160220494521352200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522881) (lf 8781442903887011250214) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 33538393350187) (lf 1080949679992815644) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 123158724870216) (lf 7449747535) (lf 7449747535)) (node (lf 7584194637) (lf 7231817308207136849932) (lf 7584194637) (lf 7584194637))) (node (node (lf 7526974222789667537028) (lf 900814488306286603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080969475564880016) (lf 123152416636968) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990909030104334484) (lf 8855464092651374805076) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147447) (lf 855785094202769428) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838725143) (lf 1035944471588290644) (lf 5838725143) (lf 5838725143)) (node (lf 140750441922744) (lf 8412679162496524402732) (lf 140750441922744) (lf 140750441922744)) (node (lf 1117015867454570708) (lf 16107044970) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293455) (lf 999883785980084250) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 7084324429206577840156) (lf 4228112407) (lf 4228112407)) (node (lf 7896134315035445444742) (lf 7822320312737077985344) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 74772159660040) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 999900283755282474) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 15906218125) (lf 9150666010240467468316) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192783) (lf 8486457149184428113996) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897071) (lf 7453250294686092181516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695879) (lf 1035927978913873974) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 7527091331768779194412) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653084887) (lf 14362034262) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249018103) (lf 972858889278717972) (lf 17249018103) (lf 17249018103))) (node (node (lf 5972877321) (lf 136348502523994) (lf 5972877321) (lf 5972877321)) (node (lf 14161633475) (lf 8855473077860397006892) (lf 14161633475) (lf 14161633475)) (node (lf 6510321741) (lf 101166881923120) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 93463857414176) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 7896026204447548293148) (lf 1335331) (lf 1335331)) (node (lf 12101460469257547055112) (lf 116561118134336) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369789637) (lf 7231916385199915925512) (lf 15369789637) (lf 15369789637)) (node (lf 3424597) (lf 891817192172601406) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899020805) (lf 918820094950866972) (lf 4899020805) (lf 4899020805)) (node (lf 16040468655) (lf 1026920777309929512) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1008918473831350348) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 8191264172823892541452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 918844280247222283) (lf 9731940489) (lf 9731940489)) (node (lf 1392794) (lf 9150449846254446313516) (lf 1392794) (lf 1392794)) (node (lf 9076798001593970114710) (lf 1117015860944044122) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 761917) (lf 7969741119849947774998) (lf 761917) (lf 761917))) (node (node (lf 1286173) (lf 125351439925255) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 8265042165009354391606) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690001951) (lf 6493920521460625080328) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440941) (lf 107757508788256) (lf 3440941) (lf 3440941))) (node (node (lf 125355869618308) (lf 7527172387765978988572) (lf 125355869618308) (lf 125355869618308)) (node (lf 58829979607107) (lf 8486529200181396406336) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911047) (lf 7969885227341442498568) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 111063023091786) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 972886377069412422) (lf 548899)) (node (lf 162730942472230) (lf 8486457122796149047324) (lf 162730942472230) (lf 162730942472230)) (node (lf 121509793800333) (lf 9150539933640156676168) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355549855944) (lf 8191020978444014092300) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 80999653353768227677749252) (lf 116557292929064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 1117009263874179112) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530437) (lf 8855401042256591503444) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 891794094777696276) (lf 679987) (lf 679987))) (node (node (lf 10537312403) (lf 963882479503720524) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 8120901705) (lf 8855473108646722584676) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 7969885235038023893014) (lf 3514795) (lf 3514795))) (node (node (lf 120956816408724) (lf 16644137080) (lf 120956816408724) (lf 120956816408724)) (node (lf 56630687948871) (lf 9150593966940080570422) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738600517712) (lf 8781325793804024987656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227973) (lf 909828290939273254) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865974057410602) (lf 1008892085552283676) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6375989319) (lf 125357748158536) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 765688905285763084) (lf 7315497005) (lf 7315497005))) (node (node (lf 647199) (lf 1080958477897957420) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 125351439925288) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 126458065109076) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 7231979442191768993812) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 14228185172) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 94565114265644) (lf 4765294659) (lf 4765294659)) (node (lf 52232909840411) (lf 666607519896076296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 855785094605422618) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 7895981168451274506268) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 8855337980866691924032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 891813893100847152) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1613957) (lf 3506557) (lf 1613957) (lf 1613957)) (node (lf 3288719399) (lf 864785690750451752) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 116561923440716) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 7231916387398939181068) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574581133446) (lf 12214255627) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974287310998) (lf 819749697295401004) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415255) (lf 9150593984532266614870) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249018073) (lf 693636808134836246) (lf 17249018073) (lf 17249018073))) (node (node (lf 5972959241) (lf 1138778) (lf 5972959241) (lf 5972959241)) (node (lf 42336097181763) (lf 11543593004) (lf 42336097181763) (lf 42336097181763)) (node (lf 6241755165) (lf 5682227753418909384712) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 96762392346656) (lf 3260711) (lf 3260711))) (node (node (lf 1368227) (lf 100066027552796) (lf 1368227) (lf 1368227)) (node (lf 13490512069) (lf 8486466149786613104704) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 101164197216264) (lf 1941733) (lf 1941733)) (node (lf 3359063) (lf 999903583229689918) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110510650499205) (lf 85770967400476) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226791) (lf 1008911876090232872) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 1026932872340865100) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 6493929535256949604372) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 963880280480464968) (lf 1204243) (lf 1204243)) (node (lf 1423172670715166748) (lf 7896107278036934131756) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 5973401685) (lf 15301640282) (lf 5973401685) (lf 5973401685)) (node (lf 1941725) (lf 7305703369191469744150) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 15301640199) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 8265060179407863906358) (lf 125907840344261) (lf 125907840344261)) (node (lf 12913153249393756454942) (lf 7305577260705321746440) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 108857020432416) (lf 3244337) (lf 3244337))) (node (node (lf 30239724216359) (lf 8265042150715703230492) (lf 30239724216359) (lf 30239724216359)) (node (lf 927853687049044106) (lf 1116998268758081600) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15503777959) (lf 972852292208951304) (lf 15503777959) (lf 15503777959)) (node (lf 3440993) (lf 122058139484240) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 8191327257303536304202) (lf 1204357)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 9150548940839411433544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 109412288176133265261609002) (lf 6493929530858903093260) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 86321394720901) (lf 126452897726504) (lf 86321394720901) (lf 86321394720901)) (node (lf 132504104607919) (lf 1117010363385823272) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 116555346821204) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 828753600833699860) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 112157300195339) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441187619047702560) (lf 8265096202707324796972) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123709622509769) (lf 15301689444) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 999881586957221910) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 900805692213231644) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 125356540198966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212121) (lf 747672307484590088) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260743) (lf 1071957877524906022) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865974057410572) (lf 8486529180390187106332) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14966972619) (lf 13422641224) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 891789696731185164) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 11543863340) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 15435874344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 9150666041026793046100) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 7305793440084505690132) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1008923973335646294) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6644359235) (lf 8855446056262632734764) (lf 6644359235) (lf 6644359235)) (node (lf 104576584816600607743361050) (lf 76974068596748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244315) (lf 8781623041275036631066) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 8486276978811053899804) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 8412634137495366893632) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 1071957878195994672) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 100064618266635) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 1026915279751708712) (lf 4228243499) (lf 4228243499)) (node (lf 62127843385361) (lf 9150548943038434689100) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058063) (lf 855785093665898508) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473613) (lf 900825487919087680) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 7527136367765052981292) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 126458199326806) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315055288) (lf 882787994900365334) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1261056276323008520) (lf 123152416636939) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 42336097181701) (lf 7379562420672666271798) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832804045) (lf 7231754255613330292744) (lf 14832804045) (lf 14832804045)) (node (lf 3424553) (lf 107764488110112) (lf 3424553) (lf 3424553))) (node (node (lf 15235080355) (lf 864776896402423836) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 1026926274868363328) (lf 13490512009) (lf 13490512009)) (node (lf 61029808136231) (lf 8191210127429340741640) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 107764488208452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576452) (lf 1080949681536499740) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416622121) (lf 12885426216) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 8855473095452583051340) (lf 14430134419) (lf 14430134419)) (node (lf 17248952497) (lf 7305586274501646270484) (lf 17248952497) (lf 17248952497))) (node (node (lf 5570224147) (lf 1008916277022687304) (lf 5570224147) (lf 5570224147)) (node (lf 11732417495893667069982) (lf 900814490588217388) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426882121) (lf 868442) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018049) (lf 882806692101259286) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521685) (lf 1080990363466727526) (lf 51129505521685) (lf 51129505521685)) (node (lf 125908377247941) (lf 8412670160794827784246) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025162911) (lf 8191020976244990836744) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309885) (lf 130849266335776) (lf 3309885) (lf 3309885))) (node (node (lf 56628540203047) (lf 109961632350236) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 136352327729216) (lf 1679437) (lf 1679437)) (node (lf 16711999717) (lf 5682263784414951669772) (lf 16711999717) (lf 16711999717)) (node (lf 3539297) (lf 1071978769453793374) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 7969885260326791331908) (lf 286725)) (node (lf 88859811120685952352403462) (lf 8855355975473992138780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 8486421118188385828936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712081637) (lf 828743704692031500) (lf 16712081637) (lf 16712081637))) (node (node (lf 614411) (lf 10469212171) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 1117004865827602472) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995510293) (lf 9150666036628746534988) (lf 51132995510293) (lf 51132995510293)) (node (lf 974947) (lf 828747003763834900) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 1080973870792310856) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 7896125292435443646508) (lf 12953575599) (lf 12953575599)) (node (lf 6510288981) (lf 1035951066711900256) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 1071957876451164182) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 1138794) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7822338331541218279556) (lf 8412679167994082541622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1008928926440472734) (lf 828744803935240200) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 7305676356389798494246) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 1008892084881145884) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 1008916274808094792) (lf 5436465227) (lf 5436465227)) (node (lf 7315742797) (lf 7969669056758351577100) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835717) (lf 819749699509993516) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 136347495645224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573217476) (lf 9150593983432754987092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023543) (lf 7305703368091958116372) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 963886877550231636) (lf 3691175955) (lf 3691175955)) (node (lf 141300197695665) (lf 116559775957036) (lf 141300197695665) (lf 141300197695665)) (node (lf 136903762026697) (lf 131956831289446) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 882790193923620890) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 85769020833820) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 9150666024534118629430) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589668572) (lf 882780298318970888) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457353) (lf 8191327237512327004198) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 11879686285) (lf 1080949679992946716) (lf 11879686285) (lf 11879686285)) (node (lf 1071978770998051014) (lf 954875277229064268) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856929895) (lf 828755799320117260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 100064618561590) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 16107044904) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 117654858448982) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161204) (lf 7969885233938512265236) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5972877333) (lf 14362001419) (lf 5972877333) (lf 5972877333)) (node (lf 13624729795) (lf 8855464070661142249516) (lf 13624729795) (lf 13624729795)) (node (lf 6241869901) (lf 7852392480) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 972868784883023904) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 7084369465202851627036) (lf 4362346513) (lf 4362346513)) (node (lf 44535120437257) (lf 8412670166292385923136) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603345246266892386) (lf 7231889363602151653384) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3342673) (lf 972874282441506864) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 85764591550475) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 11543085096) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 1117004865827717196) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1080995317645164718) (lf 999900281742016524) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288604689) (lf 12886007872) (lf 3288604689) (lf 3288604689)) (node (lf 1556650) (lf 8486367059599694495788) (lf 1556650) (lf 1556650)) (node (lf 9076798002144061571222) (lf 1026943867054456922) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007677) (lf 999881586956828694) (lf 1007677) (lf 1007677))) (node (node (lf 10671595675) (lf 15033491552) (lf 10671595675) (lf 10671595675)) (node (lf 97926681079912863791333380) (lf 7527172402059630149686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690034775) (lf 5682263782215928414216) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 122058139484192) (lf 3309867) (lf 3309867))) (node (node (lf 1417349) (lf 8855301932278463594524) (lf 1417349) (lf 1417349)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 15504007367) (lf 8191237149027105013768) (lf 15504007367) (lf 15504007367)) (node (lf 3162463) (lf 972886383511928902) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 8781623064364780814404) (lf 548875)) (node (lf 1035927981061849222) (lf 954848888949997596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 7896161336625625464904) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355549855972) (lf 7453151215494289850380) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1663115) (lf 105562176487464) (lf 1663115) (lf 1663115)) (node (lf 62125695639569) (lf 1026937269984591912) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974726246480931749908) (lf 8265105231896812109908) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007699) (lf 792714901499150356) (lf 1007699) (lf 1007699))) (node (node (lf 5704425491) (lf 13422362635) (lf 5704425491) (lf 5704425491)) (node (lf 12819292335) (lf 8486421102795223040044) (lf 12819292335) (lf 12819292335)) (node (lf 66526963769417) (lf 9150666047623862812768) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 882787995705966614) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 16643981319) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172896167501956) (lf 12214550582) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690018337) (lf 675614716265152520) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1116978477548650524) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8486529204579442917448) (lf 5302214727) (lf 5302214727)) (node (lf 7584194605) (lf 7305604284502109274124) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 900814492802809900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 1080987063388209192) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990910679573102740) (lf 9150611997831264501844) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798679) (lf 891813891221798932) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 116555346771979) (lf 5838921751) (lf 5838921751)) (node (lf 140750441922736) (lf 8855401020266358947884) (lf 140750441922736) (lf 140750441922736)) (node (lf 1117012018962530504) (lf 16643981418) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 7379472334386467536924) (lf 6375596055) (lf 6375596055)) (node (lf 8486430125394151096454) (lf 7896107289032050409536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040483) (lf 972852292208558088) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 1071957877793341482) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 131951865233436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 954875278302806092) (lf 53331750395977) (lf 53331750395977)) (node (lf 61030076833871) (lf 765688907835981836) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433759) (lf 1080963975187660854) (lf 1433759) (lf 1433759)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 8412724221582542372950) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130777) (lf 1071938082557263892) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214764553) (lf 737287) (lf 2214764553) (lf 2214764553)) (node (lf 15235375299) (lf 126455380754476) (lf 15235375299) (lf 15235375299)) (node (lf 6510321693) (lf 972874284790382640) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 101166881308704) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095304) (lf 963875879414054976) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876195) (lf 855785093397463048) (lf 1876195) (lf 1876195)) (node (lf 3473749) (lf 909831590682116158) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2751602697) (lf 954848891969896476) (lf 2751602697) (lf 2751602697)) (node (lf 11745452199) (lf 1116992771199516712) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 9150593979034708475980) (lf 5704933443) (lf 5704933443)) (node (lf 1657386792662171728) (lf 5682272796012252938260) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11879456909) (lf 954873081225707592) (lf 11879456909) (lf 11879456909)) (node (lf 4362575917) (lf 105564659515436) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 15033172058) (lf 1777753) (lf 1777753)) (node (lf 14020074998952721350716) (lf 8191102048734865047574) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 18143888236565) (lf 125351439925259) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 9150485880549023481910) (lf 117111747289283) (lf 117111747289283)) (node (lf 52232909938767) (lf 828743704423596040) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 972885277557686304) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 7822320292945868685340) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8855464081656258527296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 8191246156226359771144) (lf 16040911015) (lf 16040911015)) (node (lf 3342687) (lf 972888582535184458) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 999907975236288582) (lf 77978150488493595035746308)) (node (lf 162730472685576) (lf 954848890023739420) (lf 162730472685576) (lf 162730472685576)) (node (lf 130305886822541) (lf 116561655005256) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355549839560) (lf 8781316788803793485836) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 81000833945388945089052676) (lf 117656804573224) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 14227767336) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307530389) (lf 9150548947436481200212) (lf 119311307530389) (lf 119311307530389)) (node (lf 111830139851395718072385586) (lf 81369229426708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670547) (lf 112159246467148) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356162593) (lf 112161729380396) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622509781) (lf 126459138850916) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178761) (lf 909809593470238742) (lf 3178761) (lf 3178761))) (node (node (lf 120956816408716) (lf 774704900767809564) (lf 120956816408716) (lf 120956816408716)) (node (lf 98530627489893313900199942) (lf 123157516910646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517664) (lf 693629111553441800) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162439) (lf 101166210482214) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292748) (lf 8855446047466539712540) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 126457259802696) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 792710503452639244) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 11543085063) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 1080989262411497512) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1080980466318524500) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 7305766418486741418004) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782210711) (lf 14227767307) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033730115) (lf 1080958476085837868) (lf 5033730115) (lf 5033730115)) (node (lf 104576584825608357357961290) (lf 74774642688008) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522841) (lf 909828290133966874) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 774704903854850076) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 6494001586253917896712) (lf 15504023779) (lf 15504023779)) (node (lf 3391821) (lf 101166881570864) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 954857684640038952) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418129) (lf 963882476483821644) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503521126143666798638) (lf 7305703363693911605260) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187857) (lf 12214951990) (lf 1187857) (lf 1187857)) (node (lf 1107986675685179542) (lf 8855256905078282829868) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122609976631495) (lf 123159664394326) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018041) (lf 747680004065984534) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261056276323024916) (lf 1026943869403299936) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 55531042021443) (lf 9150666019036560490540) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305045) (lf 630578716770140168) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 972874282441244704) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 7379562406379015110684) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 8855401031261475225664) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876165) (lf 972878683709308936) (lf 1876165) (lf 1876165)) (node (lf 3408215) (lf 1071961177267748926) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79174032212100) (lf 1008892087498440732) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 1026926274868150312) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 8855464088253328293964) (lf 14295916739) (lf 14295916739)) (node (lf 17248952559) (lf 828744804740546580) (lf 17248952559) (lf 17248952559))) (node (node (lf 1543675923) (lf 963880280748900424) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 8265042159511796252716) (lf 1564735) (lf 1564735)) (node (lf 53332287348809) (lf 15435874394) (lf 53332287348809) (lf 53332287348809)) (node (lf 17181802716) (lf 792716003158392854) (lf 17181802716) (lf 17181802716))) (node (node (lf 33537051025421) (lf 15301927012) (lf 33537051025421) (lf 33537051025421)) (node (lf 112713432342661) (lf 8412634131997808754742) (lf 112713432342661) (lf 112713432342661)) (node (lf 12913153249393488019486) (lf 7453151213295266594824) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309873) (lf 972886377069330464) (lf 3309873) (lf 3309873))) (node (node (lf 56628003282983) (lf 8486403079600620503068) (lf 56628003282983) (lf 56628003282983)) (node (lf 113263389532298) (lf 12885770304) (lf 113263389532298) (lf 113263389532298)) (node (lf 127008828350631) (lf 8191327221019652587528) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473761) (lf 130854232637520) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 999917870841004112) (lf 1335429)) (node (lf 10994466657705893576714) (lf 8265105201110486532124) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062970472097464460) (lf 117661166649416) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 109412288167125515646877738) (lf 828744804203675660) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293082253) (lf 131950455947304) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 14362001448) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 1080980466318393428) (lf 121510599237829) (lf 121510599237829)) (node (lf 16510632146) (lf 7305658332095684329492) (lf 16510632146) (lf 16510632146))) (node (node (lf 14295474325) (lf 1117004866834595916) (lf 14295474325) (lf 14295474325)) (node (lf 1441187619047604256) (lf 8412670155297269645356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136904298930391) (lf 9150666049822886068324) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244301) (lf 8191327228716233981974) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 918820090991149084) (lf 2214846491) (lf 2214846491)) (node (lf 113812943986883) (lf 8855473083357955145782) (lf 113812943986883) (lf 113812943986883)) (node (lf 141302345490649) (lf 765686706262507528) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293511) (lf 7969876236634862157862) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 11879686315) (lf 8855464061865049227292) (lf 11879686315) (lf 11879686315)) (node (lf 16040714443) (lf 9150666034429723279432) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 972854491231813644) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 864791193073483830) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 131948912394280) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 131955623329876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 7453367392674450538516) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851398) (lf 1035945571099918422) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13356277955) (lf 9150593961442522431532) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825607806998102042) (lf 792714906532446228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277083) (lf 765703198936973344) (lf 3277083) (lf 3277083))) (node (node (lf 4362346527) (lf 774704904928591900) (lf 4362346527) (lf 4362346527)) (node (lf 48933703852103) (lf 8855355995265201438784) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007331) (lf 747672310303211528) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 7969876242132420296752) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 109960223064075) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 1035922479140667432) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192721) (lf 117661435084876) (lf 62128917192721) (lf 62128917192721)) (node (lf 131957436235982) (lf 882806691430170636) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957261) (lf 963875882433953856) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 7822284272944942678060) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 14362165334) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007723) (lf 891795194289324054) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 1080987063388209163) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 7527136373262611120182) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832803997) (lf 7305541231908302716936) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 108863999754272) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 8265006121918684200988) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 12885639232) (lf 14564270277) (lf 14564270277)) (node (lf 13208400242012121219142) (lf 7305793433487435923464) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440987) (lf 972885284000301124) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 1080949679992307723) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 13422362664) (lf 62125695688745) (lf 62125695688745)) (node (lf 963886882651390098) (lf 126457528238156) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1153054011731837104) (lf 675621313334919188) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 1026930675263766600) (lf 10134659219) (lf 10134659219)) (node (lf 1432179870104141854) (lf 8855337969871575646252) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 5973401673) (lf 16107044954) (lf 5973401673) (lf 5973401673)) (node (lf 17248952545) (lf 891813891356016662) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537319477261) (lf 15436144742) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747289221) (lf 9150539923744552026166) (lf 117111747289221) (lf 117111747289221)) (node (lf 123160269340878) (lf 8781316786604770230280) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 999917870841004064) (lf 3277119) (lf 3277119))) (node (node (lf 88858040197222780681601030) (lf 7822338307344378200092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 7896125307828606435400) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504023753) (lf 666609712812425228) (lf 15504023753) (lf 15504023753)) (node (lf 3375461) (lf 7969876249829001691198) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 972885277557784644) (lf 548869)) (node (lf 127005875298467) (lf 9150503880653881835548) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 918844282260521032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175112393) (lf 7010429357724455305228) (lf 16175112393) (lf 16175112393))) (node (node (lf 1155211) (lf 94560953106439) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 13690830888) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 131955086458956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 7305604288900155785236) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 918828888023990316) (lf 12953575583) (lf 12953575583)) (node (lf 66526426865737) (lf 126458870415456) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 7969849206241004863510) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 16107233392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412634141899923931268) (lf 8855401025763917086774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122609909481630) (lf 7231799291609604079624) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473729) (lf 828759099599880230) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 1026906483659063324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 8855446071655795523656) (lf 5436465223) (lf 5436465223)) (node (lf 7315742765) (lf 6125012663782550487052) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552966797) (lf 864785695783780396) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 737320) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990910679573217428) (lf 123159530176596) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147495) (lf 792714903646765076) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659603) (lf 1008922873824018516) (lf 5838659603) (lf 5838659603)) (node (lf 106115624272048) (lf 963864884297777196) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904298930377) (lf 136354877866086) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 891797393312579610) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 10469310492) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 131953610063926) (lf 127008023044291) (lf 127008023044291)) (node (lf 140752589668568) (lf 891787497707929608) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490121) (lf 828759099868315690) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 15906250925) (lf 1116978477548781596) (lf 15906250925) (lf 15906250925)) (node (lf 62127843434573) (lf 8265096220299510841420) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 7231889365801174908940) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 1008906381149601846) (lf 1302663) (lf 1302663)) (node (lf 135802102669463) (lf 16643981352) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 1080981565830021206) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264583256) (lf 8781541973183208931348) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214780937) (lf 14362435670) (lf 2214780937) (lf 2214780937)) (node (lf 14161600707) (lf 9150611975841031946284) (lf 14161600707) (lf 14161600707)) (node (lf 6241869853) (lf 118755510911008) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 999890383049900064) (lf 3440925) (lf 3440925))) (node (node (lf 6509830161) (lf 7379517370382741323804) (lf 6509830161) (lf 6509830161)) (node (lf 48933166948361) (lf 8855392024062220468288) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603345245797105732) (lf 8191120055436793167880) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3375445) (lf 8191327243009885143088) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 819740903148535836) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 954863182198259752) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 13690945612) (lf 1728595) (lf 1728595)) (node (lf 131407076245678) (lf 7969849200743446724620) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436088337) (lf 12885426187) (lf 5436088337) (lf 5436088337)) (node (lf 1556634) (lf 864785693569187884) (lf 1556634) (lf 1556634)) (node (lf 9076770979996205891734) (lf 123152416637018) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 893021) (lf 828753600967917590) (lf 893021) (lf 893021))) (node (node (lf 10537361555) (lf 15033171979) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115941660810297348) (lf 7822320307239519846454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690034767) (lf 666607513789169672) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 130854232637472) (lf 3326251) (lf 3326251))) (node (node (lf 1876141) (lf 9150449837458353291292) (lf 1876141) (lf 1876141)) (node (lf 58829979623499) (lf 9150593972437638709312) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504007335) (lf 8781532959386884407304) (lf 15504007335) (lf 15504007335)) (node (lf 3244383) (lf 999907981276201030) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 7969903275824812474438) (lf 286739)) (node (lf 1035927981531652230) (lf 8265096193911231774748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 8265096218100487585864) (lf 112713566560397) (lf 112713566560397)) (node (lf 131956832239816) (lf 666609716033650700) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1155085) (lf 109960223064104) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 116555346772008) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400518164) (lf 8412679184486756958292) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 101165002129428) (lf 811091) (lf 811091))) (node (node (lf 5704491029) (lf 13422911560) (lf 5704491029) (lf 5704491029)) (node (lf 12819292319) (lf 918828889097732140) (lf 12819292319) (lf 12819292319)) (node (lf 6510288969) (lf 131956428636256) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 7969876227838769135638) (lf 3449251) (lf 3449251))) (node (node (lf 121506572230797) (lf 16644104312) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 8412724203990356328502) (lf 1630279) (lf 1630279)) (node (lf 53332689952801) (lf 7969669054559328321544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178821) (lf 882806693175001126) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 10469720092) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989323) (lf 1026930673317609544) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 7969687071156861091852) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980976582794) (lf 954857688062918700) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515669) (lf 1117015860944044072) (lf 1515669) (lf 1515669)) (node (lf 1761367) (lf 125358553464916) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 101165002522644) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 116557561544788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140750441873584) (lf 117659287601196) (lf 140750441873584) (lf 140750441873584)) (node (lf 1117015867454570696) (lf 136355548954736) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227927) (lf 828755800259641370) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 7527046286976412385308) (lf 6375858207) (lf 6375858207)) (node (lf 8486466154191170060422) (lf 8265042170506912530496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181475939) (lf 999873890375434248) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 855785096081817648) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 8855392030659290234956) (lf 62127843418185) (lf 62127843418185)) (node (lf 61030076833839) (lf 7969759128750899150860) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695903) (lf 1116992772206690358) (lf 1695903) (lf 1695903)) (node (lf 855785096552431766) (lf 8412535047308448284716) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415303) (lf 1008923971389489238) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130745) (lf 8191327227616722354196) (lf 16712130745) (lf 16712130745))) (node (node (lf 5972959253) (lf 1106010) (lf 5972959253) (lf 5972959253)) (node (lf 8338874188302428700867) (lf 1080958476085968940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241820749) (lf 1071953476190060592) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 882802288551657504) (lf 3211559) (lf 3211559))) (node (node (lf 3422871587) (lf 8412535038512355262492) (lf 3422871587) (lf 3422871587)) (node (lf 12101460473106039078920) (lf 8265105220901695832128) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15369789637) (lf 882806691161735176) (lf 15369789637) (lf 15369789637)) (node (lf 3490133) (lf 104465953325118) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4899282953) (lf 963856091224653852) (lf 4899282953) (lf 4899282953)) (node (lf 12819226795) (lf 12214255656) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 123158993305676) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792662171696) (lf 675621310113693716) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11879456905) (lf 954873077803057163) (lf 11879456905) (lf 11879456905)) (node (lf 4362575901) (lf 7527172396562072010796) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348821) (lf 125351439925338) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105581) (lf 828759098526138390) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 125353654567012) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 109963377180726) (lf 125908377182403) (lf 125908377182403)) (node (lf 52232909938719) (lf 7010429355525432049672) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522861) (lf 999906875724562464) (lf 3522861) (lf 3522861))) (node (node (lf 30239321546787) (lf 7896107269240841109532) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291179273090748661770) (lf 125357211287616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 909801896888844296) (lf 16577781959) (lf 16577781959)) (node (lf 3375457) (lf 999910180299456586) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3506539) (lf 8191327255104513048646) (lf 1106053)) (node (lf 1333091880732508168) (lf 8855392004271011168284) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062970472097464516) (lf 8265105225299742343240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076604459) (lf 675616912067182604) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 123154362794024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 1008923970718318632) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 117661971955796) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 972858889278324756) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 1035940073541779532) (lf 14295408787) (lf 14295408787)) (node (lf 35738221944865) (lf 7896161321232462676012) (lf 35738221944865) (lf 35738221944865)) (node (lf 119311441764553) (lf 1080989262411546724) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227913) (lf 8191264178321450680342) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 819740897712603164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 8486529194683838267446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738332016672) (lf 828747002958528520) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211591) (lf 972878685722574886) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 9150593952646429409308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 1080973869248757832) (lf 7449862223) (lf 7449862223)) (node (lf 16175177933) (lf 101164465258508) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187979) (lf 11543830572) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1117018059967332392) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1117009263874359380) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 855765298430066708) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 14228217940) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 11543461932) (lf 5033746499) (lf 5033746499)) (node (lf 104576584825608357357961242) (lf 666609718516678668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 7969885237237047148570) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 8264916049926136627228) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 109964048269376) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (node (lf 3440973) (lf 972878686393663536) (lf 3440973) (lf 3440973)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 963864884028997672) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 8265105227498765598796) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143398363182) (lf 7453277316283856453644) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1140957193) (lf 900825487650652224) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220062870) (lf 100067101294636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976631447) (lf 8855464093750886432854) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956054201) (lf 792716001010778134) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1261056275651919880) (lf 1035951068658057312) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 46734412161093) (lf 131952938975276) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 6124949611188743929864) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 999895880608120864) (lf 3326247) (lf 3326247))) (node (node (lf 1859747) (lf 7527136358968959959068) (lf 1859747) (lf 1859747)) (node (lf 14564270279) (lf 117660629778496) (lf 14564270279) (lf 14564270279)) (node (lf 15906676933) (lf 999900281473581064) (lf 15906676933) (lf 15906676933)) (node (lf 3424599) (lf 891820490707484740) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900799099506311300) (lf 1026906486007955484) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 1080969471201902632) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 9150611993433217990732) (lf 14295916691) (lf 14295916691)) (node (lf 16175194289) (lf 7010438369321756573716) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812111379) (lf 1008916274136809479) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211759) (lf 8412616112101741101100) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526963769431) (lf 131948912394330) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018097) (lf 7969786155846221561878) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 15301640203) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 9150503894947532996662) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913148743045081579550) (lf 666607517010395144) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359031) (lf 111056043720736) (lf 3359031) (lf 3359031))) (node (node (lf 56628540153895) (lf 8855337961075482624028) (lf 56628540153895) (lf 56628540153895)) (node (lf 112163810721930) (lf 9150666030031676768320) (lf 112163810721930) (lf 112163810721930)) (node (lf 9076870067985174806694) (lf 8781650052977196253192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 999917876880851032) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1071975465952673872) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8412679153700431380508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 1008916274136957000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 7231799293808627335180) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 1105960) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607917) (lf 123151745499176) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237781) (lf 1117009263874228308) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 747678907372978196) (lf 991349) (lf 991349))) (node (node (lf 14295408773) (lf 1117004867103031372) (lf 14295408773) (lf 14295408773)) (node (lf 1441187618913386528) (lf 954857686116761644) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136903762043081) (lf 131956697071716) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260685) (lf 747682203089240090) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 85767947091996) (lf 2214846487) (lf 2214846487)) (node (lf 118210990497987) (lf 126456051843126) (lf 118210990497987) (lf 118210990497987)) (node (lf 1153045214564942040) (lf 792708304429383688) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342663) (lf 8191237165519779430438) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 125354795368476) (lf 11611234445) (lf 11611234445)) (node (lf 14966972615) (lf 131954818023496) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 828753600296828940) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 136347495776296) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 136353669906516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117028512710705334) (lf 882786896194338836) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7896026205551422750854) (lf 1080981567373705302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 123156845821996) (lf 13624713411) (lf 13624713411)) (node (lf 1810525) (lf 96764875374624) (lf 1810525) (lf 1810525)) (node (lf 3293467) (lf 101166210138144) (lf 3293467) (lf 3293467))) (node (node (lf 4362346525) (lf 8855211860285916020764) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 112163071557696) (lf 44535120453641) (lf 44535120453641)) (node (lf 1035953273856082082) (lf 7969741112153366380552) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 8191237171017337569328) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 123154362793995) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 94565113888808) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1008918473160212556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131957436235950) (lf 909828289194442764) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2214731785) (lf 1008911878707740736) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 7896071249239915102252) (lf 16711688377) (lf 16711688377)) (node (lf 135804653068439) (lf 9150666042126304673878) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007707) (lf 909809593067241494) (lf 1007707) (lf 1007707))) (node (node (lf 10404098780955983101962) (lf 1117015861950873696) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042086981) (lf 7896071254737473241142) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 7453115184498247565320) (lf 14832738461) (lf 14832738461)) (node (lf 3522857) (lf 111063023042592) (lf 3522857) (lf 3522857))) (node (node (lf 1417379) (lf 8412580074508629049372) (lf 1417379) (lf 1417379)) (node (lf 13490495625) (lf 8412724209487914467392) (lf 13490495625) (lf 13490495625)) (node (lf 13208400242012121219110) (lf 7453367386077380771848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473755) (lf 999906881764573252) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106507) (lf 1116978478555529244) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 112156226453544) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1080976068272013388) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 7969669061156398088212) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 1026930672914726923) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893667069982) (lf 9150485875051465343020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8120901719) (lf 16643981402) (lf 8120901719) (lf 8120901719)) (node (lf 17248952513) (lf 101165136740374) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129505521677) (lf 15435874315) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311429) (lf 116560447045686) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008928926440472734) (lf 675614713043927048) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309887) (lf 1071975465952673824) (lf 3309887) (lf 3309887))) (node (node (lf 88859811084653856798556166) (lf 8412634117704157593628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 918844281186779208) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081639) (lf 6124985642184786214924) (lf 16712081639) (lf 16712081639)) (node (lf 3391845) (lf 7969885257028256448574) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p36532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18409e413f80c204fa055c087015502a604380a8815f021c057413b80c204ea09cc061027101de02f8076a077022481d4169811205a21d7c065075d0ec603283b0875701941d55079868a41e2831c04520c51d4e0308752a30f020407b816d02bd1db6416876ca30b1c0482251838e02411a8c0c63f082d45fe2ea8386876701941d9477f8fd61dfa3d8c7810f611cde38c88450e6d45f6017838aa2f7074c13a916d80c645b28bcc1d303d545de1d284e6a2eb09c4333517380be011403b472999f6191467a40b58e5202d203ac04100be01d2871c0bb018e438a848c045212145c61ed807698ab12e462a474d8e9a025a03dc04700f544ee135913aa2df19ac230516d8bda082a8b5c645158945a63ca8714a2cf015c042870d22a120be417878d0f160c7a8b2d08d0bed458e3008c228407080c05a50e984b243a23d5c8470f554586045826501a50fd604683f48e47015c05a8723108a1c54038800521d9457e15080d2a2bb146c2d443f9811a0fe28adc06304ce034a8acc3c508bd455e05f82aaa2ab17040f55151884a015c19b9150a2a7015c8a8c3bf072d1c9e39380b4a29f1ef423047278e4e1c5c038472d8e5a02d28a6c4a10a6116062c78580a2970a0c1428a7aa2931c8c05a50eda1da07fa8a3c11d095520ce42688330d291dce38b8772a28b0c5414a47558b1e1192101c75504051df640f877ca28708a415250f7802a02d487b8708a28303f415847658fd61d9241ac0610372133409c4793906a1e4a89fc3dd07091e7e3c0879ea27b0c8489dc67705551d363a680b48e4b1c9405a4581816a11942c08722a27344ac18f51378a8211c42b28536a26b159468150df80c6437a10ec083043944ce109875d107d44c6176827f063d44be3e287810e4144b607682450549442e04380ed048a442a895c83b0f091c2e38587c4a2530b64158512784ce0822892c6c522471bb441c884d10951d76416875ca24302ec06391088d8f1a7c235850b0a861b1a389c7130f9d437e13390de8fb721343ed511f85160c6241dc83d10751cae39580b4a23b042c15847c9909a1f22872c0bb01824392877c061036e43ba88dc045211d446602f80bf21c5445e0e685db04091d4641a87508e2f20d438b51158cd6195203ac0eb00e9441602c80b5220a04ba38dc8470e35444e8738290a217012c05451038106016c0e6910b043e43fe3a78761908e1d823aad1030ea11d3639188450e311c363cf870b816a1c3439647078e9a1d54383870b0e2a1e7487f51118e4e02d287fd0ff00e1443e05a83970e4e1e6641a8798a21b10ec2c3510b839a07fa880d101016944260218074a20f09cc03182bd21bd1cbe41a872ea20b1cbc881c8350e4d440639582930eeb1c2c3ba50ff800e0e5a39ec81f0e7943ce879874ca1fb09cc16a50fb908a1d3239cc8470e711e564228794a1f302d439c90f7908e1c9287ac0bb05491d4e07e81368e631cc440f8752a1e7211438a5077811a41da878c70b0ea920464268810a1df0afc09b50ed8eaa02d4385872aa1d7006c01681eaa1d307340fe50e7816a1dc44228722a1cb012405450e3808a01d2870c06304e6437e0e9820880f3017c03c482b80c609cc0e9820a8e231c4441550dd86e2436e2ad84a4a1b3146436d50d783b61a72363c4890f9e1b1c389c713108143562a681c10b29434e04f8420a1a31a9c36150cf8d5a0e4425e50cd8d6e0b6c36d50cb8d6e1bec16e86daa1931bac18d50c7a0f600ca862c28b1689430e0ea804b03d543062398519217942fe239855d217b0474253477790ae1dda85dc1bb062142e62c987c9109a1fc23a3c7470f9720f43e547d98fb2215c3a147338e261cca85bc06f09fa363a85ac04f03d542ce3e390b190ae1f62857c7d910ae20da856c7c70fa7215c3e950ab85460a6c06950a9805a00bc2df50a78d6213e4852c12d097d1c3e376884f0e1e20042e250a3851e071418f50a184da089a84fc55b0c760dec20b509d8d86164c84dc83b107a1fca84cc1d505d5425e17382eb212b022c0ea826f044d424e26e84d50211424602f80ef00e9423e02f83e100f10fc61a283f0a11b023421c834507f1422e2f2869ca1131be437e8614a10f02ec05f8582a10b01941d686b90755420e1d690818bca17bc34e507f818a032c019507d8dda200441e884ea0f7075c34e507980ca10e41d5507788760fe283ac6b50af941ce36c8530a0e3110c069506f8d2e1a6c272506d80be01d23f2c8450fc941ae07e8120a0d3155c21050678c7e1bd2832c6150c1e1acc34e506380be03bc03b506180be0f7c03b505f88be1e542c0c8450f7913a6135866487e3023421c83f089c713a434c84e28afb1604067857ca0bb11e423d9058a0b71bb418c884b109a1e0a82cc1e903c600ca82bc6ab0a221b1a82ac55f0de9414e29a90518dda1f6442b8848a09f1a7c36285c5209b20e43ffc84d0ffd412e11990498dda1db44168850a08f18fc822c5570de9410e34c81b103660b4a820c6df0a8a0f9c29d503f8a8214da81ec69f0d5213fc363503b820e05a281cc69f0a1a1b2281bc69f0d561b1a81ac2ef05e22ba2819c9e505da26fa818c47508ee00ca817c627157940b631682850ce140ae2a086df0aca11c429a50298c56152c2025027850a18b4119502583ee084a361c69f0d85408e227845718d9) (ReplayFast.packedGroup 6 0x1b12956c39f00654a5e0309296a17b156428a847321794aae2d785c2a553014c8d552a7a516034c04482eaa54b0ffc1fe8e08a2471a7c81b82ed22454a8e176828520b54a86906861aa53f19bc94ec711107d4a6e0a28d8aa53338440a58df8a52f019427152958a660fb2949c7810ecd4a460d280f902bd4a3e1348310a51b1fdc425528b811609bc069528984e60822943c05300654a162dd92838d761a7214ec29d0c7e0284126528181a202fc105801d00ed49fe0d88103027d49f6264927b887e0ec292dc43924b549e673f8e81099239ea93bc2f524eb086c172424984920ab607680ac854f0ab405e82a6a4e70c0c17252718abe029c0cc526f888613a2936c5ad0b8949ae23484ef091149a63f687fca4cf1bec37a52658aaa1bd2931c555094949861b884aca4bf09bc188525d8886199292dc345075949664008812871b1bdc37a43838706007c1c652578ef61c4433852558f9e212a929c6f90de949462a08594a41f188c907524f8f921ffc2e1868f090d493637386eb00fe020c90b524b86f612aa924c6bd09d5491e35e82d2a48b0ddc921c473095149061bb84aca47f1bf42d4523d8ef6203c30e523b88e6129a91cd22d091148de37e86f4a46b1c04195523385ea0b9a918c749109548be3f88592a45b1f3c42086c2a4571f2c24452298f221efa913c6ff0de948963f887f30f9220ec24486870d85488e0e48598a443114c3158406a43f0d442e1411b823612aa90ec5b90b6e00ca904c54d2411486e281848706a210828afc29922bd47ee2a191faa25744ac18d5219907640da90bc285046d485689186c2a4271ee43ef521183aa089a905c08500fe482a907c085010647fa906c83b1025482e2298406a413020403f920785de48160e18184a40744dc3ee920190761b0a8ffc5af0c3947f638086f4a3f711ac29d51f980b61e743cc90f12222002c0ff51f7810e06528fac33d07a20eaa8f9c04d015547c638d8796a3df0e5c8b4807085f7095418a82faa3db15640cc51eb808202aa8f4c63f083d169e05f80bd0cc516862d386f10b4141860779060a3cf06c409b51a5867a13748d251e581ba00f42018096a3c701141f08076a3c306ec2c251df8b7e1a728eec087032d476e2ae86f4a3b30d241a3869ca3af1e7c1ca51d58aae105a879d0f303fd474e2ae8194a3a30c9437a51cf88d614d28e6c2a90dfe0caa8e5c3d30759472621487f8a38f01840db80d2a38b19ec37a51c3837204da8e0c01920d946fe2a08778a37b09ac33b82a8a37718dc37a51b98ab61bd28dbc30701a546d631b9054a0e306ec83851b38a2e11cc86e51b18b22117a8d7c333072946b607e813ea35743b41c451a98a9e1bb28d3c443231d0b2e165869ca0e309dc83851a5887e0eaa8d1c1bb0b0d46862e6869ca33f19a4307519d880602528cdc3df00f146662ad84a6a32f092c37a519580620e1a8c8c7f90e5a1c543cf9190a32741ec0f5519180e2001c1ca514f8ff2453a8c7c2770cc9463619e83b2a3171c5c0385189867a0eb28b8c04520d9459e1998396a2b306dc3a951538f161bb28a4c629102945163de845ea22f41f42e151098baa0e22881c6ed0f160c6a876c34306821a72841c1a90ff140fe13b8310a06b010c836503387b645ca814c4d107ae0ec2813c6d90c251d3603f874c90af016c876420380b6080a42ac0652105214e21691668e0f0174383485181c645623aac4290ea9213e12a9144909b017488b484980ca45c2423c42722a5211612c910280e3015c038461d8dba187230dc6dd0c35186636e86188a7b1b7c29e45398dbe14e229ac6df0a69171e35085c682bf02040af41fd80b607f204bc07f012d087e041821e82c302040b041638102058a1cbc05d072d024e03f809287df02141f7439580ba0e521cdc05d07350e6602e83988403016c100420580b608120ffc05b03fd04be02c812e87db02141f6409580fe025204cc07f013120f6229902889171a8c245448f8d46123a246c6a30919122635184888443020c11046c58d3e1b1229dc6df0a7514de36f8536905b1b7c81f46c98d3e1b22243c6a3090d208e81a903290430bb481345c98d4217222e1c6a10b85171635085c490330184884480b907a202a3ebc83d0fad1e8e41e87a28eb720f43ad4801907a200240ac84d10911ed642687b48ed321343b44745909a1d123fcc84522911c1642287048f53211440c478d908a1ea23c5c78d0f151dbe3c6876e8ebf1e343af474b8f1a1d2a39ac78d0e691fde3fc87f68fc31fe43f047cf8ff21f3a3ddc7f90f751e9e3fc87a68e931fe43a4480f905a2052406c82d10191ee641687b88f4b20b43d24803905a200a34ac8570d29202642b880e8fdb215c40447818f02208a3f5c7810fd91f163c087c485e71fac179481f8fd620823f4c81f0fd11c264238708802b211c00a4791908e1e42376c8550dd9212e42986ec9093212c376483190921bb23bdc8510dd91de642786ec8d2b20c434a42f38ef60bca384c77905e5005638480148e0b1c1400a50e980b643a28c3c19d230d449e0319126a26f1b7c89b50c18aba430286cc6b521b1428604590a0a0c3014c83040b1810e02c2056c08701590826031820887e702341f943f7811a0fda106c0630419082e031820a841f018c10742278116089a1d6c065075904de0308136827b)) (q (ReplayFast.packedGroup 6 0x4acc46449059e364efc44b84f50db213b40128017095e147c1c493c711f223b447e88bf10ba038c06480b900ca018402a80170046223c0fb81f303de01a410889010bfe2414225862925920d549e48efd1dde0e641548795048a455470e53c98252049487b52c98a923bec927814725914f1e0329391877e0f147eb4897a722224444b53c5a78241529e1c7150f2a0e529e0c025002e17441c453bf89ea1b64031805f1b6e13d403186d900c23b9c03181471e7d4ef631e86f489eb4ed49de84f500c23c740a38f7ca77b13d402f93b51be940569da8fa580ca017c6fa83bf202d22560328061077e3c4c0a38f7491231824302888f08ae227227acf1b00ca018402f8fa5112e4ed4271889509de13d4449888f07c6182c1b8889d08a622427d2cfa505be4eb27d2d3bd202a08440a9814b1f494ea635b82db271d3e9605c80c900c23b9476b8fa50556182c9d45015a77a3c6c032806100be4f0416d93bf1b1235fc1de859111ae180c80a53c180be4ed46eb53bf80be4eb40a28149055e359a9dec06300c2017c9de8d810292366a9dec06300c2052c0a98ed4a7770a2c18f53918bf618149c8901508ae25ee46681f712f54e462fd8609272122f645e828b11994ee646481f712d11dce3b98290a7534eec9dc93a89e374ed478d53bba77624ec28788f2a77713e427e88f8a7730194030847309cd4ea69d485090a0a23e29d4c9270a1e23b280ec92b03ee230280ac8c703ee255a7d2c0cb018e1ad42c24f1ba75240740308fa51e353fce463895703ee225a7d2c0651f4a12d480a4fa5a752017c7d28df500c2017c6c881491b5d3e969d48ff31f4a018403284e327720b7444a88c300de07dc479860312794ee603093a900ca138c49d88dd277201840e48ee4a77301849d4806509c6237449d81c902963df27d2c06100c6017c7d28dc102963bb27f9d3b51fe54ede49e88c303ee22529dac0cb018e160a9d6c061275a4ed40a581531db14ed69d680611e02051c7b153ada75a018402f93b39baa05246c253af9cea4ebc6b6806100be4ec60a08d84a75f018473a93ad80be368273ad3ad028e053473a53ad9d1e050c76c4731840a1cc409753ab9b1a05046bb53a98db24e329d3c05f1ba54e960a38f64a747018402f93a19b2236bc0a08d7a9bb7018402f8d91056e376a9cfcfe70bb63fea9cec8c7039222f246bc8f90392235a9cdc147029a39f29ccc93b039223729cbc23d05494e56032806100be3bf46e881471eb94e4e44a812d11154e4645f81f712014e3e031806105a94e36030805f1dfe374c0a38f60a717019402f8dd104223eca9c4c7610c2e088217dc1a105f51c1e38381fea6ef06c426881388e6f03740d481730a66467439b9376a70f0ccc1dc8394a70b09840ff518b8aba1292143c45f23161f02020c041050d4e0e00f8025005600c481884a88f5b1e4c3d65381a0fe0eb29bfc44107594df605f80bd0ccd4dee2079379867e0fca9bbc0f702e605823d7c3ef0ca6207c3d753758a66058a9b9c1a501f204ba9b8c059035a1caa985c479108b0d3434e476784b20812143c0eb00ed0a0602e85db010a185c0e6828110ae07fc4228757050e1e0432942818502087c3b387610f021c94146865285030a0c140930b0ca54dbe0e4936da2561b229b5c77b101e18629b4c80f0fbd4d9e09c82d6a6cb018c105802901a54d8e41c87ff0b851f663ec8184a6c311cc9afc6bd0d394d4e3179352a6bb010c03c535b88ea0e1a9acc52521b94d5e1ae92aaa6ab15642d2535386b2170a9a8c35d249d4d3e379819503260124056534d880a4d2e3dd8804a6931af427053478c8a16cc30c53458c7e029c126517d803645f29a1c63105da4d0613f823aa67f388c307533d9b6e3e3c1dd8f90a677079c3065339900220a2879d0f300e14cde7778f87056e3eba99ac7d3097d4cce2b2932ca663154408792faa65f042c2444e238a3e4b9270fd32f1c460ff470f532f87fe1004786532d825a3c0a995c02904114ca6154832ea64f4a342ca5325a4aa49aa991c51d25c94c863e78486a63f18d437a531d87ce40aa98dc55f08393a167478e8502de381298cc52109494c5e2d786ab209d4c5641c86c4a627185c3375311810e02248e95303810e022498151778d7245da987c5550a2a48ea986c6572617207c39551c1816e4702984c01903d54c1e2a99124a60b0234043841ca24b1a7c89253038ab20652980c3e70a694bfe28292fd88d61222736ce6d1bf205bc73752fb88d213cc24450ad8aa21ac409684f3021e12fc8568488a5f3009c00c8120a5ef0f9c30e52f58ac614da979c5e30d394bc63bd87110cd94bbe31c824ca5db203c30d52e9849a030c97452eb8b5e1712974c0b705554b9e12382a8a5cb1ad436d52e3818602dc15452e18e221dea915d22b0ef14b7e92a8486a5bb1a7c361883925b71ffc40a868b0b894b6642186c4a5af05cc71e52d584da076410552d384ce4b12968c04d015907760ee869ca59f1a740ee82eaa59b40ac27b856525971f6c964c7f10b294b1e04182510e554b160e9820aa3970cf48e552c388620cdc2ed839aa583176c1cc52bf810a10bc3fc52bd84be06bc88852bb8b1615d295ccfdd078a3fc295bc441076145563c78719080647941b2822922a94ad6017928520620482959c62924d94ac62e492afa09a) (q (ReplayFast.packedGroup 6 0xefc7ae49019ed20efc7b5485f89420e241c2863b120112ee03284bb055e3f9a25dc3b5077e402425088be85230a444b242b9876a1852008c01100be01946b980611cf6051c74941d1876a0496012801722fd004600883bf00c24e6c74a401180be074400881250a3a24fa008c1d100be35ec148805f127612bc02f83b51af2130c2658011261e166c2ce89268023017c1da895f1aee1c1421382b9097600442ec85d50c21004642f801112ad12ee02f84b781ce359a15cc06100be358c0cf8d668023017c69980631ad201846b18d3100aa00449798d7c83a3017c0318d6900c2358c6b680cb00aa359c0a48d770e0a109c1db80e712860e4425b84bb03a21a5415c807f010a35449bd8d748d2b017c0318d69019202e4130825f04a635f46b7913d1ad50ae60cf872b21e20ae20e8c05f1af235b436c8d3300c635a469881d1039e1ff441b85d50b8e1b0c4b842b9825a08120e7c1d1039e1a52008c5db04c244443cc839b00220cec19c910505720ad43618695106d24fe6bc893b877a35da493cd770e0a4f0437a429180be162444682911aee1624157888d05224e9a48bc5af0c461712482c69b0d2e139a480c021002e415409048fd819202e433c86150c7a0aa247cc25300aa1cac87893c903f923862d685c285230a4415788e091e701947614291911a01941488ec291db156c91d4291911a0ed4092806300c20154012801700460eec1e08e7d1d3e3afc76588ed093a17541c381eb0c2a08a431f86690dea19ec33a8ea71d9a3a54070821104a60a4421a819f10b2439a476c3b5077622fc75f48e1911a3abc44688e1111a3fc4032888d07823f8a470c3b5024a019429884a111b9237e77d81471eb523767f188cd87763f6a45fc025002e442244ac8951e4e05cc71d489582ee05b4716488d911a22fc1e483b5024a032c063852f0b0a3e92446c8bf078a0f2444683b5024a019403088cd112a453478481471ed1233645f83c9111a0184464814d028e49e2464c06500c23b740a18e92918f11cc2ad924a917f223402f8065276a37b245ec63f014e1082446c457130e116422483bd077e223437f8675076a049406580c700c6018402f8055004a160c6fa8dc11b2237dc13088bd1b3202040d2872d0f3e0fe46f892c3095e14ba45ec0cb018e160c092852f00be018c6e08df70bb6019403088bd1bb622fc27586bd0d72232a45fc06500c6018434c869b0bee0b5c46548bd818e017c0318dc11bee176c13080cb0192009417183111b8e0acc0e687670e9e4e241fc8df0911b0edc1df80cb018e017c44685831bc922462ae914689eb032c01284f4911b0ed44468891024a14c2448c3bd202922361de9015076a1c34446488b90ea359c6a8816f1ac921d643a8d5502e6365243ac17702da354a386c025002e18dc2e8838689eb18dc1f9412580be3c6c27a81250db21c3443a888b11220efc1db8dcf094207c2448c6d92729223624e86f491170ed406480b900ca018c02f8025002e222c6e88f9127220e24302889105564e2a445c3b500be009400b83bf076e44246e748758db2017c1da86d3004a005c46f81f1272a0efc1db8da11b9e06fc2508385278a21d242ed3911ba11c369d48125017213d436c80c90e1a147c3058603055621749ce888b117a3d3242ec06300c2217446e888d11c22276096889b83ee3b9a42ec06300c221749cc81c9025a3fcc773485d80c6018479f8ed9025a4eda386c0c7024a13d436c8f1b00ca018c030805f00aa217446b88bf1eba3cfc6d08ed9084e0adc0718129025a3d6481f8f6704c21c3496048998a92165244bc013000a47ba449c6310b91223e14f832e824b4ea4092470580ca1c141df83c51d751c16032805f089735cc1db8d7083e3018402f93ae824b13d436c8f1b024a07c422583bf078a01940308efd1fae050c2508eac889707c427a81250a4a146436c88bf11e604b4382811d08951c1647c806110d212f60e08ed88897018473a41f189ea1b64031805f1b6e13d409285250a3207c445f844b11e507c627a81250a321b6478d806500be07c422b84bd089623342ff88cb07223742225c12d089512f649f85ff276d112e27a86d900c2017c6c241f1918e226c49d412589ea1b6478d805f004a005c9df8897097a07c41c4812511f2249c0fa8954824b13d40f88529095e009400b8f1b112e0e2436c8125111e017c44981f51131049644b844b0bb217fc09288bf08ae2332092c025002e0e24032806100be01540f78d851b9e3744092842706660edc1cc885d11da23f43cb83610029112e01280170712019402f901d2772112c0fb8dcf1ba20edc480444b80be22fc0fac35d1b9d07c678d889709ea1b6428f860b0c060f749db901d113a3fcc22e844b0e0a4ee444d885b119607d40f8806100be01546c28dcf0256049c1b0835521ed226e030805f025a3612382c06100be4e4c6c244bd9e364efc44b84f50db21bec276805501c6241429483b50c16180c9db901d08d222747f985491192114c01c84bd10b2222c44c889b00e2429c1aa81f90e2a1f5438287c9021a49aa25ec89d08d24ee41088629122e232c35692b30ffa1ffc3e98827097a176c337491788d2032405c8061025a42b40fb8eef10f2245c154824720a922764bd889ca03b407444948c988d2152424387cd0f8e200c3e990a71196) (ReplayFast.packedGroup 6 0x39f6021906a9c7708f4717c5d51c5b07540f54df780de2b1a6f8c69d21da37be2de80329bdb1bfc33e4de7866a0ff41f64ddb8bd64dfa6e5c1d92141371e21d85829b8b040c8774dc38ab235c637e84ba8cbf06dc188465d8cba034432f4d6f809a02a2464c3c3080600f406e8427066623249c387970f321e443e083630a0a117a464c3c3080600f406e84f309f20d8c914845e81f3020407c81a521ed231e27984f909fe3292095c333084e100c01e91e50e9a1c740958799072922fe07791e2911b45cc03c80bf10bf007c1d5470d8c5e170a382c6a70b5a4d8c36243858c5e413a092c5db2709004603088c9024a00441c283c1077e3c621c2c06100be363c1de8d8c8023018402f8125119200446bf83bf00c23b82008c011029a0e12207c55f03310e1602f812500c20e146c6888d12c90e160928d6f11920ed41c286d90e1a23240928385076a217c37a85d521110e16030870507760efc786412591920194092840f07760e1448047eb8ab612aa207c125002205043f54125802205040088125081d1c2e2a1846b090d103e02f81431b550e160a0801083a318a43364125802205044648427077e0ed46b880111ade042c031805f002e008c0e888bf1b36355436c83850e1614bc2988d9f04a604941fd840f082a231c6d4833703d6184430a86f5047e176433486751b3a36c430b87ae917f07444648d71117e35ba386c70d0ba2185245fc3b5004a005c8bf805f077e35542078415076a217c36c8dc3213e22fa6e1d2370c2907466b88d6f117e36640e842b98db218520e8c49d0db2074404783b5213e107438682b89b33009406583f89b2b4a342cc4d91802a1c926bec21d0eca4b1a6b8c011028635c26bac17702da38ba6b8cd71028a00426b9c63b20a935c602f8011028236b26b7c0111ad3042c0f84d658a4618521c2c025002e104c1c249719ff63fbc30b8faa91e70a14176831e919300444798971021623224b8c011029a23ca446c58911190e1624e838491fb1c6c049488d8b1e223247cc17711f1005604181cd002923e606c809490bf009400b855510bd23ce02f8065002201846c481411b4d1cde01f8736838f071c88848dd8a6214bc2ad847309551fae032805f09eb36946d583b71b4d035e03f825301b61cb2008c0d70022019402f84f51ba2373c1db8dd288b7094c22d470580c2017c6c38695876e363227ac01101ae0abc02f87051aed116e12c8dc281af13d41e280d708b60abc479445b89ea0f1422d44f581ae00440328fd7055e3aea25bc83f0d91116e008806511b9035e1df83bb00223afc1df83bb00220abc7ed4011876a009400b917f12e20abc008406b80c2017c0d181ad1afd004622d805f1aee13d44b886d90022359422d80d7096e12e40d6855708660ed4031870b0d2a383c2078e9f1d4e3b24042833700d51a561da843307f6155c25b81ad0db21c2c34a8ea68e1723f438544b780c239f206bc45b1aca004403080d7097239f206bc45b00223594219897109ea018c03084b71cfa3a7c0d680d71c1e104c20784151d920cdc3858ea7010a01ae129821101c20154888806b0f3223e41cd800f03f24412385d1d1238a0a4206bc3b50db20fec01a80d70d2a3a9c47e870b23a2018c74f80c90172015414882a50cee08a476682610e991c2e24e90728d2b035c01a80631d3e015400b802304a61d3411485d503d512de02f8d7688b700446b2843312e213d41da806100be0efc6b184b91ad20dec22d858920e5116e02f8d6f0d2a01846b181ad07f6015422d84b708c71c2c231445b88b61faa6b7c07f010a35442078d748fd7017c34a80611ac606b402a87eb0e5935a66b283bf12e213d436c801107f610cc1da8d691ae2017c34a80611ac606b406580551ace039c23187bd257e1fe46ba807f26f635426b4cd6500be0efc008858f1acd35964b884f5002201946b28ec31ad2163c7494d6980ca017c6b98d6f0db2018473d81ad0852038c1da8055004a005c6b4872d0f8a17541c383fb08c635c633486149adf018c0328e9d04a6097c1308ea51d6a3b1c1908677052135a6065806500fe0214705937b1d81359615789709aa70194030869b0d2e13aa699c565128525c627a806500be22fc2508d6d1d5a0efc75747eb8fd615d249fc3bb1fb924ee35486c289eb13d41578065127624fc76283c91d8524fe1e083bf1d9524ee032805f127e35ca27ac06509ea24ec1e0895f877e3fc249dcfe505030f247f140119276257c008828112e134c60e6885692e30f041df82af1fe1257e0088281127601944af83c9055e3f8a4afc065055e3f9249dc28100220abc27a485f8aae0e1227ac06500be37446ea83bd1ba512ee31c86f4850312ec008805f05020abc6eb4291819202e4155428180220a4425d893b076a166c2ce895f076e017c012801709ea0a0442f8dce89eb018c02f8025002e217c6dc428180c2017c37a89711b0e36940cf86d9084e017c6988dc504b2174c30a867309ea19e46f38ddf0502372a698c0c90046089c31e897b8c7218524b8c4a12781257e25d805f00220abc6e949579bde10046b0493b897624ec00849558a864bf249dc05f00ca0abc6e844bb80ca018425d83c507763c440a38f72917f0ed445f44bb8522004425d859d076a019401280171276217c9c88fda92770abc00849279ec2)))) (q (q (ReplayFast.packedGroup 6 0x86c0478236a9870a143b5823b011e0662a60c6df19f552fe68d835f190552f636f9450a97720543c1831ea9730bd482d54b79a5218b45a854b59a5618b45a954378a92150464d4c7fa4e60c0ca1b4b0f961e31fc3198b4ea9671f743eb90a6a9630cfc1fb4b0f8c5618b458754ad8fae1f725a1d4ad0c5a18a45a154af8d562e8aa56cd170c622d3aa55c049015152a62a685411451529e5a986311a354b5e2a692d6a94b11c429a54a38aca2e22a50d4a10a8a150463654a199d6152c632549f8d7616f434e549d809203b4054549ba93633ac2a38a36a93715042a68a2ca93301bc0ad54979b960b92a44c69b0d325222a23d44701fe0baaa4ac2ed2879524e17582e704de089aa47d48f0a82152c63354918c6e156c913548f98de1514676548d8a1a41342e2548b8a82267a4edc9db0a822772a44c2070bed521e34f9214a90b0d44255548386a24aba826d04d0d8552060288386a8ff1aac1c2520581224812a3ec6a718f951ee35c869c98d331a42a5854d13fd31a66348553146151e6a3c8c6f0aa628e2a3cc54b0a9a2822a3bcd030a9631e2a3ac053009e12aaa39c15d246551c6650854518a551be3128623189151b635b869c93fb15144fe53638c724d8a506ca0d0a82151c5074a0d99321534506546b86220b92957c623255e4aaaa34c6311029517e2a1945ea8cf0d74a32d2ab26434c8440254638ab251860b482ea944b154451250d38abe434aa2fc35f278d4fde9fb86c2a8bb0d7c1ae8c06a8b718bca2cc35f25bd28962a185491449515e2a1854f18cd42be0ae90aea8ab20043c2545380a60e22a28c46b25bd513e3538cf4a89b0d7c927544b85da212aa24c5430a9e152462f544785d64ffc0b451ff843647faa08d41110090b7693983030d6e0b74a1b54458a9e1deaa21c6f30dde4deaa20c7ed106d50fe2d686a7209d50f60e48d94a8771aec16a54398f1644c296fc6a325bd50de6e582d0a86b1f4439a815aa8670bd41725431825a1f4439a8154a85f06fc898542d88124d2c2e1542b8c8619f2a14c04b0161509e31286a3284b50943bc484586962112616c5ff0c1630b2a0fc623283d50964008ec6a8470c0c1735421a84218c43178b0ea8432d0c3198c72a83f189c3128b0aa83b024442587bb0811506e02580aaa833070c88154178c4a188c63454158c4a188c63b54138c4a188c4ff54118f9e123aa07c6a917ad50361a685bea8170bd418c5409887a19f2a03c35f280b18bc3825255a4aa123a857d0af23f5500e3118814a8032f748158bd6a7ff0c3c17253fd85ca06cc0b453fb8dba16bc311870ea6d71b742d7862326d54fe61a5810720fe0fe29fbc8390fb640aa9fac6b30bed4fce05f83f8a7e31ae42fb53ef8382277a9f6c0cf06214fae2ca909ba1361b0a08dc55b06fa046a9f4c81310024aaa9f3c01112154af635492bca45f1f6c91753e58c524f5290dc50324361b229f1c5030d914f8622b866ca7bf11e40195139a2721b0a8ffc62323fd4f760ae91faa62b2024412521b8abe20e43e4921a90671b742d986a710664c52884c48d0d031f3c402467fa21219fc340861d26d214ea884c831247a42c48844f278d4e3c9c8aa53db85a64f660d8810302d14f5e3fb8598a7ab20549e9c8390d914c2e98583f8a7a3115c6ca53cf9022209c3364fb98d6a147c2704fb59f6a3d342c78fb8a79b00cc9e5c47b0d394f1e23591fb216742cc24353c588f604cc92453c1a49e20e29dfc0e9229d4ae695c8dd4a773188c5ef53af8b2e1fbe85887eea74f043c363539d8dfa16929ccd0b123f54e4e2cc938ba1361b229c4c64519654e16695845718754dee293859ea6ef210481c522da45a121a9bac05308414dbe1ba8420a25744ac81b5363853e37b21bfc37f084148f636e923ca6af070c6ca53478c521bb2991d2590b894c663108d1ca5ff14042818c3890d320e43614747802221a20c1c74703054b5e0e18182a5933a5c765858f1d9d4b0e69486291a314b061388662a57b13dc90a428781c60a1a3d7c4310f5d4aee288936ea51b016c95e527988524aea429c0e310a53b1e3118ec681af016c06b401580b60052935c54325fd492e0d49374a46f188c9ab5229886a4b028cec0dd2339482e315920aa41b096c10e475581ce1d52427c0e5109d213612e884ca3df155498c4e3b80a638ea6f3c4251bcd371e0da8dc6a3d706d40b448f9807623e245ec55f1179223e37f888ea3cf188c95551c582064dda8aac621268d45362a4926aa28f040c8f350578d3e415a873c6f9264510460da903a8487104412190e7015a007400f822701a20fca89ec5db0e0d4426347853aa1cf02f405f822700620fca856c43f099247d2850c4530b2541ce171832c8e271c4c81e503f8a42167a80ec83b0d8940560e9820891ff149c29188ff06be23ba804c8010b893fce28b84a49fcf18c49364fdd84ce083a7ebc21524da3eae3ff87589f4b074c1064f698ff200341ca4f298c52170a793d20d0d853c6e338929d0d91225e07087068cc310f413886608e0f225c3834ecd888606ec2c14767839a1d9a763c35f25553b167618ec50c5618a46394ec59d86345c3178c7e9d871884312862318e935d66ba92d71e513b062aa84a69d771af435d83ae9d5f30d43228c3a9d5b0bac11e90969d4f18a42e48ea5a67219ba74ec0eb23d5) (ReplayFast.packedGroup 6 0x508c90cd03717292ce6a678d99188a20943448c5f03d2486428692a10dfe18d437a9097031a059c0b282b105b214c403c81371672314c54a844d00de37ca59cc50d2a2a2a1c5bc86ab0d8e01bc59c52a18a1a4a84a8a8a95164a42e465e52a18a1a2a1c58a8c8724af115c67b5219a99e30545808c0b14fa140c85c8c3f0dfe18d437a9097031a05741588c9905b21f7490c8b6ea173114c67bc2831e35317e6cc8d1118822d6465f94f7158e1504a8a8c891ae61bfc6978457050619c4414875b1bee0862612c16702ca01bc09b8b399b5a05046c746899b321a2465386891a161a244128b39298233b46b987030a86344459f8c2b17d2189c28385f919ed1a266cc868919721a244128b39298236646508d730e0636642a08cbf164a30545e586270a1a0bb42fc94fb290d1a264128b390d1233ec97f85491ae61c0c31d855f08d634b42fc8d230d4e434490088390fba1f24385848906a2042c0c98c5f082d1a262a48825167235cc38194c10d1233fc5ee8b370a06189c17685f9289e521a344c549184a53dc31385030bf21a22612c5490c76157c61285030bf233dc5f886a721a2480441c87dd0f9233a6674870a99ef1a8c34482ed27a91a2623586a30c76157c5a686a7240220cc3ee868919d30d44631c417212e317e1f293dc984b1524351863b0abe2fec6208b590a020bb4a5e86ed06a21dbc210808f26822b1a59ccd991672329c59c9503104a344459f8be905da541259ccd99188a2094a608b391b323114a608c2519f611aca678c83187654aca898533217130966cc8c45104a53046128c6318ce33fc5ee8c23166e0d5c28682ed25be521a612c6a31b32311441294cf184a54545df8c89162a0bb49f14c258d463104a9693e2983f057484b4b39aa1e314c65f8b25182a2f2c226869f05da33da412c8250df60b7c15890970ba6063437a482583d220942af8d730c761b5436582b10b9a078c2ea909703161a749fc841e904b36644128ca7104a18145878d99188a53043518b39183e2cc45ec8c5f19d20bb422794f4967353046cc8c45104a1a8c59c909702ba31bc9508c2b07ce14249e34b398c0a2f8c59c82ed184920963028d990bf620945878cb928a24c54a9048259b32425c0ae8c450c0a17ec35192572a4e2c3ca848824a4af1a8c58794c12a6254ac6438b1519062efc1769256aa670b6c15855318d4630eca969508aa5f42c429b552d976e0bb458054e1a9e200cca7080c928d554ae23586a307f60d5c2808487278e1f3ca6783e7109654a65fa82ed16a5549e5ee82ed166d42e61ab844d0a0242e4385552588e215948535523889a33da92bc6dd1062202440a88272a460f9c2299155205a495c1458a5caa47548c57795251619548e142902d0cde115c3228c04a8a32f2c5929523197950de1ab9450904b50dca608815104e2092a90cc53194232cc65e83e722a94d3e92f80bb269d542636e8b0f10961f8440a88272a42549ca9495232a1154a65df8c9917b9549e6438c9919f95486a908b24a4bf0bac92f82e6aa4b19149f05523850a40b433784571d5d548636e8815104e32cc5e58cbd0c8a4e16142866e904b2d4c9c28bf5205a34aa3f6c7ed10493096a818b3918d6342455582830c12495c2278c24aa3f1914683551b850a546aa8ecc6f193233b2a8dc28314e5546621d83f2aa2f05740c952158d0e4852a6ac1d529a951260e4831e988b5124622551588d60f9ca89c50106ae113424384050f721f32a88c285063d543ea8786330c4a2c7aa87cc4d0c4e2c0aa86c46b1059542e8fd8c8907ce34b2a84cb15166e32662359040988b32642a5854118893266623854519314b7e34392dea7c75124a6094cf27c5541e2da9282a7c72054a82883927c5530636e94c0aa0b51246158ced2542141ca5e4c6398c618943138b06aa07540c31286271611540e635863316714a866378357185516e62dc85b729bd48b617687788d274a8436246898d261a24916437f8abe18ec051837eaa03329c2868c14a9ff144465354e582ce059404485b90b6e41fca7294dea9fb16e4a494ceb8a92150c67554fb8d4e32caa7cc27f063153de696862716b153d61429256a78f150c9e354f38a82327aa70d4e129bd53c60448029292553be35586a7173d4b46a11830302ca04e41674d999b320e041b7837b0aba04740f192d0a9db1134a1e54eba26e159491754e98b66191430d54e78a82164c3f78538a9cb160c6a94d99823a3662a70c0c9044d36666cc855d0956477423a847720b207a405c94e0a9c7174c37a4d99823a18ec2ae84ab23ba11d423b84171b324162a70c0ad03310ba6044808b05d1332627c8cc8a9bf00cca6ec1672925536e27f8513182d4b468ee819903264b440b380b90065477604491dca9b31b7c36e8cf8a9af0a1418c54d584ca089aa69c83121624102a68c5b90d39533ea6786250c4e2c52a67cb530c66320aa5ad4b50c4e18845ab543d8aca48bc8154b0f961e18943138621162133de287943c966b533c67b86271669533e310862d166552dea5b86270c422d52a66d4cd0c4a189c58954cd96a218cc64054cb8c4e188456a4fdf9fde3f7c2008e6498c72ccc3198c62a70316e42da9380a99311cc28c84a4a98f06ec17354c582ba14ea9b3c6b705ca0b9c6e5816502ce4d9a3b5c76b0f0a0c6417a82e50332)) (q (ReplayFast.packedGroup 6 0x1a84376876f0476023c3bd880323ce0d4420c4b4385da51223acc55f051a53f441787e316864ddc2a094c1218254245a98b250b5e0724282950b02ba059c0b287590ac64b2ca8647598eb21ffc2e24759a1822c9428281c90eb21fc42cc84571602147c7b1851f05b604dc56b8a6509c60a2c81283a51699542e0e4819305ce042c17a926b0fa229943c5828b063954262a086a129d70bb440a87832a114dde35094c120132cdc0e482ed218232842a488150f0654425a1cbdd17ea0a342af94fd105e1f8ca75815d02ce05942d790c117964ddc5a18563201254329bbc54125412d0e23585050a822bb45a182db026e0a9c53d950b0506201440393770f9e1d7ca96926b0432147c0a18ef6968716bc158810b1685542e91b92b32a5a2fc41d2851f09c553ae5ee828d0abe53f441787e30326042c5fa85af21822f2c5a1d26b0f9a200c2e2482f96861884313862316891f8e84b815d0abe53f4146882f17de347c5a48cd919e60bb489b87e30f165422417d09702ba53044179051965e2cdc57684f90a8244dc2b281c9259520be350855f29fa53ac82895050a9215046508cfd29720724142882f1845541640a88310f0642c4a82950983925442a82ccfd226e3382828cbdd17ae15048289136a9d71bac1768bdd17ae2fe489b856508e213e43ee94eb0f961f5c22b90a72a5a2d8ca5c82db17960ac408592fa905f115c41754fd8c6e0e32a7dc5af0c35535e5f78b4919e6535c55c52cfa9ee4baa955d2cf292541f636e907d255553de3b78806905f20bc33854f5825a01bc0ac85990ff71cd43fd4fab9f560862a72c80125d54ce699c8670a9bf0d74a5e54d78a822092804d0090fb94bb63bd85af25d952e62af8525023a4982a59c28b169d52b62d986af0c8a52560fb85dea8a31f8485c544fa95a12faa25c43d108a0fe2a1cc48d0d024aaa9fcc3e708094f8e10c875b0ed54f8640287a7079d4f761769326a78f42c489b51ff87ce0d7c38593c70f9a057440791ff05d54dde2809466a683507ca10531588e24c520eed49305d600b40ee53158aca52cc89b52ffa1621ff20eec03108fa0772950c6a127f549d61af870b24af1a042e4520386be5192606c50f09f2303260bc50909e6305a85cc6dd0c4e512a857c6a30a924f5278dc6a9240508ce93a82329b3311e482c4c6385163c6a62fc10502752cd61458ad8916b1e0c898450da95a40aa146c50d0c0e14342fe828d18be366468594b5167e329c6878d0715621a9c32282830a1622d2384cb3f1a16540ca60828505da20c4858951d02ba52e4173428d8a1a181c146850d0bfa0dcc62f8d990e1233ec31d855f1972348c28186a724021f7463147098bfa1c2459a8ca1166e33f467a8aa70a0642ba384c5fd296a1c245928cbd152a32cc141851121a2191494f470986e61c22857c6a70c8a0a0c45ad201105219ba384c63b0abe105c28183e5212e42bc364428d98be14341468607161e2d4c6418d2b0b722b02146c50d0c0e317c587828d19fa2cdc63385b9154d0a365878d99188a317c28694c1051a314c5928cbd152a16e628890b8851b2c3c28192a10626495c1468b15150e0a0c364883f0e2219bc32285fd18f90a36281846b07ce114c793922f287a159c2b485b908a6140c34f816b25fe42e478d86c9117222d413e828d10721c943848814a5ff53c444f8a9d25fe2aea92bc46b190e4c543ee9256a62b140c41d87cb20ae12245d3810b22514a86587869f25423094281869f07ce114c79385fd17e252545a652ff8d72417434e52a1961e321c5ab8bf905da20c48589257983e326262fd25718be34b292bd25718be33fa92bd25718be344292bc50d1b32495c9508d730df632fc6b986fb0dfe52dc2fe8b59158e349c69782830b66191433788270f922044935861b0216086c158832305c94a866cc8c5f197e317ca66850d19122d6456392a125fe181c69752ff8e22114c1418670a5431f7c60f950aa45f15049178534a4af143492b8d730c12181c38152578a821434a608d99299e317c5fd8b59197e0bb435188310dda42c43c5950b02ba0b9c30382f529ae34ba62fc6090a1930965df8a87104a2c522dcc1e929e253f4a7289430b712ce65fc8ac516ae209617681c928721bb2344c43b07e914362868cfb167214344128689298236646858cb91876309497f8c8306ae1c2c3e79376967314344128d2c8a1b1a246cc8b3918be308c59b8ced154e143431392a11ae61bfc92b8cfca543308c81c88410fee20fc3d288390f9232842a4850d18ce0d5c226848f079e05342cc4ce9850619ba62fcb39104a33fa59cc8250d1253046cc8c5f167235cc37f94b5184a2ac459f8c2b194e343c14185070d923c6c41c883f0f921d7438583c5043130966b986ff296a18ec1898d9902d633a46128a95254232f2612cd990c7635cc37f8ce90a1a309456284570c261b24a7881e9113e16e42a088410fee164c2b28a9d03c61ae4a6f92df88f21a72612c46b1b3218ec674854118494a8622b850d0a821a7c3648f1b107220fc420827d05060a3440a87110fee22e445a82f327c2164c21b85690e55309628686c9243620e402087c90912042c15882d9212e14c46124ce98abe305428186c910721f243ed8ce8967320943448c5f1b322ce46378c2b194e0f9c1ab85070e164f1c3e7815d1082) (q (ReplayFast.packedGroup 6 0x307e08e909702ba0ac42ae82dd051a307c16c8b5919fe2ea4563931519c611cc91d84ab09da145c1a88053188207ac9f0803108ae0e1ca878d2e9d4b11c47524c1f85ba307c2a08cfea94f12ac35e90af80a6464a60fc2dd29b2544c3508bfb158e20945ac409f851a4c74a5c90af183e027a98ec623294d307e3e38503263a2d4c67d8ba3295e480482b87dd105220e441f87ff0f921d743858c1f06ba52fc66e8c3b2a1e2b046958fe7050619bc8278d230426190c2d586b9074a07b42fb54b9a15e027ca5c8cb90f8e2dfca78c51125a31aaca4b50af813e0a34968900929821a7ca7890af16a62fd4a538825158142be28194c10c4642baa78d52925a21ba498ec503291d4b465e5869f297253048048b25104a2a5204fc28d05ba348416e809f1a212cee31b842096631da43c1409f85ba546c3e3809f16b11f1e3ac8b3a813f542ca8d82dd051a027a1bac4790b7651ea04fc54929e22ea46968cff08d654342828c890abe2cc4620909702ba3a94671809f05ca075411380d103d6007c051837507f2106204fc16508d61524a868c892a1e34bc5988c41131e0c143e382b1220e103c04f80a32646034c0f586430c8a0e8c0eb93f11a4d1f1e0ae855f03164b443e687c7100642c48f3931d23f5546ea8582dd16b20b74a8986a12a35547623c9284aa371524a6c8bfb104a2b1aa89c6310c462d42968c10b24d52cee939830305b2372c59d86bd25a1543e37f91b4aa170b7465f4c1f983e44daa84c631259d53ae897845ea9bb1a8482d52cfa59e20829fdc6810e151e363c68718896f200c25b53238c621a849fd932328ca209a9f4d3e929f5523ea4786c89afb09446be54258d421b74a1254b98c62188c58f54978d86523e41c94658ffe4baa752c6b1025a3a92a27c2e10561500635894009d4b15947525401825a3a929a7c52518454cb63408ec69d4b513c29b4c45900e1d7c8124c27a4261012384c2db2a090b7616e828d0e12340a612c06f04311c2638482dd1a152ceea4b82d08e131c2416e828d265a2cec86093e325412cee59f82ed17d12cc6311835d0a125192566c62305163a9497547098e120b7416f82b1021604749f1862319aa30946534759805a5372384c6a105ba1d64384853f0aba2b3459890b90fc2307c61347098eb20b7438494eb023a05745f48b3f19da523c17686230dba1a8485c877b0fc2200c8f383510956119c8208c6e8e131d6416e828d166250043844b3196622c2459d8b1a8e130b743ac8acd188a1a8485c87e10e120e34613815d269d309ea8e8ca68e1331146878709194d2b365668bc28eb30b742af8c2729d604740b38165056204e416d8758984f0b746138b3ea8031adc9b382db061e07741588167009e5002613c2dd0abe53f45f48c2705ca086c9f182ed0c461b74350877b0eda20846874c27a9fa0bd461393e399da150c6534c278c461b74350950e96772ca427991fe959b2f3c2799508955b53943b54759823a0ac4a7e94b9054e2ab45708acd16522cec52c8af5025a0a2c3ac4aad8c46542c1769513155a309c13f806f27c51d6e3ad8218aa270bb431194e52985543e176905b254609fc556550b96c22f3c5f28baf2a3604b43acc4fd0eb154265ec91ff177153ae2ae811d0325508640092b29673547c68747598db23bda16ec28d0eb24cb459c82dca64b187c82a9420a01315242a08ca096731a8480487590df60b7c84b82b1021604740c694c10dea187c59c8ccb1942152499250098eb20a349969008a7c301bc9f08892a84f1e9c40253338a3248ea996c6b50df60b7c86090970562388c0c58119031a0cbc19586f504d219e40f58641055200c405f838926161062804d00905bb1d6416e828d05be4cb42be8cf319b24ccc5cd50098dd22ce4804532da4fe04ec0169492967315f43ac82dd05be425c158815d24fe042c08e8b3919ba4ccc5d14b399672159489b87dd0f9645349968b7e9673325c59c926aa7bb0ff438653278abe53f2804d0090eb14c761a883e50831402616f82b1023a042c37586e9199633ec6508c25a5f62ce63e687e390064baa3acc28d0eb21f8c59c93412a152ce614687590fc62fbc6798c791a3633641f3856503924b2a3f1c7e3051a1d649a094c1201253ac98e85410d42309486095092182150435082ed1672182ca918c3b284e3052965c54109f24b2c815531d8d424f742a086a10392543c2b284f9264e165417687f116a61f6c98e550f8a821a8459788251539541608e82b0a7bb150462e8b150aca4f72a75d0090d420a343ac934129d54f760e484f927b953aea60948f166e209455350098eb2544c5ee87592011500609c917905a940265df8bd717ea543c1f384710aca0474a0082b10fba0b6c3eb90a716c51f8e350828d0eb24d043f195052182311486086a129824024a758b152a132d4ca868b24aa0b0a343ac93412982523ca909505162a2d4c597845307ce13e4a1e55058cd25304176950502ba5424173552199962cdc63382ed039213e42298d948fc71f8ca89d0c12a1f2efc5ee8bf51796543628291fe8fc72efc5eb8bdd17ea114c23883e70aca13e491747598eb20a342af94fd105e1f8ca85d4c1218232bc35194d68eb3157ca7e828d105e1d6435094c119fa2ce62a08b38aa130bd495153238b5e19bc115932329f54dde1f2828505da) (ReplayFast.packedGroup 6 0x46d4a3882ed0dfa46d42d786230dba1a8485c87e118a60f9c91e821b05d6057490a853a96a31b7465c43eb905e0fac0e74831966e47fc58a445da3fe2efa1f5c83107d6523c22e43eba14a0fac69590a507d62d5c85283eb29821a8404f90b905da1f843bc8cfd24021aa484b951f19c2146c9b343eb96a22d4ca6083ea96a3530404f8b51166e11aca3394970d522c04597851b0d9220e43ed9400a14b523c5fa4cf988d242925a8c2ed2a120a1410d943329b920c6a478cb887d70bb435093e485bb0d44382428d992e1aa460f41dd86be0b720e7c1cf03ba4d0481690b3265a2d4467c846b106253641f5828ca65b073c0ee902d265a42ce0e7902d197d2fce37c851d0b5107760e7902d03b920c667c846b0a86027c380855926aa16a42b184c30996146c9558c3902ba42ca0eec1dd197e33fc2358543013e1c042ac93550b52158c26184cb0a364aac0ae85370fba1f2c385835d18810776a6c95130d42027c65f81dd16a22fcc67c82ed0a8620c4a5e90b106ba30e428d9401a12e4d9e235854302ba14dc2b185a083bb027c7528cbf19fe11ac0ee502d813e1be428e8f0f8ab216a20e7c1cf1e1e40b4696932d99fe47fc644502d839e32fc787d02d212e059404f855924a619043ac860b02720e0c9b38cb928ba33745d1812d1df61b64787502d813e156492986410eb2425c0b2813926ce40b49968c9723fe3172996d09702ba027c2ac9253268211c4996945723fe50045bc53678d6e4d9c18682db05aa17fc962540188e20574a0085632886519c605532d98a64104a7287dca05b319c6658ca106be11a4a2b932d090d073e0e7902ca65f0594a63502da65e40b29bbd52f10614cbe04f87010ab2338c65f8cff26aa158c35887c717511ac62a184690d6204b4a0084bf02ba1f540c993238f924cba816d02d1a594c4e04f882d8dfa20b2816c09f19c632fc23481dd1d4b1bf48da482d8ab21bd20eecb5917f65364a8986a1013e15646978cff0a8642e43e787e10912042c0c9815d1059073e04f81cf212e05940ee453d85be0caa22eccfb0a8632e20eec55929fa3a920e7c1cf013e1564a7e882f08ba150c65c85430dd6027c2ac86f929fa2f2c5928c97197a0a142389451182a40b45bf86b703ba05749aa856325d61ff440387ff21621dbc413853d26262082816c6b1025a4bac3fe88050ffe20043e98733104e530c260902d02160efc0ab445d813e15640e786eb29fa20bc22e476b8f561efa22ec09f0ab253f46658cfb166e32845ee8cfd08d20a14a288c2306ba48dc40288010f9e122c085876a839f027c22e81cf0ab2529c65c8b53187611ac1ae84870f9a200c44941cf813e11749bb8559294e53f4417932308d6516435994d728ce2c040e78c34a647027c65e951b0d664c8a9bbc45d013e1564a7e882f26ee027c65c945117ea2d4ca6f8c3aa9af519c61f50b386ba42cc29b5377813e1564a7e882f08ba4ddca6b94512a3f2fe45ab8c3f29bf0bb4a6f5377a9ae11ac04f946726ee1acc2ac951f294e2c02a8fc1cf294e30d29bbd4d7013e15640ee815d28a211aca339377160151462ac94a6a6ef11aca3386f90d42073c9bb937b0c06158c5f894510a6d4dde23586df0d422edc9bb90b8a9af027c2ac94fd197a535c359951b964a073c65954d7813e15640ee815d0dbe1a845928bcb192e42e423893778fc220b69bb853a88bb027c2ac94fd105e117467d882d1941529e37c85270b51516604f932383ba0594752c6f905be0cac197830505524d5465bc0bf0b0d20b6665846925d6201416f82b10f9e4cba22eccfb17ba2cdc17692a087d70fac2a1854518a10fae64f854f18c90b761ae8c08851b32dc5f98c8105da51620e7c6452645046e2ae84a6822313fc666409f851a027c681828d013e346c04f828d2a3e535c08882dd013e0a343e3909702ba046c28881ce82370474158855d08e6529c255811b03d6075417283230332105482a41cf973633647528cf28223027c146951b29ae1f1c04f828d17360b74355828d013e535c5a486270d3e1b744bb8973195e33cc281846b2402415c36387dd105220fc41b8111021a1d7484b8ab902ba20b429d90410ad2159c1f58c792a1e347c1418cf7042619bc22e8261039e43daa6bc2dd013e0a3436e8b490c4e1a7ca6b551f8a8233caa8dc549195d4af634f92bc85bb027c16e828d1a41543693b8318a9a71b742a294d2aa171ae434e8def8b7637ba78dc63706e2105a27dd49f0065027e04f8d0b2a163c6ca86855d0b5e188c276809f023a48ec25384ad212e119c1a8815d0b861ff4858951b208231bc66a837109f630aaa8dc5af0c463304354904eaa1b542c78d809f0a16329aa85c09f1a1616bc31184b71e3553c63558c1ea9730db425554a788e648ec2558517266b014c1c3931d806207aa78dc09f05ba344260fc5af0c46413a25bc4b70b892ab699a8836813f027c146811d0562425c0ae8c1f155a0b64a538f1b0aba4c74a5c847309560d4402981eb20f61a9495854b9971253c466e54a7a63a33ec98b8b8ca0a3188ca4b4aad823a0ac484b815d183e2ab478d85410dbe157435082dd051a0b8498e905108e6529a828d4b920a13c6e27b8f1aa9732a744128bd6955b04742ae828d154e4c7459b8bdd2a4e33ec13f8aaca7c3479c1f387fd216214e298ac5172475))))) (q (q (q (ReplayFast.packedGroup 6 0x4f3e9e78618a5db1a84976558580c20b9c0818032912f094c44b4c819a3218bc64055838c6e18fc153516f81d245baac0c18b02d11c9e02b8726aaff435c106557d8be6472a9c3c433270d55ee21384b5270d55e62168337072947ae08191ea89070ccc1dc848306c539ce0a681471ce51e863e487a0aaef3e5c15b8fd0a74703840384e9980ca018477184b91ee93a0603093a32aee3a640a38e80aaef050c0a68ee4aaeb43c410241fb83f6177aab9c6bd128555c67ea85db1f9542862a590a081f703ec07a8488a7d7152428193eaa53b4a74362556f8c6212daab6c69705a955ae2a89486aad336dc2ed8dd0aacf1aec9c752d785de4b5a9bdc55726f54b362a092cca3d3029c8f454a78aae529a2cec6230b3953ee31194fa9e37156c78d53c98e024d52506ca251419482e2a5920aa56b00c495a412b80b204aa20dc0592791106620d86f30831559602290c6a8d31a84a3452db8d424b6aab1c5450ef155860218076aabf1ffc2e4555d8516416aaadc1c30a9a1652694d55b1a5218ac640555b8c4218946425559a4e60c0c11e832caaaf11149f8857caaab03340678662a3ef02248fb5553810e023420f555182662412aa7c1332a9b139ca8084e4aa9704cc16a554985821a729b9ccdd1a16159467d47af866e1eba39dd29109721cec39793729b0705340a08d8291eb13fc28988f4a57b152c95e55418066059c17352df8d7a4b7a9d8d37d0cf939d60cc819502265502623c511188d35b673a8da1276235b2aa3c37b0841551623b9058aa870dbc23a84aaa7971ae49e55541811200caa9fc08901160baaa00c08d280154f60b38113032d54ee2a48598aa7302dc06182a4aa5b0344a965537808e01e2a9ac1b1027154c613f8218a1eb033487a552f828e3c02a96c0bf0549467601e919caa5706448a38d78a8030cfc0194d8f997e50046884d799b1e3a5c6bc81471cfd363ea948d8f029a3b8aa94c141028636b2a00cd2d18823224a008cfeaa4f185c10f552185aa0b440db8138aa3f36649af551b83ce18d49894d99a97a3662a7cc2ed29f154566ea8fb704223e5a65bc0bb196d5446139820aaa1309dc3335501887e0eb2a72c69f27a9249e4938da0a9c350241fa54df9d6237540a68f62a9bb416408982b0a9b718cc11d47af8c2e1ebaa6bc51129b54f8e80493e2a9870b54a5fc1050d3952f635e93caa8e3044c019546b89a6131c34e48338d3e20caa33cb3f166e1594597545d84ea082aa2cc687090d4e966eb93a51e05510e7e785911eb150962268598a81731bc1f38ceca8031894a8a4d3392ca34cc4a745018a02142ca804501988232fc2808d10862b3f447db83151ec530362828c0ca637029c98d53678ab2494a992c1010d394c5e77782b71f0d47a62af91e8a5d71aa43538cdaa36f0c148db4ea58ab247f25e0c50918452eae5d585091d492eae5e084fd17554b3ea2b94709917142c6454ea589e62eb21bec1cf06fa027c425c55909da1c042d4437d813e3a9404f81cf09da212c852837d0e121852425c1cf259e4d9c42552cf905e073c42593e50a1632f45e5828505da4bac967880704361e2ca0582e490970df4417884b039d4bd62859324991713fc645484b89da027c98b8b5909da027c98b94d90d4215645fd8d2f197e0bb497a84f319c633fc35e846b0a86212c37687cf0f1654440a7915d0b421234377857906a24c2c20b53178df243321bec09f1d4a0df436083eb262d4f962858b24a62f073c1be882f262e4d9e2858cb8a62f142c98b8b7ea65f16bc827532d8a26142c60a4b178a1613fc58b532589fe324297ac509188140b697a902ca17342e497ac50909e6307285ccc1509fa325a816cc9509fa304a1bec37d039e13b404f92f5205a168465f8563265e497c696815d16b21a8467f854308d614dc3f090b917f54bd604f85a1265e161c06883111e1b48441724f099e1a361c1df8f08a42b139c8e184e0a4031aa467051ff8d562e9a852c55906e2437423a8f0f0dde105c83b85a0915300444544759817a02ec188459d8b5e18620e7c1cf013e156485e811d0562425c0b2859d0e021bd40cc90a50c8210543ac84aca14b5244852459d839e027c2ce86fd236a047484b8165217a42962ac8199009615640cc80ad196e4e722cec1cf023a425c0b2809f217a156485291ff0b0e167405f84ad0332014c90080aca3ff429404f81cf0b4247fc04f520186e242228ffc521211142960e7811d06fa027c38485590dea190485284ad06e21852852c1cf023a0ac404f87598a420ae21bec09f06fa1be41f5c11d289d0df608e909702ca1d6404f90bd0ab21bd432083eb1d8212b42cf847506fa161ca7080d103aa51aa1f5c11d0562027c29182e0839f0fac3e390a5013e0fac0e794af197233ec2a1846b24021f748ff810b247147fe38085590326057497a9354a16753bc36150a587d6073c85287c7013e1c042ac8831171a150c2358623292e519c3548b6f22ba2e22852c7c716fe20c6355905088bb04b478043eb87d6117465c809f0dfa46d49928b5317ea0bb4a2b8cfb297e52f222ec3eb039e429404f86fd236a117441886230dba1a8417690b323fe150ca5e877906ba4804a3e8601181547fe1768c672167188c2a7942488bb027c37e91b508ba2f72763c7ff1d8d42961f581cf013e2f2c6508b250dfa) (ReplayFast.packedGroup 6 0xb0c6ff419da1da4a1a03dd39701ce017421280852af2380c8b6807b0f8244440d081a3033e06747038e131bf237ec08196392c4220d470856398cd638549ec91ed1d9955e6b1c8e1320c24a9470480ef01ce109445f906d1c22006c8d887c10f3255e4abd84af1bf258ee0dc8138ac73418495280e7084a163c22f87c10f3255e425888bf1c2158de3328e1480f71e64abc84af00f6067c0ce8df92a6a37ea03dd16d00ba021421280e70ff21ef419b8799072e176488d80e7084a38448d89621254a19a433583df00f63854a8cc0bd017e19928b6c24f04a2094c12b8e011bfe45b470a5397876e382402383b500f14a4e1908e04827f04fc6fc481b866638222b5c0e300e1069619d8dff03a603a43d487bd10361e6440f843500ba0efc23281a50bb24b549628e0104e64b1c70381ab1bf20834115c2c31c0906961df8435108e45441cc822b1c1a15ac0d28e12a3d7097410f92930ca544f61329396857b0af47024d31810634c2879ce0f0677176c21a80e90cd6371c6a8911b1c2237f4b1083bd0f821e641cb839906620cdc11584b11c1a384c21d833b07e5371e074826104220efc89e4d39884e383a69bc0e91c1d103e001800b21e50cee0cf819d1bf237ec20791ea834b066c33580e9084e0cec1cb87990f8245bc23283fb0b1254646e3802f1bf6069c0d28e071bf20b2409b433b866241da115c00d04ae19ac074842700ba1cb48a787c50f02119432a854b066e0ccc19d801301d2109c02e8d371a72189420487b30f7220243bd861d045635f2b1ac81f0cad58ce0db813d099a38441de8e0eac6310d42ed808304c2016c1cb879d0f3243c442682b32c6258bc888563181be37f2b17d14725e737ec93cc19d1bf92076131842b07560eb425784dd09a217647098e11035e195c93c87e9103917a62f492f2a00f0f4c6ed4de3ac5e378c1df9006ac5f0edc1dd8df2ac5b0ac4b15c04f02413a16318862f1629328e28585111945389e7138e84ac53133c262869c89b7135426d90d6ac4f3d8c6d0814b1db156462d685e09cdf052c0a881531cdd563eac79590ac4b1af427248df91be373a75fd2a51d7d3b26b128ec90802383ab12c40307fa3832b11c5f70c2158862138591077a1192b0fc01f07595876029838aac370ff49ab86172c331efc3d583eeab2b0acc426535787fa56526a2c2ef1a8a4d5ab0bc2ef26ad282e17581b305c927b64f681c9038226624f6ca73037e2682284c9ed141614244f749ed89fa13cc4f6561582fe4d0ab09c2ed05de26b2206c40d2b79312e2a88553189539a61f380911cd1240e456862712055846239947aac1f1db411b560d88a61662278c46909e21222b03c63b2c0d582e2359609821e1222932c019005207aa744c6fd24c935d66ba8e88a47f148491f56078ab60decaa9560586ee3fcab01c5550a424902b00c5211d8157fe37891f6a6d71a849b550558c7e4152951c62d25454bbe043808b25dd3c867ac81471df105ce7468e3502e63c82743c1731c61225644a8e86a6af15349ab55fd8f320e5a930c52524c157ee233868f243e572aafcc639071957de36e86250aa62052771cee30db23b62a54ca190a9228da5ecca2f0a9a33b24edc9db0a9a151c5ec5073a0e60932673d4a91466151c67355f58dba1884a4355f385e2153440a55f18c5219baa7bc631047653dc2e1534ba1220cba958c6292561102e317840b26961722af7c78f06cd07fe00981fea0fb1e543c744838c4641f201fc03f090557b635d82d6abd74fc41d28614a92b1abca4a46938b66191434955e9899241e2af3d3250065579616882d5036e530c9b08138a49f493c43455e3844a0baa8cac01d2329578602480b0abbf0bb418c55dd83ce0a9aaedc44f0ce157662ad837b0949575ea5e8032a6734ce42e454c7836a531a772c1a5033a06a477255d380ae574aaeac0e12ba93e2e12e825904a23e2aaeac0e501d236aaae9c05900ba3622ae8c55902d11eb619a83ef0f5a0d92ae7d30f0aaa1454ae6c0510949571623893009c531aac3624e279c4e571471455cb8aba12aa7f9c4731fe5389e0bb8e2882db05dc0b68e26ab931a64168513d886a44f2ae3c1a101ce1cb2792c55b095938e63518551102938ae715817302da38e2715ce2b02ee3c92743ce871c153a0e7418dfe9d2f007c03b4e899c223a240b78e969d0f3a4c0b78e869d073a0c0b78e8a9c5338dc0b68e28ab8b05cc791529da53a19c2a97c61712054cae99580d28cc709dc33153b3a766054ca9755c38e0257062aa85a8ab7f00ac1c353e18a8a4f82adec43b26f145b60ec916cab770d0c1c355b98d821852adbc5e70d3956d62ea82b8ab670cdc21683969ce7006cad94d83837204f26b5ce731b0635aaad9c02f070d56c637c85a8ab5f07641368208ab5b03f48908136ab57405402295a9817a41b2a9ac1032a69569e09e813b0176006c03b55a588720d141d955a3a2f2568616c91f9809e0ac242bd1f9072e00340098856ab3f07240e089d8ab3b56745f481c113d156760e481bf147113a6135915709d146c61de91b0ab3710dc2158592ab3303f409d5597836e04f2ab5c50b2ad51dce070877300e149462b29250ab2b109423055938aa2043c24755919646141459e558f8a22142c58d558d8ab61082ac5c64326c5562623d84e6ab0f1a7c2a982ef27a9)) (q (ReplayFast.packedGroup 6 0x10d42188e131c16383484995a4a467040c919422b8456586215ec009027a1ae4adb420984123854aca85ed2b2a093c016820a84135654127802d0412098c70382bd2b2958660168208a72f0efc9cb8d50abfb054c70855959bfe096470082531c06097c70382e31d59522621e83f889b706bcb1782bf1c0d076e00481388337015c2c5842924521fe43de8851033649ba0ecd48909b6384c0ed96291c22162c70a81d91c0200c400e9595075a55f41da8e09211a57a62158e0d1d9249bc30b83352c31565670a8e01017e10e41d18e0d0c2e591cabcc3c91875522601883b32b4a59341d78e0d1c2a10fc70984232911549e0d18580a9130f5c1ed83d31c22354470492a50b160cd442887bf0f560fbc0ea86171c014e8e33c92e6a70f5224a4f51a78856098c88850299c0e06846fe4661886a176c1cb43d984224e8a12dc58f0346382c21383e12052384200ace091c160ccc213805d011a0ed491480090876005470a8dfd04b6017c077957922b645841348dff1c02381c2ed81a12bfa4a1a12dc08d002a38546fe8e0b1c120ed46a883e3034e17641ec41a78666109c02e8397028e1e7c7028df9099a069c6c195351bfe0afc6fd82611c0e0204ae340158876382c704800904d655e41f18dfd0cee002421d826b2af2354400a81471bf2133441a8d83020a178c941401580720ccc213805d245219848d38e011c0e020c0d0825b0e4a051c6fc92d3106a37fc0798014a4df48a47068ec9084a117a74bce9722db068c6fe4e97886a09740418e9722da0f662ed83d8a2db020c12e84351d2e0174914872b21e21cb43cf83bf0012595c1cc8df9095e4b4c6ff959502793a5e02e92290e5643c4396879f077e00242ec88472cae0e640098df9095e04f4159820522d907fe13382a9084e10ec0ff8e0d22a21e7440f823d1c02097442fc6170cb1206e12e952683ff17640ff83d9a5a637fa0ffc5d90bb649bc70a4009a70e0024707881b1c16033c1e28e09239617ac0ff8e148013383c00484291c2606e46fc8dfd2cc2383c00484251c1a10a4709881b1c16217c70883d92bd1217e70780090852384c0dc966f1bf1066e1fd83f0801337f40cd8d510012381c0db8df91036382c05d81491c220f648b940099c1e48a474b819b1aa237f440d8e0b019e02ec0048df92cb20f64268885e801359746ff8e0f2452097c40d8e0b001212bcb2f81491c21066e6fe819b010237ec0d89664833759746ff96370335409e3e2845e8337206c70581ff1c2a17ac70792291d2e59746ff819b0e4608447018e050ae619dc1eb9026acd713446fc522981ce37f274bc5d91036382c9148d5107b63a5ab2dc23d044d3a5e40d8e0b019e02ec74b83aca453176440d8e0b1c1e59746ff805b0336033cb2d9229075a496c198833d1c1a382404292a5007215cc888914f0f2619a41b28e050b820ae2b2dd65d1bfe58de12f966b1c0d48a69148572ab6b472c704522990360f5c705481b9c1e59746ff805b0336033c06684272cb637e40db81b10372381c6fd8e131bfa097c04080e722221e64b1b8d51077e160433492292b6a12c470896731c2a59b440d5673ac6e07fc6a855b5acba37fcb2d8df9036e381c12f819b036237ec0408e0f1bfa039c0dc8e1300b658dc6a883bf0b0219a421391110f325964ada85db2ce63852adac39706663814ada8e08ace7383cb2d8df91bfa039c0d88dfb0102066cb2e8dff00b606dc703825f0372384cb1b8d51077e160433480cf019a59b62ec8664a45359746ff965b1bf206dc703825f033606c46fd80811c1e37f407381b91c26016cb1b8d51077e1604334842722221e6406780cd245158deb1b966cace30edc8d756379c1e109cb2d8df9036237ec040819b2cba37fc02d8dfd01ce06dc703825f22221e640dc8e13019e03341da85810cd20f8470884b124530e6491485d92c6d596e6fe81472cb63542b37c1491bf959b605d9172acd706dcb34cdfd2ccb051c6fc565dacba59946fc965b8176596c6fe56678be6082ab32cdf92cc737f4b30c1471aa1597e06780bb07b2217e42f8076acbb033470282c32029596e0a4917307c23842b2cc573270f438c6a8502989624e1c2ba87e90f3507fe0ff85739c22054c6fe41ff9bfa03340a38df91c0a07fc6ff82c3041e592410485f1098e435a0ffc0cf2c7a051c6fc8e050db2596470580df0336015c0db8e0704c606c46fd8081016a1fa488887510f3206e481481ff095e15cc1da881b87ba206c1cb41ffa4520e6c03781fe8ae7384c6fd819b019e14bc29685890ae614cc70683f907ea0cfc23a87eaacb30f5c26891f5075614bc29683470aaa12aa814c5d90bb640a4705565789720e62b2ac66b1c1d594e2ec92d2aca308f4154564fa0da3542b26c4410765592e21d8e12834f0efc071842700ba099ca9a8dfb01024b4c2ec85ed072e38543cc96490592381c13181a722215926104802d02752076212833507dd1cc670a866b085603a42ec824f01a212bc1d2881d1bf201640d580091bfe09b47009635258d00260d58059056e002488891050ea2003c10240098012002c398481d874e20729dfc66b277d591e03b8d50ac8b051cb21c1371bf1590625784b9027d58fe26e8e128b0310a42c0563d8856383ab1cc3db0be64a041d6557980be03bc06952878106096c888516d9c0a) (q (ReplayFast.packedGroup 6 0x3854130800900ca0f5c1e98e0f1c120bf48b082971c02384c041819a852f002403291611c0200546a88e110bb20a5c87495a4852f0bfc70740f9aca637fc2ec800901f219dc14d8e151c1e09842ed8e0b00ca0a5c1da83d707a6384470482fd22c2034c700808d05ff57a42c88dfc85fb10fc21c8e131c1a02140cd4297a4520024b1e8313002a354402b903324b610fc7068e13010a4a4c70381af016a1df417e40f9aca637fc2ec80f9237a0aa470a80d104ca176c7008e0b2396382414b83ad24b60cc47068e0f086200546a89229078a3abcb0d4297802a35441eb857281f3594c6ff85d9002a354402b8009052e383c91482ff211e382c03283d31c1200e411e8e01010609640e6819b1c2610fc0698089005602346fd83b31c1a1374212833501f237e20cdc3d31c120f5c70883b5002a35448b6819aa11f594c6ff85d9211d0bfeb298dff052e176417f8e0b211f176c32e8e1485ff1764b298dff1c1e002492d9033087e0bfc2208e1485ff384c7068425010a48a418980151aa2015c13092931c0e06bc395877f05fe07dc830d16b158140ce03280d300560eb23d4d0d704150bee03b92812c3d096eb258e0c80f71ea43b84015802a37e4b37911b1c21005670781db05f6380c830807b04b6384c26e801520c501ee6fe8e0d00f6423c705425b85f6380c81982fb1c06418470480ef1bfa096c8b941db8026076a847c2fb1c0640ce077903285f70bec70583db22e6223403c80bf09b2007c42a42fb85f63824803c04723350bee19983b7084e38146fe8013001204e409b90ef095e0acc70383950f361df417d433b884e0edc8b340719c1637fc129805d2452108c05f801300120cec70a843d088638347098085066e4e5c8b6872b0ff2444487887150f320e54b2084b10566384403891e31aa107660ec9666868b401c847843f1c060d141d990e989ba4a62849d22904e609b413a8e071c0238540d58083234d0d168478e11079248a40188331067a0d147048e0d084a4b54a2e8e011c2a19acb0d508f87ae49f2803cfdd1a7337f4424ce0505865992104c2530026002438b875104124a641598136840708441298d3700ae176420782030ff11c8ea35813889bf09d42f69364885b0cf480342bd83464afa009c0131bf2006c15e8d511bfa05248478e10857b004cb34426fa2a23832115ce0f0852384a101c42b0bd63852038c20300e1082610883d9040700140fe4125833e37f2081c4c9253103ce21f84391c2614cc7064013841203cc01781031bf6020411592330026385413582751c0637fc69b805b0406049470596371c265224706924b085e43e2092c22b0026385413a8dff024a09c4700801b017a09ac701826f21d20acc004813d0456004c70a82751bfe09c470081cd0412006c1358e0300b6040c6fd82771c0e34dc9198081020a03cc01682bd02c61cfc39e8765016a483421982291c2607ac26f91a0857b08ac0098e1504ea37fc1358e030412016c69b9233020637ec04082bd1a721c9215ec22b0026385413b82711c0e380400d80bd04ea37fc0e6820920da3544068802f005a1d843c8920d044208a40f583f90b8217547068e09066e0f9c1dd803906c909be108964e824b08ac0098e1504ea37fc02d81031bf609ac7018d37246603440408209005e1d44888842d0249080e0098e15020a17a2009d2330456040c6fd8081020a08240098e0304ce080c15e826f2102382a137cdff00b610d413742bd8456004c70182671bfe016c91981031bf6020410482032b2a09beb0c8724840708ac0098e0304ca38041338dff039a0344104802f0ec2088430b812587f23832009c0131bfe3814082802d05860af41064013845602f400d8013042243cc6a888491c15004e69b822b04de384c21b80131aa243cc70580bd2065004e919805b020637ec040820922221e6439590f100121c8c70585db024a080c00982b3073612bc09e4723a466040c6fd8081041208ac0688105005e1c8c1da88548e471c8c39385d9007256d2137d63d00b634dc919822b020637ec0408105041200bc395877521e209bc7038dfd2caa213a137c0d104de38040e681252126382a919c10325e5424e26e9081076508ae1158e0d2c8e00bc1fc48578fd215da115d65b1c2a10c401380210012591c06980d5045637fc02d81031bf6020410480f310ae382c91990932cb2384a919d65b1c2a10c401380210012591c06980d5045637fc0818dfb041203ccb2f85871c25215eb2d8e15045637fc2ed965d004e0084004964701a603549198e07045637fc0818dfb041203cc216965f1c2649e4040820310ae0accb19565f80b60204b2c565d804e0084004964701a648cc703822b1bfe0414017965f1c1621541ed8d5104225972b2fc02700420024b2380d32466381c1158dff2cb63854879965d9c06381415f83210eb1596eb2381050bd2199ab23c1032c32591c1755659835202d439e924aac9b10ec7065647a466381cb238e05057e58bab23c423045637fc02d81031bf6020410480b50e7a591c70a964d0872382c8798e03005a596ab26c1031bf602041048423045637fc02d80b50e7a591c70a91110f3202fc079801b1c1a492c709843f1c16383c2ed833722a20e5c6a883b500ed591e0798443087a384c9258e0cac6f1374b265619a452383aacac103086e) (ReplayFast.packedGroup 6 0x3e469b8071033637fc12980051c1610e470680850e4a1ce4108843f1c264afc3b88e0f088238543358295062603440d28e010012069c703831105660b8c0fe8dfb001e03cc0b141a781f2066c6ff82531a6e00546a88057000a382c21c8e0d042210fc70992bf0ee2383c2208e150cd6213c6fe41a59c1e01c40028e0b01f2066c6ff8253002a35441088d3700ae020c69892c72222176440f87170166382419e813f24b64dfc7068e150c2e445209fc0151aa203e40cd8dff0422383c38b80b31c12001470583b507a20822059c039078a15aa038c0151aa201c494c822b000a382c85684c91c12383c00a8d51007202cc0028e0b01f2066c6ff8211084a0f142b58e0d0e2a080cad24071800a382c00980090272137411540059c1e0e3c07c819b1bfe094c00a8d51042234dc0048dc700e20efc2138e15027e3804045827101a601846fc812510b2015c888872723221d44002812d03f904fe0cd8dff002a354407c821104a6109c69b83bf0e0e17646e38e15071e01c409f95091c0d04fe0cd8dff039a020c21380151aa20efc07c8253042234dc02b80130012069488891910ea212bc09f81fc834b109c00a8d51077e03e40cd8dff04a608440098009035637e40d281fd0eae43ec38a83d9000e04e425791d6834b06ac17f419b81f200546a881a7049e09d470a8e0f085619ac0cd8e0b034a07642ec865683b3005412d8d508337066c70781a704da380413a8e1501a203e469b80151aa255f42f98e0924b60bf4706419b834e093c1368e0103a6383c04180c300c6004c0cd8e0b03fe07642f8819c833700546a885f303360d1470941ff9c1200546a881a71c1e0e3c19983e303fe096e69c8fa483ff00546a88057002600242ec85e7108e1c8c3cc90931bf1076603180131c0a074c7d282c50339069e70780f9002a35440d38e0b084e4b142ec85ed1c2a095c33581a50cad069e2f981d90be60024220936481f3380c0d380f91bfe17cc96940f99c1e380c0d380650012096c07c842b084a3854706826b011a034a07cc25b1c0a380c0d38065001203e470a826b2276034c19082e881f3380c07c81ff1c0209647079229002a354402b8265010644443a887670566096c0d38065002600241338e0d011a034c134826f9c0e0adcb2142679c0603e40ff8e0104b2383c91480151aa2015c13280830e5a1e0442f426584b607fc70081cd1c0a380c0d3806501f20024059902904d20c84069913b05560a940468e150cd208a4706861723d5096e0ff8e01039a096400a8d511c0a383c9148e03034e03e402b80d1084610fc21c84411c26383470a825b09b606b46fc425b8c2e020c396872b0f021d94329881b0cd208a415441ff802a35447028e0f2452380c0d3806500ae00248b0825b227a38ec21f8439088219a41908e091c26383470a8dfd1c0e0f140428261034216020d3c1ff1c1603e400a8d510012383c91483bf084e069c70691510f321f041328e01011645848ad8dff04ce0a4433484611c764a92133c0611bf200546a8812510a6097c3d642659c1603e400a8d511c1e069c70691510f3a43c413282671bfe09643b3826f10a60bfe159962f1bf1099e132821b03fe0024031826724e64caa132c1a71c1a382c00a8d511c1e0efc0ff800904ca37fc133936509be456c15586012a5e3852132c0f9002a35448a887970ec2073412c885322763854814881b04d2450a0d3ce0b1c1e109c00a8d51077e48a40ff80f900ae004c004808d22b637fc0d3826505223804155913b04d238547039029250e1e643a88399109a12bc09fc2b3056e04fa148c00905224582132c1ff001202348ad8dff1c1603e41328e1504d6034c0308df904de4b04700426f884e00546a8922900ae38141908e0720520adc94387510ecd099621380151aa248a402b8013001238141908dfd1c0e068412d8e01250e1d4442682b32c89096e1329650834f07fc004808d22b637fc70580f91c0a069c14f90ab0642008c00b80611c0e07ac6fc82b70bf20b6446541a78cee385470786790cf61bd400a8d51227a380474b8e13077e03e42068e09066658c494c81a71bf907fe70580f9002a3544068842305fe0f4c0ff913b05563854707866904b637fc96986010bf209bc706843b1c263a5c89e8e0084df00546a883bf245245443cc87c126ae118470483fb0706127470896211bf9096e1148423002a354411e8e011d2e07343be41ff87a6108c07c80151aa207fc6ff8dfd01be383c12d8e15088610f41378e131c1a1e64042928d0f5b4a4c703425b802a35441308e05047a0c8470090291d2e214c12d426f802a354421e826f1c1d07fe1e9829f25a617b470a8e0f002a35440ff8e131d2e380469c95ae87a703e406891bd0552385470786692a5a1eb41e98dfe8f5b00546a883bf0846098470283211bfa381c0d088531c1a10ec70987552c6a1f0a1e9d2d321be17e4ad142ff81a20f4c154952d0cf20bfa1e9c24701a20f4a3bed1eb1c26185cb2643d38dea19ec15582ffa3a2381214bc3bf0ad503e670780f9227a48a407c913b1c2a594c6ff85db1c16176414b925b1c1a10c40428261002a354470081cd0c2e0bf4704833d23960ebca80952d1c2608a440d95790eca38449b8966a85fb185c2188039078a3b2419a87ad2c3617048cf4297876a594c6ff80f92276)))) (q (q (ReplayFast.packedGroup 6 0xe6ca4b8cf2873708c495e417d98ce31bc605851718ba070496640d9a982156c06c817d0c46533c0f38c7882fb15542ad8c6f093e14fc276817d18f216bca46827589da1aac5bc94e505de44a45df417d8ab614fc0b894870d561aa4a3e8b7918ba16d49b041718ab60bc40f38b1481b31a7ca60849f0a7e13b43128171089a03640be8cf3046207046ca423185e205d60f38b3682e318942aa853f0de21bcc0b8844f1a1e05d468185af06b24d4c3fe880510121eec30c84090c86024433e8b3f053e561c5f441758aaa05c42278d0f0c4a17e468381750d4e14fc178948682e318940b8417d8c4a195a0b8c5550a7e05c4202840706b20244681817583ce2cfa0b8c69f0f6e1ee441d877b05de2fa4894921881b3530429f84ed089a189434f80d9080e05c434386c3290e21040be93d682e318940b88d9502de534a0b8c17d02ea16643f7904081b3189434f87b70f661ee441d90b10fea1dec361859902e21a1c8204093a98229242aa8707149e156c5048a2f07ce28e404989fb0a2e185c51140938e0e293c34f85550ab6282451783e70c4a22044428a390a7e13b4226943d134e09d42b4856700de1b249ea8839107e21043da88110eba1e943fb8405080e0f342cc835306b603640e4871507361e5c38d823101251c5679385b30c32187432785db045e440410b47078ab6282451783e70aaa28e429f84ed0a4a14644fd94ed1445195e1ac85af269a4d4a118c55b1412155451783e70a7e269c1da8a2f147208c452785190b0215f4511806f0aca1b646eb423194721134276869f20724f5441c883f0f6a1d7420382311849194e176823b050a09fc562461ba09a172230bc4f70d524fda2c9c503290d160602280788aeb114c3364573869a0fda26fc55b29f9136e31b86fd208910e631192ec881f37042c78dbc881b1b14145913287db0d7c38643d98d16413a1e9c6f108410f4692381e5026600ca1c7c1bf06361e2c2a986ec852b06fc9b64207852a081c67643458d920554399884085fb18c413f85c5096e201c3c5875f2262054c10c42078d4a1aa466586ab171a1a9c67a834519e6547434286c1154e081c1ec95eb0bee18041c78c230a2601bc1e9835d07a20bf21e9c3d30b8d0f664a78953154e33cca8e869b0bca075c67d862307b201bc611851b2aa2067425b91ef0a1632821ecccf3154e33ec48b88070ebe188c0eb85e512a6253c10c83d91846180428d8cfd2aa20a0c01981e5166d0f666798513096d0f4e40287a70795081e3538cf50bce33cc3558b8d0d4e33d410389530d52332c4a7868526c252f465080330a160794ab78b36868b1a9c67a834503da2a9c2fe8c230a2601bc364883f0eba08521a2c6a719ea16d43548ccb0d4a17dc1d38953129e0d1482c43d188e632821a2c6a719ea16d43558b8d0d5252f46654295852a33b217ec35106ba328428a9262852b1aac5c689530d4e33d43548ccb129e1a9414a8cfd19f60bf4650850b0d9220e43ff82ff19e648dc8b142ff8b6a547a17ec51508e64c3cae79263022e37c214ac6690d562e343548ccb0c861a142d38cfb0c420a5461182fd05b22f74553828b0cde209c41488111076186c364821b0a16328498790bd288d0bf63538cf50bda1a944a786a919961aac5c686a719ea254c28d83a50d0a0b4483884e108e632842fe850b096e33ca14ac5130c421a9c67a86ab171a1aa466586430d4a1b2441f87110cde0a5416c8bdd05162a9a14ac279076a17b416a8aa722e60a54a8a42c5867e0fe2148c55105210a9614295de852b131c2f44291821e48aa13ac541245e164c343909a84df231c137850b0a223232137c8c719a6231c2828c9484db1594670426b9a0618a46874267819a082a132c29f0651096e6f183c51bd508ae2a2862507ce309cae24209899210fc8f04203a766589a0ffc4732bb107f617886332839076e31094e883b30dc479241ab88d20d7c2a78486834f0d442e441a585da51a20cdc2c106460c420b0d4a90aa21534652413f806640c41b695ca824b18fc04f410399d653cc65240f98c7e4c6a079c429035e1fe2038c0ed009602b4885855f225a489c154401581fe5602009c42901ba0ffc29981610e821cf43d8871f07da001c04a400b8a663152004c0e7239100160028df9002a598a002c00501aa00546a88057002600240ed84af1c1e37f4005879500e259140a988491c0a38446ff82bf09a2381c70581a104be0efc7b440719c1e076c21384292c7e382a007c58f0ae9002e3de8dfd002a3544afe80051bfa383c0ed80d5017e02e405b80151aa2004c00484d1098e134c26687231c1641ec70983bf084e06742c7845f1c120fec937834d07e500160058005024a37e2002c1db0016001470580151aa2003c6fc81ad0206384a007c0051c1600546a884d10ae5002e7078071000a382c03280f9033637fc12980151aa2084469b801300120694700800f1c1200e41e280b30e4e1c54042800b21f638340fe843905664a2c137400f834a38040458e0f00e20014705806501f2066c6ff8253002a35441088d3700ae002419e800f2222021470684392516034c703827101e61764398840f076a41e2079c0051c16021470684392395003e0d28e010116383c0028e0b00ca03e4004813f001e0eb494580d30756381c1388730801f1d4400a8d5100ae) (q (ReplayFast.packedGroup 6 0x325e7558f5902823be2519cc9717c606fc51948d78022235a785c9d5039227ca74bc6ab171138ee2ad91ba84571594226822a9c2b1aa46654e138c5a4e12424c62f109138462a1960a80ef157403b4e0f8866595a706c5452b89382e35395909c1310ac8b7437d8b820df20e7c5c1039d381e29090a49c0b1534903481d87fa20722d1c7010b45380e21396709c0316241034dff847e430a6fec55b297137ee2ad92609bf318dc8ea4df18a2e49126f5c6f926f537a623995ce9bc700ac95a46b189e61ac26f0c05f2ac919fe36f867e82570edc0954ddf8c46480a6eec2ed2409376e317942c9b8f18bc93a4cf78c5a33da664c511199116e631685b89b2b0514a944d91a65a40b26a8c55722b935162a592209a73188c9f44d378b6e4e02698c33d068e12aa3b5c04f218d01c61228070885f10bc1fe858f1bce1dac42841b5836a03fc0c6816884e309c490843c78d320b521dcc1af2619096e12d8de307820ef41dc8de084b7096c69883c7078637a2698d0030792377212dc25b2009217642e8fe299d718ec1b9841684e709cc1074c97838207244f14c8d8a960d7c281924e98df14449c590d4862f0c5c9c94c55a7821b22613c54b2c190d0e28c8342982f18e48ed4c0fa0aa027a556c12d0689258e1eb8dda927715747f948cb88d21aa428185490d864fac41c88370f921f4c2788141097d027604e80f0918f19ac7b348999fce515489844118822139a440d51b0c2115d6315857490eb0724282889890bf1c047874859955a1b0a427d29f0d89213623592fd0a6e042ca8b48498a9e5132148c6a30521207e09684f31cfd206e1d286b908e613823fac10f2471168e2ac85a28fe716b4a4a47ef85e218b43bc47d789fe11723eac2ef2ab91ede17787788f6b154408787138e2613c23d8c12d1c39096e12d901284cb1bfc13247ad9a4e34bc3228d2c8f4f3c846e647a59ece3c140a38dd88f471ae4273479585e202442a9904904751df62858c968ee3303460b8c0f09fa32323b2d4431fa11d462da947a8e83139c07e92148e7b0b4c16a82730f511cc679f8ee7028e36da396d5af05ca0bac139872783660c422e8c5d10c1d1c7e23a9544868711cc91d84a500a20e1c0178343067a138427381b926c204da38ac6fb05be388a383c05900ae0562356c4f71275195e6208c2b09ee30722cbc55d033115ce011801703d515be22195088a7b1bec29e456dac4a4d2409992ac88770bc41778ae0858b10ec16244fb8d464952228cde107fe377a203ce1f1e1510168ec83aa879b00740168120879704640898dee873701448d5435b885e4a5214bc297084e4f0a1a9c35f287109d608093de846345d4a8482e482fb4a1427d41718dee4362093c62f0c4a346a06cc0ff02d1024e02480aa80ef156c06c8171024e05f403b83e719fe146466540778ab60364093817d0126127424f85550462338c68885171882113468881c1188209d403b83f484eb34440e08f7680ef033c05f908d07ee00bc00f8e951ed63dcc0b480ab00ee0eec43a423182e2156c06c812702fa1894049849f0aaa149428c8cd5183a1134276823105be0ac2118ccd5038253046a28bd682fb322428c8c5c824f0364049849f0ab61554276812718ce322463784710aca0704a998b79214e1f5c3f99250824f15540b880d90126049c0be83e704ea08c468842758a4a30ac118c56503824b2a0bed34f19fd049e0b88625095e024ca608491093e156c2aa853f09da0ed40be852f024e33b422681c119da0ac416f8d4517b9049e1da8625095e0f9c23882310aca15bc2b68d070b660e4435681270a76057413a8b95025a13043ea88110c3a086c17542758d6e508ca36959d0ae63dc412ed1d9075d049e35683910b66259c4b186250fba1f7c3d187d71016203c26086190c3a049c12e8ab100de0f2c1e685e106a60d6c2288d90846311c4ae287dd0fb61f5c3f890cf1a0e11340e0859682fb05c4049855b0aaa14fc1da8625095e13b429785fb02fa502c68183590462101422785ff1a1d08c62d787b710024d4a0bec44d038205f467985af06b22a9c03783cf284e1c320bec3e70aca4ebc815417181b2024c24e855b0aaa13b46858c8319f634b42928519187615f466e844d0382159423885970fe61f5c8678d230bf6346c1ac8f6e81b3024c248855b0aaa14fc06c8d0b190633ec27681c102e21fc43f987ff1076415c5d1903d19ba145c61d90d11a464d84a8385ab26a6346a0b8c4ed284a494461d851719b9036634f80932982127c2ad853f09da03640be82310d9220ec0b88c790c4609d2118c4ed0d8615542ad940b298205f40e08c670d3e13b4420883b0fee494462e8517181605c463c85af0c4652320b8c55b298214fc0b8877903ce533a0bec3e70c4a15542ad940b0d3e127c29f84ed02fa2e348948bdd05de548c95e840682fb0f9c29f86250aaa156ca0581c10d56415ca438839108208c43ff87f719e616642d793dc81b315542ad809301b205f431294c10a7e13b41cd8c2b0a2e335435494870aaa0bc459f81e7292e340a1cdc09301b253042aa855b02fa189424f853f09da0e6c32b851729ca0bbc1788bd7165e44a40f38b8925a2336232bc4ed093e189432b86ab16de44a4ac38bb68caf14fca4382f11602079ca4b8c32880f308c28b8cca8737070431286a9259a) (ReplayFast.packedGroup 6 0x109c1ca4571823a14aa245c9550ae21f9c3cc91af072a11b42454c8d921618044be494980c2017c73789159afe05146b3487b823a378a431c6a70c421914427485b8dbe558a3d2c63d26cd15be431828b10f513c63178c8c84bf14ac1f141f1aaee3c02071d0131266017c03080e3274a405c0f8810b272a018c39880c9018e097c3d383112ace25f42ed856f0f49097e031806105ea0b3c46886ab09e1038e80b80212026005c0f881210216018402f82032016158c071852b0ab24e7412f8f1309e31b1c4a7425fa02e07c4085939500c2018c02f873101960b3c9c795670d4a463c36387a50bb6252207dc939122a153c27840e38ac6038c032806300c20f1c92440e380be23949f380610406146c4b281c91b421524276901703e2042c912859901c63b640d684af272a10cc03187310192031c18887a704be0adc42d86c9220a20e43e480faa02f402c4c749298a1624ca457c92b115e50fc0f38928a0274f9c80588e50196031c030805f040607c49ca85170a4204744b281c91db2404c4a084b90b0a4e92809c06112ca072476c805f040613b49ca80630e62032c80988c3059e4e3c17a86a50d86478442193a50f1612e418d82ef10dd230e78986c310821fdc461886709724352809c12d056e21bc177912aa01f018402f88dea0174ea480593e6a01b1acc36d500b8192182c05c82ab11ca031c03180610622261c468889f05164cda802c6fd0cf93f0e2aa903e9e77188ca324f398c4219143364f3180c60184af682e09e33155491f4f138d521aac4614e6b8baa18523f6d4ad0fda19ba6f1c55d09591cee05f80ac8b3b154408784f0872353449e6434b87223eca17dd1e7057b49642ce400b80161602095d04301b1041e2c782bc80872d5c13f8bf8801704ac15795ab008a41b405e92c50d76035405f80b7056604ac890807521220f84083812307be0ed40e9805f05f6180c2fe85e714f245e4169869d008640c41a583311bc605ac005819f996e1682005c2290bda17642bf826f001609047958ff11f6e067c80b9021201619ac735419f835a3fe47898fe48017106412682e3033e002c39d80851e623c6480f8f1320253cc680690051e27095c789473ba01e406c39d8f389e3301641fe8f312b66406412b8f189e631e5c3cc87390f824a447048f3a80173f047de8fc71f863f1479883fd001539ae19d87970f321c6c3e091e526ae39aa84dc435073129e648283b88257074c0958a78a0230f9ca2f4f7f84fe0a2c5aa4f798d421a8c6564f6d80ea106274bc6a91d2d3cde21283ff08be44bc04b4f2b810601fc0428e4a9da31484765c555095938f681884aa8be30ccc789412b8562441c2ec810707be01140e9805f05f60f842f886030bfa18042f385ed22f208a4ad5909120da01d405b80bb017e035434e90310772161c09585a104de3b2c0a08f7887734b7caeb412b8b0e16841378f2b02563dfc0a08ed082570164215866b04ae0ee40a08f751eda04ac71e43b98b423ae476792c912ba0ee2795cf551d5305047544f19a0263cdc80c8fc10102426a78acffd1ffe399c85e90009e27017421a910e9c4b1fe4af74e2189623bf270fc2ef2541231e12686938dde16a2161c8c71e99041e02281d32b5641b405b80bd258a1aec08382c30bce0ac4349951d0085041e022906d017a4b143018106872f0d2c9424107ab563c54883804520da02f496280d5017602dc03a83df076a074c02f911b05f617f42f385ed22f20abc11482e70d760e5c083869c872f176401983312a3a4a1423a834b02d205ac8f6840704de0e5c71244079c3e101c7898e209e2b56ac022906d017a4b1435d85d901aa02fc05d80b700ea42441ef83b503a6017c78c911b05f617f42f385ed22f208a415882d301fe1a74019903104ea0cc46f1834b02d60b8c12686ef1c3a161c9aa8f149e33011483680bd258a17b479595ab008a41b405e92c50bb2035403a83df076a017c2fe917904520ac486783312a3a4a146f18475069605ac0ca911b0ab2387478ac3971c3e101c789c4031e290e5e04c826f1e32404438e87210f321f141cb845f1e26164476e50cfab56011483680bd258a1aec05b81d30bce010a795d5ab008a41b405e92c50d7602dc0e985f50742010c1584ee58c7e41a20cfc123033e3b940d68f2aa023109c2158425202129e602290ce94c72b0c531828514f123f647e8796a1d3110c2c350d7885619ac23250cfab52082a349c0fd224204e2161c2c32b55087e3538692839b073412c821ea18f518c2d250c3887a0fca17dc3db2c7217cc01882fb017a082a85ece0323e24792841c08121050af621280e7057a4512856c3bf112d42962b28c1c9ed73dac837404380be010caf3509b88564efa849ccbf0a0a3442847c0cd017606dc8e690f4a09b020c1289110a09312bca6b84f918513926041807f1c91411696b854d246140e62a7835f28220fb2819d2ff208135be20e8d6f082d2c4e5898c770c662d1a589c6310c5e2c4a68cd513168e189c68c502d880a17da241c6a1090540a631487b6a007143ca4c467188a619c27b8c50312a9006600c95be8e9b03743a64f6f9cde053c6b1c1491ac5042609981089ed754044824f698d7a43f4923474d87fe1d32793c47324c51d36212874c9e4b1534a0c4c478a16311a06dc03b01b61d32790d3b917c5))) (q (ReplayFast.packedGroup 6 0xed40108017095e0ce409082bb05620d541b0806b01ae018402f81411b19035e02f8daa80d7008400b812100be0f1c6d7842900d6035c433810f1181035e031805f1b3601846bf80651b4e038c00b8023056e07dc6d1839906460c843cf86f51b3e035c2e98d55049607aa1e3c58f1d010d861aa814d06aa0d84086806101c6008400b812105620d5405c80c90422050c1e38ed686c3018c03081431da90d56086833900c2008400b8121056203ec4b2806300be0d541b082111d02103c2c7939a881f038c06480b91d1a0f1e9d191d086c33a84745858f1d3d0d566b38d7b0b1e35da15dcd5305750ce62b1810d01f625944418c6f131d0aee071806300c20b641e3935e821b03ec24585710a5612bc2768965076a0194031806100be1ac46a9898f11a224cc81b86ab0a9220e441f883710821f2440687770fee0434321959b27e225f40fb82bb0bc20d5476a8f470b32366c094833902861e6c363885686ab018c02f8355028e103a1aac06300c23bb42c78ee8821b40dc41b8777107e1c44406875d10721f6c3e485490d562184032806100aa1a440f981f703de25f435c84eb0bfa18042338975130e121c244894f0c520d841aa95f1021a21342b4866d01d2159c87b46918f92019403082bb292a25f435c84eb08ce1d1c24442bb80c6017c347869109120aec0a081431b351d1e0318061042a050c0a68ed48d6303ec9da463d86461bd22b9c637244d0ce670187e70672121a2b8c06100be080c07d8965062e14442828930891703ec071806100be44a416c938f0d7a15c410140fb81f6122c071860126c6032c0648666891703ec303857281f7038c07d82d901f6038c380848b0e8e1bd431e86b08e8f038c07d8021002e15542ac81212251122e06480b90552122a358d5670c19168e157919723d903ee07d88d08b3b142c08790388adf11ac148448b81c60aae380832e81f703ec2b182ab09da146c290898f0d5640dc41b87d3128633e449942ab8556122c494898e8917570c07142ab85560c5e030805f1edd03ee15580e30e020c5c94b848b01f62502245d29700c2017c4a184ff1edd0c5e276851b0a420c5c81b88390f92122c49280e3279221bc7088938891713b481b88390f92148428d80e30e0204b41ee93c90b4a032c05c8061004a005c2ab83f30b3a02ac20343178a36250409685211262038c38080c70172018401080172792169443f81212ba2155c08780ab1cd90aae06480b900c6018402f93ad0a360c5c1558941025a3b9c6c282111dde0aa412283dd1dca387477f8efb0806247218bc0e30e02032405c859b065e4b9c37a42ab89da40dc41c87c90a42146c1da80e3019202e4031806100be0aac0968ee71b0a08441ee8eef27923bfc77d82a9048a3b9470e84030b390aae420873310721f2403089251ad20c5c1559394862f04a478181a302a90aae2c4806100be4e94219848a84f7158c35841c587763dca07dc0e30b4621fc0308021002e3f0c4988121021e207a071c0e31e261b644c780e31e261b6418b8f3105ea13b400888e50d92210c3c580fb063a242c472889f05160c5c300898681f7227c47280e31e261b6418b8f3105ea13b436488430f1653e400b802301f622a42fe81ea81f723940e48965037e3c4c06480b900c2017c01080170e8e0aac436852101f615bc0908d6a81f70c5c78984ed0d9220fc38888790bc623943a3886d07ba032444f80b9055606f40e285d90022032c032806100be009445e83f301f6042c0a681411ad6361c6c48d8b1b2609ec04285f081f73c4c472874710da0f7445e84ed0d9207244b285210a3620e43e4893312aa03ea43cc8e51e261d1c43683170bfa038c36c889f05c21aec03280630bee190c4c3897510ef0a2caf8486d81c63c4c36c886b83ce18523a3c3170c02402a18bc0e31e261b6447289810e8e184446b8317037e07244b285211b86136c436887f10f221dca03886a862f038c78986d9131e260400883170d4e323218bc0e31e2613b436488430f16260446b86390db20b84472806300c20c5c13c867b063a0bd416b86bd120e370c8ed852a862f3c4c27688e5062e404c9b6890781c63c4c36c82e100c6018417a82d70d7a1d1c15784ed0d9220e43e489811256241c29584db0b3a18bc4ba459d9222244c2ce886a920f038c78986d90e8e18444c08f19120d24ae0718f130db20b84031806105ea0b5c35e869920261d1c30882af09da1b2441c87c907ba405c4b48879127a4b742ce853f095624aa80bc747287e25d2809c74711ca1ba41778879287e21da483cf130196031c48343179302235c78980e30db21d1c30880cb018e370c1578317120f145c457c57f1a663a0218bc0e31e261b64031898111ae370c157896509da1b24421878b10821fdc41c87c90c7208a417088e50196032403280610a561af416b82f526da0c7486486e9062e165445785632492119c2438667120e1bc433e490781c63c4c36c88d70e8e18441ee88bd10721f6c0c9815d129e47ec1fe892091af15cc3a3c98101c6227c78986d909da004447286070c6a241c36488430f16079c4549131037e235c4168746a01723940df88d71b861d1a4c0c97d130e239444f828b01c63c4c36c898f10c62602789c0e300c2017c7898f6f855e35e2789c0e300c2017c1578f6f1291384e3228e128fcf) (q (ReplayFast.packedGroup 6 0x15542974d9b81da024a6ccd3250241364e025804f0331354e23d8d529b1b103c2524d8b8dba348a6c3c47709151a4e37986929b0b033405d82a89af71b745604d69a05e29826aac9a705de29ea1bfc37f21a641b26a9c6bd2a9d2756a0d824c935b045c245499b9e1627544d69131133534ce24585b70b7133e62b28d06991f16dc7b54c8d89fe142c6474c4585da0bbc4dc431b8a9e28020b1c5110d86210c3c588410fee20e43a2883b03921a7c2a682ef21aa166489c831b085203a40d782552226453c39286330122377439c885b031203dc0b14c318062007c0f54c0385b2568c168426585b209925ffc98105a92ab684b809f207529e62548077095527c6207928293d70bbcafb4127824e31e2187c30d061e034a4c7c93d2c59261ea9a82e693030afc8a081389293047c4a4433993020ce4617436d86da0b9a0c1c2ef037e060a4c0c3390c4a300a4bed5cd094d25d637985a892d3144c60e477d89fe1df24b2c4ff0a2233524abc30327b6508a4a7c2d92a09252eb1683cd0eef04cc3bb47958c661e524a4c1170065250e2a88543144d03ce12a80f292831b7468d493d81fa0b5249cd4c32a4124ce1778e38926309d4a3d492b88f21cda44fc0ff0241220e44f888313e124a60e08c26924b163417247f58a161fd2490c35f0b9124761a889138a2a3c9a488c2f128d121a643487ff122e30ea485c6fd120f155c2d447e38c461f8a472c0a70abe065246bc7010659092e2af824a91a34da470648cf8d42445a465d1d910a923166228fe68f6302443d848c3982e027a460c43f080922de2a691248fb3207c84b453b8fb214ea404c7fd101253ea457c4730e6d22a620784a6913f151c2a98bfe913706fc47948838a8a27aa43fc4ab10f311dc23a887383ca21be0ef80328927156c34e944b0926105a2f6c5ed0bc65792124c199009a09220cbc19710de0ffc1fe8e5c90df3f642018e5e802300444ab83fd0806357a0cbce611fd610047ed413f8aba029c0cb816723ba07940ef813e90db04746f18ec100a64d6a433c4ff17f9218602f82d690af1a6c816484d8366064a40fd0eb02d11e6e7f3827f1889000e0018e3c8eef000c53c43b980060ee21c8c00307211dae001876a8e3f000c38f42ff80060bfa1e8c00307a109d600182748e8f000c6f747378006542a1e5c003079515b6001856c82fb000c0be419d8006067209fc003027d1c36001921c8d63000c9e646ad80065502348c00328011a060018d988cdb000c73a45e1800653722dcc0032a3d163600191b68ae3000c945453580064a9a27bc00322bd13c60019070897b000c855448b80064162228c00320b9034e00180d28067000c019440f800640c21e3c28b071f0bbc0df831e86db54d4169436385de0e3a1b0d61313aa0bc456c4355a0ce0df219cc62f0c46301a191c2bf2b2d0c5e2a7835f09e21a1434393210e190bee424886885770d4445e410d8a160432125c0a723d2065c1f294c483bb18c43118afa838f142c14841ab90021a3c2e241878d564492094c3e705f5043642493d281f702440c340e38dbe308a065c4ff1839032660981dd1861031e1f68681035502e636f905281570db486d406b897242f2031c003023251c2030c0fd0271017ea5f8138802311446ad400381c6000c16f80111216000c9d4806b01c6000c37d8e230c06018c030805f276e1cc2035d3e700d6000c9d488d080d704b4001860312fa227c031806111350196199836280ab13fc55640258d061a3491c40238c764612001c003113d00867f28f970bb63fe200bc6f1065d000e9f3806500aa03ec4b280230d5a21043fb873309ee12bc001806b002e14ac4628061025a0c5c78040178a7e259406580c7017201840128021002e156c2ae80ab07e605a443988c5038243540968e9902aa385c76f8ed30b32127439b8e2a80d71ab442087f7106e1f4c27b856508e2435485388cb10ce1574460406580aa12bc011800301f6259406580c700c2233c27c812d129615fc2b28f1d0a56127c7404055931e008c00180fb12ca250c46886ab20ae20e442087c90fb61fdc02a8563252e145c499894f0a223844441855f1242371c4ba81e70c0e22dc2dc898680ab144429f909d21aa220c2af855d124224cc4a7846b0e160ff429a402381c60b649c79573131e038c16c95672252000c07d896509ee042c4be90d110721f248a68933093e128c032400381f6259403582bb049654147f9806509da03240868061272a000c4678867118612f2001c0fb00d60aec1259505201e03249ca833312ca3fcc9c6842700c2018c02f873108fe0ed402a81f703e60cec3cb87990e361e4401183fb06c6000c0348d851b4204a40e340238172005c05589650196031c00b802303d608a48f285851c6e163c732424b8576018402f83dd04050436ab3810d0c190326071824b01f60aec035960503ce259406580c9018e02e4030805f055217f42c28665271a4e944c3858f05850196032805f07c50436303810c857701ac15d8ff301f60abc06380cb115d0aee03580fb12ca032c063806100be0abc1ee923b0afe0aec6bc858d1d010aee06380cb0afe34cc4a48f7c84971bfc98f410d81c61bfc00b8023097607aa035c0fb00d614ac07d806b04de0434030805f0042005c0908d7881af36846eb858f1ba501ae08680fb12ca) (ReplayFast.packedGroup 6 0x1b041708bb09df703ec4dc836303ce3bec786c6351d112ec60f182b11762524a77dc6c105c227a435586c310722f6c41f875d0dba361c31382f108922ebc03785f9042a07dc5f04d8795c22b640e0806f1afb3d8c88d8da097b71b7434f899914e619345294bb183d2227a513d30f0a2a4d746ea4a118d8214bc3eb900b1ec526e6a8d80fa86c7181c07d429782ce213492f40fb8d820b844188ae9052e0d8c62286ab0d86210c3c588390e8a1b7415884db212e013c085941f02ba38b417282f501f6061c4dc94f91df503ee62289df15c6361c07d8bba86c720c457482972062311436082e105622ec4027912b1c5a50ca14bcae90d561b0441886c310721f24170863917b60a5c744869f0562136c0f2810b024203fc17382f506c62554513829585de0a521b1c6dd142251bc1b18c48852f20c457486c105c240c47b1863904520ac40f2911b1b422f7c79f87730a5614c409084af07ba0f5c07f8f5b1eba3d84756803906660a5c1088f4c8ee719a424f84a10dea3d6c33d8f6100723d341e282110ee52f7e87095af05c92f6e31c86ab0d8620e43e489df17623a245e2cbc51c222f6a5d8c6ab0d821b0c420873305c240c45ef8a750562042c8018bb10c022fac7d281f71e7d2ba6418889b15d133c61088fae98a722f434880f895d31b0417082b102161aac3618839147b1f24657895519e5226e36083ea906720c45f744498a9a53920b1c255037e556c2a68163035e11223b1c6ab0d86210c3c58d2b16a6226c5244025821e15440128e388e2f189c3108ae88ad7151c2a28a08872718843db41fba06e21043fb88391d8a07ec51e8f0d184e3c0a15ac10b19e10a3e50d84db18a5087e509818683f731a4762818683f30bbc17689b080ab1aac2d9864510660ad42ef4037825a40dc4208733107e1c4440686ab0b6607ec1c98e13043e19144318f390bbe0a3c02d81f91afa08740de876300aa056438b80370ad51f5e81795a70fad40be3eb959929bd244617782ed1351193631395f28bbb1b7456f89d917a224442a38bcc872716cc32683930bb907ee2d9864f03f5402eacf8a1c9e43402c40a49c5a05e27120c4cf21031128d64f281c9146940c681881bf27de2f7a647c5b5191d04fe08e813e862f140c18b43558abe0d52829c0e921ad0f6634183d8801f10a4007421f8c42087a81fc0e7207d1c7e988871e95f74c4457d4f798d3e3de26fec4751bf9363e2a4921a8207040c6c743438d6a0d0a1a9c62f06a507f62a981fc8b2715242c950438c424f3a340c69b0d010a5e1df829688731b7421c43d98dc20f62004c1a30011003e0d1800e802706a4009503f884e46c2174c2e92b09225e10888969bbf153c6ef4f219466188c81881bf27de3c82818c9df039228c2817c1c913994086acc82b095b72b6c27f9020a05b10ec4ee502195be0bc44ec4b998382015256dc2ed05de13fc4d949d79732275c1788ada97330bb417789ae95cf2e644f482f115d9278e8108ae705e2278a810c2ed05de26f280fc69910ad406e31c8e88a03328fc1778beea02f0da483450138d720e9423985172429403e7a391eea017136c4414cab978e55ac4f24a3d97da32ac4998a3c9287250c6574fdb855e52142e44bd997b215042a38a38858b423416284ea93730a544dc4fd98a8215345134e99830e2e3a1d3c02f074e3a627e1c4ed0b5209ba7b5ca1b11362c927a3c37906d6252420796009e633a5c8924f1f894a3c7c2564f27874a1ae4239874124853c7e23a89489e2715648f680ff03292d3e2908a7f0fad092e1a8824a948b29141788b4e92630b8415881df126133c6655895519e124c61e589309e1b2eec17789fe9e0728c41778bde9dff155474f41118a220442774c55d1dd1310e27f8c429c1b11d4245471f823a1c7cae54c618fae2f52627c52110be0faa625c02f02750ab612282ac94ff04ecacc84771d81206e28b881a85130a248a74a139c1a154c630499f942626742a2899e9427154c2a38a7e8637284c625831a9407313c50a854f1405313e2a88553189928165028c4e9df7268c2a98a80970b13fc5c24b8789fe2e1a627cc4f0aa6285a776c51724851dce12987729d0f56747b28f611c6e3d6c7ae806b1db13a0e1728a0b06212e2e31c89d482db3a0c0b68e871e3d2dee5c58b7a9dd3047498a4ee588d64c0276fc50b195d37be2858cb29427312c5094c45988a37bc4ef4ed3948638e465949bb9da626ec17689e09da70bbc1788ae49d43442c20c4e9f8d720e9428b84730e824c5274cc47924293a065ca850316fd39d603182b0837706ec0db84e2939327242a6855316e539b66298a1b0a9e2822629c5510aa6314a5ccc2ef05da270a569cb99159e188c5694b998c4e18c45cc4e658c4e346a730c2b121d658aa4e4c9c90a96273272ec6dd1491361e5dd855313bd30de0488c3695f7157408e95431b0e129a577ce5d15de189457d4e5d8c4e18cc6034c2f8a9a27ea57bc0e3185627ecaf98b0083bb077457b8627185d38f631f91b89c5716d435c84730a2a37a4793836f0721116665b85a48893166422c844922253836513854513fd37be1788ae298c3151c6304c37821e001257ecdef186e189c57e4def8c4218b457d4a058aa2153c5024de3819a0c1c7864ddd8c7209346e1941a9717150c5c54daf81fa58ea6d1c4a90006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c56a406d82fe1b24421878b006e015403c86c105c205e403680fb04fe44c41c78363138903ee01b805500f205fc36082e102f201b436488410e6620e4488869f135206fcafb8acb176222942ad837b03d2078c001810b02b6181c0378ac880db18d4364883912221b74528862700da3a2407d41798d92210c3c58ad302f207ec13f817b071e273a0fdd48f159d01e602a80370d820b840bf86c91072210c3b4878b14de0834a6582a703f601e4176827f29f20bd41194079914a2b542f0828b10c6007c56885fd159201e40378dc883f70834a6581fa841b0834a8d8ad2841b546c0fdc6dd2a0a2b5c176817b16f653920bfc03716c505ee313948e82f3523c53540fb94ce24cc4cb406d94d211244cb405583ce00dc36488390ffe245c5cd4037806e07ec07d86c105c2083402a883117620a9c35586c310861e2c36082e100da05e4145838f1f6e14544e194f905ea2f7c1589599266d05e635586c310861e2c4d381bf11e62992036c6c105c20a9c31086ab0d86210c3c5883f0e22203436e8179051652b41c7866f037a3edc324806d0b6a17f4b088a1082f31aac36188430f1627b447989950d22296202ac20d006e07ec07d86c105c220c45d882a70c421aac36188410e6620fc38888390ed220ec36e86c105c21a7c1b3805507ba184c4f4817919ee0a0c3f7866f0c860b0c178817f047505e635588a715b238ac0378adf025a055c0ac817902f657d21eec6dd1332294c3f7854714e101562aa86ab0d8620fc406852106ee581453f9263169e17f4780846700aa2f4a1b3c6210d561b0c421878b107e203441c86dd0d3e2f6ca56836707ba361caf98be887bb266c4d589dd08ae33da1b3c3670bfa0f723cbc1c115c10f765f095f315c90d9e2fe89e0841b00dc0fd86c105c220c45d8820d06ce00dc07d8831054e07ec35586c310861e2c41f875d0d820b841ee8ac50f2e010c1c7479793ee26fc242c06f2a610f762aa85212c0a3edc5a78485153108361b38831006e07ec07d86c105c22ec435586c310861e2c10688390e8a0f74411912b05ee0be418f88410e661c1c36082e11ec60ccc29786130e2f16d4b08433388fe17041da837707c20f5c7ad8f612baa36847ae8039084e0ccc71243dd92ba482443e4367806e03ec418882303f61aac36188410e661b744f2871708922f946558a770d820b841b38bb300de289c5ea812d223a055a1b3c5550a42581453f8c60841b06fc51a403783f603ec35586c310861e2c41f8711101a1d7441c87690dba1b04170889b0f2e16241b3820d0c4220c41538037051652b4631866f1f6e192432381bd00da17f41ee82ed11e653e4891924d214630944848c152b8e153c81343dd917626e4580406d8c2625fc1da83e107ae0f746e48fb31f6201b42f841bd85f206f418e403781f620c41538367041a226c0fd86c105c200dc30987d71f6e14b445188e2806f1e5c1b3820d106203ec15386c105c200dc28d8fb70faf0a145324037876a07ec1b3820d106217f435586c3107e1c4401b8e13157500de52b803714b908361b38797113607ec07d86c105c220c4419820d0fae16d44c5845103d24f2c39b47d7854e1b04309851b00863eda106c0fb11360d9c4188833054e07ec36082e1041a17f42968fb70fae121613f8b2c841b1b0407d861301f6226c1b38831106623a415381fb0dba1b04170820d0c4e09fc8918fb719c20f740968fb11dde1214acc8ea2841b22cc5968b4b0bc204b40fb8031005e083409d8ee691d30a9c36082e11642324c158827f025a566477748338dba2a445308d692246150c55143678f2e226c0fd80fb0d561b0c41f880d0d820b8441882a717f229eca5683671066184c4d1828311d22edc4dcc5e100de007c03c8dc893471b0417088a711c71784017801f125520ce28d85fd1f6e0a0c57243678d8220cc2fe852d1f6e1f5c1b3483397a6238c572812d0bc20a0c6258eee9063079c0fd479783f61e460f3809e86cf0a0c56f42b580de37520fdc0fb15d220c40fd86ab0d86210c3c588390dba0ad468f862106ce2a3449989a2856b1aac36188390f922f144ef41fb90622ba40fd80fb056a1aac36188430f16347c55c836785160e3c51f42b58d561b0c41f880d056a2fb453a94ad17d50ad636082e1056a2f445a795b8856b3bfc30a41fb8d820b8407d82b501661b7441890311ec6185430683e107ae0f741da85d91b423d847ae8f5b00d20cec19987970f220d941b383fb08fe07ea348c2ef089102ce4f68f630c2a18341f083dd07ae17646d08f611eb63d74059916906750ad607d86c10c2a027c36080fb07d61a4441982e110620ad42af91f7117a0da4444c1df1ce90ad636082e11d860ad46318c7908a6340a15ac6ab0d8620e43e482b505611a4641980fb013e1aac36188410fee414455a8aa90392309c54080f98abe029c0f2953d117a03e40ef869082c701049ae819881f71b0417080fb1372079c0b183638c6a3a245d841639df60d8c07d89b903ce35f40b188878d561b0c421878b10821ccc36082e1037e44c459f8b01223a400a0b1c2ef0cd21aac36188430f1621043fb883913da4db418f8f3914b2221c44481629e731b7434f86272be62ac26bec9b91df60d8c36082e101f6079c35586c310861e2c4cd89a7147201bc0e48d7c9df703ec4dc81e71df6) (ReplayFast.packedGroup 6 0xb841bf85e102ff0e7c1f140fb80c603ea0bcc0370a16018c5e5411189da2bea031c0550d561b7401b84ed0d8213fc28985110222018c0bc855502fe07fcb028aef07d60d84441912482ff00dc02a84ff0a261444088806302f21aac36288430f1620e4360869f02fe2bcc17683eb13de06fcafb88f317fa136c60c417f806e015427f85130a22044403181790d561b14421878b10761b74276869f2c060ddc931810108ea181c44d8adb02fe189c8928187037e151c4798cc6830f21c4245417f8dba2c9c4d98b2d0a8e0e4a0bcc6ab0d8a20e436e84ed0d3e05e40ff950302fe2bd460082ed013e57dc4f9417f86ee581449d853f030e0bbc17689b682f31b7459482ed0c4e027c892812982f22872031c111006e144428984ff00aa1aac36e80630aaa04a4b028bb682531aac360869f15be2eb45e6860717aa1b1441d83eb13b2151c3f740638dba2b8403186270a7e15748169124822300dc28980550d561b74360869f0d8a20e43ff83eb022204a4489835123ce31140bf81dd1e4256e20bfcc4523664d04509881482530444360803707d61aac09486c510861e2c41c84ff00aa2b6ca78869f1656287c0df95f711e6316426d8cd682231b0401b83eb0d5604a436288390a22144c27f80550d3e04440bf81dd15ed05fe36e91b3268205fc6228c691d3105fe35586c510721b7495783511fe614fc0d2818705de26da088c6dd006e2ca40888a1d034a05e62a38cc0825300dc288851309fe015435584ed0d821a7c36288390ffe04a41f585dd12260d448f38bee82532ebc5e791b3217e2ee481695f713b901e61af812880ab079c01b80550a1601e202ac1e702fe15540f786ab00aa1b1441c87ff02fe1a7c0bc82ef2bee07cc48991b306a2479c63c41f3806e13fca788cd882f31aac36288390ffe00dc0bf84ff02f21b740f981fb122646cc1a8941323ce087a0fdcc1f143d07ce35586c510721ffc0bf817903e61ba401b84ff02f21aac9978a1e80ab079c0bf855500aa07be6b895b880ab1aac0bc803709fe05fc02a86c510721ffc34f81fb2bee07bc48991b306a2479c5dd41ef806e13fc3558bd10c4607ba0fdc6c510721ffc37481ef03e7244c1a891e7203107be9978bd080ab276402a89de82ff00dc0bf81bd8a1653fa0bfc0370a22144c27f817903ce30ac35586dd02fe06f48d99417030e14fc63494831fe506f660f8ccc82ff1ba49978f0282f71894997417983ce02ca07dc77d006d02ce01b850b0d820fac03cd4f1195d01b62858bca80c72f3cb028bae80ab24749574037806e2e8c35586c310861e2c01b86c105c2018c03689e300aa01e417a80b3176200dc35586c310861e2c031806d13c6015403c82f50d820b8405980fb06c61d8a07dc0fb00c601b402a80370d561b0c421878b13c601e417a80b305ee0be442087330d820b84519870722620c7c7b188b1137a0ccc44340fb80c601b402a80370d561b0c421878b13c601e417a80b310721d1436082e114be26940df88f305620b9c55e810b02ba0d8c96b8aaa81671b0417082b105ca013c7164079852a0c644d2827f137901b602a80630d5600dc36082e105620794085806d024203fc17382f5052a28543638a2880db1b04170803700c60154158810b03ca077c0f38bdf2a7e1aac36188410e6601b42078079201e56e203cc6ab0d86210c3c588410e661b0451980b3068a056c79f8211056e0c72036c10b045218e47448a3302b63d8c3b98f3e80c71b0417080632a0a01b402a86ab0d86210c3c58037013e2f7c158909700f2042c8a382a701f60bb40bd817904fe4c5a0bdca8f0d8e2a8207dcb1f0d8e2cca036c0630d5600dc36082e12a0a03ec0364179a9f252cc18c40fb839e0ac408586c719dd01b60e78ca880c7079c01b80550d820b8407d8063113605e465c806d02f618a468d417b806e03ec695406d9582346c35580a70c7e01b40bd80a70c7e54fc0ef8e75202e56e20bdc6ab0d86210c3c588390ffe256c68489590516318c89c8319109e10ac17b88bd2b8e0d443c088e10cb105e635586c310761a7c76281fb0d561b0c41c8cb91092320a031c0f90d820b8401b86ab0d8603ec374950500aa1bac421878b107e1d740bc8ab312da25ac6398ca912de345c1458c63056206f422a844703be042c031840d043248e419881ef03e601a423790f682f31bac37486ab0d8620e43ff86c105c205e4158810b0b8a1a3c91c4179806e1aac361883902f21ba402a88430f1620dc3e9883f0eba1ffc36082e1125a24bc65a8c4d056207941458c6303be018c0de9025109e084c10c8455088e113c2e485c5066232c40f781f300d21a3c498841b0be2130464840fb806e18e46e1889b01f6346c3178c83014e05fc6858d8f08d633ea07dc89b01f600dc6e186390cd20154355817b014e05fc0368d0a82ff00dc65c417b8d561b0c41d869f02f605fc0fdcc7310b633ba0bfc6ab0d86210c3c588410fee20e40bc884918d6246c48c81c9257621d42a4831f0b320be417b842926a20a220bdc69f189a216c64d4179951e212454140fb8d820b8401b86ab0d8620e43ff86e90dd6226c158810b197203ec36385c519dd03ee41c87c9006e1a3c2448cb880f318d4416406d8b261a346c7405597ea00de01b805500f205fc36488430f1601b453780fb04fe0e3c4e940fb9352)) (q (ReplayFast.packedGroup 6 0x1cd42974333a9ae0cca184c29f03ce055c30a86fb0d661b6c1c9910b053e079c20c95b9032e0c246054823913e0baa3fdc57d0ec501ae0358db48faf3f944af8dd48fa33e441df8f9486470c8c4c347a1809e36623b1c5851fed1cd616f86fb065d1b1e0fb816c8a6b0a6c190822705c90e26893928906590c1e028838882af16040ab86ff0ec60cb4363873505be14b46c883231af10c1637f832d03ce184418286ff065a0c1c9b1865b0bd214d481d80f10ee708fc17547638e6a0b7c363912902ae0a7c6c8852d1af204ec08290eb0bf2173435f869c8e6b1b1c20d8d6c8d8f055c157841b111e398430286ad8a5a080a34bc04f20f61a743b585b703d5111e2238f608be317542f8406b9b72355c6e08dbd1b7636046d9822d00d51a460fb8c048c9b0bc452445f1a63a0e220abc58102ad1746017801f0241055e32681570d8214b46c885f105b217447b7464d82ae56e40f381e90baa17c415786c10c2616d40f186c11b22184c296864d04b617bc2ee869d020a35e2326c6c11b221b2441c869f15fa2bda2f8c1570d8214b420d82028bc308f4a6a45dd8bde476483f84048b0b308c8528c2a857b0af448b45499ab635841db8d5c89070f141dd8f108613055c0a5861506120f3e2aa83c78e02538a1e0c85d090623346e9439389420ac2184c3090667143c27e8cd285030a046e983bd1ba10a061e0828086130ccc2c0852f061218541c982af03c10e4e8118df71be50cce29785811bee3752184cd0d14962b0c0e0806f1b59052e16f86fb061213b486686db20421acc158865d26ba0ccc61f8eaf1bb2052c782433385624d7430781e70baa096c1d880d1079d0c2637d82df06660c2436d86b30cba3fe41bdceaf187d0c261bd82df0726197461f8eaf183a14f416f86fb0612408478282b1060e0c1424f92670a920f1c1e745498b0a3fec1d8845d89723fa21e7c0bf26510dee291837a86671bec16f83330db61a6434b83cf20c90cce16f833307271acca9f82b105220e4a136c26d1a1d0d9e0f3860e86670b7c158849f24ce174c307430985be1adc184830b258a2ffa148c5bb0b7a05864a482b082af42e40b083670a5a055c60d89f91826043c14882d90ba22db409682af1cfd0a4660989f9021e14b475882912c5a03fca1142919836408422e8b6c82af05841b3852d02ae0a4416c8615197e17446718333025a15222e8cd830b41152656390b726ba39fc0878a4e8667008c199429182c20d9c148861486672744536833316ed0ad654283e71549055e0b083670a5a292c66f8cbb021e4cc43e88735056a0b640ab42b59976292c0878eb115864d7415a4157974a2b0c096806f02ad13066058ddf18650dfe0968b9e86cf1c0416f82b1009e048407f8ead065d0cce037833282c31dc41b382d905be15242ee81610ba21304527837f158d17763b88c1b13f2304c6148b6d03824cc40879430898328dc55784c12662043c03787d10e6a055a0b0c161143232940e08ca5192a2df4549845729e917466698a2106fe2a6a2a4c771158630f46868a4b19be32ec03781c1021e50d499843678a920d9c620854906ce14a43b88ff108ae34421b3c7710a521bec36d86b3056219741b38eaf1ff1152669787710a521bec36d86b305620d9c61f44c1825a2e4a226c44d190909b61368cfc89074e441db8dce88df021c0468418888f0f147ad441b8562013c835440d8bea0b521eec58104050cce2a8844f06650f3e2ea858125710f1e123832e8727125434e429183ce2ec20d5c6290d460bc43f781ab05210dfe22b81c100de043ca9d87fb02b50dee16f86fb0db61acc34c855524c6174437a4367809e048401783af1fca4d743078dd50baa24fa1b1c5ad20710cce1ab810f079e1e84247431f993a151c50b41e1ac0e0dec2ad863b2a861084025800303c202a405f83f9213d0be64d8855316050b7627f8b2e858713fc66c4297852e154c2a289b4852f26bc2a38b06851f27a42a88bca851326842a38a9e849714442858bc283fb0d440fe423b96fe15444e94233a682136c417421f810e4ba2106c9550e16042c12541fba95a2f820fcc6ad052e00ca0f9cce50a8e28c20f7d5a507c5061e36e864c82f30894059c2eb14160362031ced103be3d1a02ac37b0e3d00de02a80370a1632e403180370a22144c02a8d0b1876244c1a8855523663bfcb028c831a46501468d4063806e13fc66e805580aa00dc2858b7f016600dc288851309fe0154276806302f2061c0f785552c0a2dba0f7c1ff0dba27345b589c916e60bbc1bb86251e4e44943538b90830f144c27f86dd13962da41778b810a8e181c5c386211e6105e65af8b5b16c203ee2aa960480c702cc01b85110a2613fc02a84ed16c603ec0318b6f12260d4434f91b31dfe53bc36292af1072273c4f58b7480c71b745c789cd16d6018c31182ef0a7e120c89283510d4e3c9c5c840fb89fe272c07d8547170103ee1778b850c461b7479840b3806e142c44d805516fd018e5c78b8316d6188c74f8ff305ba2e4202ac06300aa00dc28580b302f203ec592862703f21b7435591250d8a210c3c5828f1ed632f207dc6ab0d8a210c3c5850b0a222c6c50781bf22622a2a059c0370a16144c0318c1502f200dc02a80630a161aac04f8559016603ec59286270dba0bb489284ed0d824b3c31d83732aa6) (q (ReplayFast.packedGroup 6 0x1e442e991d10b9a17540f382d922160abc13c853509da58a4269930f28d6052c53e89fb0d2242cc6048c13186e2bfa348c839107e1da43ae821311361a4443ec2f10122536a269c5cd2c5213b42ea82790a6211cc34e86a509a6052c53e887d0426221c4fa81f7138d226e57c81f71591221e0f380e309da14fc6058b010c660bc4a438c4090fb1d7c42186c3188114d600882df00aa54fc24181e303d21e4430985350b4216f62bd8579097914d615780550906175492180110ba615848e8448380220b6486f82af064a0b7c02a86110c2a0a7c33c8677244e43ac2418e3b09b614c4280887d0d364fc426c8d788907185414f90eb0cee184435c90df266a120c42e85f70b7a14d2241d24310fa1a6c24193f090fb1ae434e85e524290ad615a8abe90bb1794b1444f18d72048413a8d9901fa179427544838ac213542d043058d72422c3a040b1867a4212008c0b100220b7c02a953f03d2078c3c886130dfe0abc01185d511ba174c0f3832d1bda09dc766937d0152106492d9409238e138a058c2df0c2a004426d86ff1c7614c431b86f50c2201541968ded0e7617ac035cecd08f643bc271401180aa54fc42e81e903c6079c058879105b20c14380832d21c20abc16f85d50ba6184c84a94e101e237b4278950908820bac8a3814b14fa120c008806b0d231a445b2485d80aa54fc16f86110c2a21740ef81e50c7237b42f1839290bb01541828701065a54fc8759429212a03c42c680cf0af2431a418c1e90faf078c3c8c5b507251cee37985e91bd90c16a9f82df00aa0c140f481e30b9a1cec1c986130dfe158498f473b860a07a42ea81e3055e54fc02a8003089701dc9214305855e0b7c30a86ff065a112c2988501060a43ac8778d788897015416f86110d7254fc22584599ce646540ce444b80aa0b7c15784730956184435c807709521a7402995ba87274f2c495803282970e4c225814302961162225c4f50282112a203c4070022050c39d444b889635da39dcec91d7e3af2241c4830286053476a82111dad120e2418e8d04223a2a241cd6b028e084473844599d220eec749414b829a051c73c83bb1cf501562c0814b00aa116416f9235055609a42ac86fb09061bd4123885c88b3052c02a87910fae14a202ac791029614b422c80550e7511660a587910a5a047429791ed0e02157439d81e703d2116405647918f220b7c37d90cd106121c62be85851bea3c740a18ece8f231cec0a5885f0f211cee2418614892f30f460484531851120e24184970e761814241814b092e1cec3eb8857a64e0e0a3ebc2df2a091cee0a5852d0a5e5244a8d8dc3266919ce2ae855f0705125e24186ff0296125ca8d8673023a215c25346738296546c24186ff23760e0a24bc483029615742af951b0705120e0a584970ce6120c39d82df0bfe541493d93c90a511cee83c814b0a5a14bc988811d1a6237e443f91ed1b261cec1d544838ce61bfc24b814b0fae0b7ca8284830a511f5e37f814b0a5a546c988811d2b9621fc34c869b1b261bd48bc85dc8ce71bfc24b814b0976217c04f4497829615742ac8529092e546c0a54497892e0ac424b814b0ab2157c2ae86ff02260464195832f111e09a41518677186207ac23e802920f60fdc33985ef075d19ce2be825b088a16148e393a4892f0abc0a583230aba15640abc7711af1052e2c087d70dfe052ca9f82df02ae0abc339849709da0ccc2aa8ec1095a215e23a8053106738ec1c3467383c617540f48832892f052c3eb86ff05be055c33984970976055c3eb867329224cd224bc6110ab6125c43893348ce7055c0a582af05be1f5c37f82d910fa12ac25686f50dfe19cc0e983888ce719cc297869b0d3218442ee8857087e169243ec14b055e055c16f85550a5e0b642548477027614bc6bc48718bd24d8a3ebc14b0fae0b7c0f186148faf052c3eb82df1cd5217622c82a89067103c6d147d782960abca9f82df02ae18540f483cf081e14bc254414b8b02052a3e8d535059d0a0614087d68d2b05f430845dd8ce6588a24dc7d11b6d0c266f187d882970c240a5870102ae1554241c32f0cf247f21c9cf0909060e4a184c1570bba54fc419830902ae177402982b103d6126c0eb90648bbb055c0a5869524c61a6438086db0aaa17723b1c5870b3d1a560ab814b0aaa0f1c6b245dd878e18521c9c6951b11052e1c985dd0baa052c2fc876290634084101476382ae14bc158811706661d8c1d880cf0272080a3b1c57d04b61d8a32bc053070d17761c98611061230c40ab814b0dfe38ec15883f7023e45e40f58e2d065e075c01482a30cf219dc913849920f617bcaab89248727052c2ff86ff0612055c1c986db0c0a30c426f82b1075e047c1c380b11c5a41d41fb825b0b0a17721c9c14b0612055c36683930c0a07ac08f82b08bbb177433b87348bbb25c47ef8c06872741ec24a82b08297052c30983930bba175441843338666195a419c1e306de05822eec39302ae20bc158811f0c2a078c08b85dd04b6195c3fd43938a5e052e0a5815686130c240f3888f0c1d0c260ab83090726223c0f281df011a058419f840f24c6148c43543938612055c1c9829f10650e4e0ab81df03ca02340b0833f081e0e4c00b84a49067077c0f2808d081e0a440f390648613223c18482ab06120e4c0f388318c2a20be37d900c8727) (ReplayFast.packedGroup 6 0xb3e939942325aa0b3a4d9c30324e6372c3e842cfa7b20b3a4d8c7010aaa16942d48515196d26a62be8ff71fca3fc46ea83bf0b09219e2898866934b1a0c80e49a1952a268465949a38a36217a48dc91b15ad26865bf8cbd123632e22cec9d316fe1674285868505f522ce4599124933732cc6578fe71649087e04591f70de6087a498c93114c52666876895e90b31aa442c49058bca24124cbc553099516fe014802b0b7d262e03a90910499261e876961c839b43fc0e6497185de3c92498cf7f17ee3dfc498496f850608d24b6c62d12112026404891692d7524c113903a903f0bac505881e92bf41ec8ef495da622047443f837906d621ba156c04b0559256e627801092b319141f3904292975054640493f87ce376a499cc7b0c5e344a498c28315d524be3158629177524b64968a2d0a8a281a496c5530a8e319248ec1c110821fdc613491b9c525104a564919876a0042488c1df02c12426141884e83e73f640f94901823e22ba474d2c30c464c6220fc845083d1636a10877881931634064467f87ce19fa471d39b275523766b58e8d1b3e050c76b48d7815203b429a48cd8b56487a3e8c7d105cd22ee31889ae8d23045c08f803321da1a4244fc1c9113d22ce34284ca863f0c7c2a885431455229645285510a8e2c620f7c1ef082d229e2299616914b26c42a189b4913f06fc4db489b839206fc51b4535a6fa401227ac53509ea2baa2ded493044e036227ac5350b79071627a8901078a0712448c637111f0dc4ac64227819a089c505488786be44241f647918d8a20e43c891248faf451c92f87a1836e0b9a3c8d4690c522d5a39dcd41102906d6a6381b524bd1cde2a7945a8e2f0dac4a4430789420c1a387cce3025a2ea214dc29b16aa18a45a343078ba20c1a34bc11f09cd1a4608f8d8c8ce718a431889be89a736842698f5a8c6703449f645f1997a4e2465c42a38546341a2dec2ef138116ee2de862f0c622c0a2c6c58d0b7632b22decb1d0c6631222ddc35706ba31da2c6c35906ba314224bd023092d14d617882ed13cd13c61cf84ea89cf103c80744d387763d72265c6a10e1d111e2238da08987451c8ac82e6897b0ecc1f144838f5a3fea237d13519e510362858c42879b191468a42a9855218b4315862916150aa61548b450c6631d2154c62f0c622c42151ccf50aca336a14dc62d0c623472078cd1119fe159467140d389fe144462b409b89ca0f5c2754071a9de1b1202ad1d909cd00462c08010802f131c16a4011802e0154038801105563a9412393030556120c91a826910be0aa407693c923da3c4c26184cb0d2d01c60088071111e079ca9f801700aa01c40088889005e007c23c87370c1d01c604f8017802e1c04008832f002e026c069805500220a7c0388bb081a7026c14f801700aa00440388e608137026c00882b080e31c04038409b809e54fc00b801100aa026c3eb90e70c25026e873861480e31454ae0401780e2004400b888f00aa181404d401780e2005c02a953f08a21ad48d040178c1e004402a80710d6a1bec86c80170bf6034c158839b079a0794237839309e216ec83b8ea10e69034e2fd809b8df64364730407181a6026c0f381df002e015435e95a12252004407891ab08de09d4038841b0e7901c635e806b00e1026e02a80d32b4244a400b80110d7a026c239811720f61a5cb0381ea81a7004414d86ff065e004415882a305360a7c00b80d301e25274027925b0be21062151c01105620a6c008829f2a7e015435c80f105450a6e309953f00220ac402a804f0fae1852069c01105361bfc197801105620044078829b2a7e015437f8531065606ec06984bc8547398422886970d3a03f42988c8e853754fc309805501e20044158804f079a1ae413a85310e8103c600b80f10ab615cc30940f18ab615cc0788054849318fc982406b9b32106c2064017802e004439a80550df64364158804f024203fc756401780d6184c00882b1002e01ac02a82490b6a013c0f181e725c60e4a124c06b0c2903c638b8614802f0044158806b0c26015435c801700d618542da87a0802f01ac078801100aa11cc30a85d5002e12aa078c117023e0154035953f115e184a04dc531083639846478d9880e314c44a5406b80d6026c2b08070813701ac008809b0562034e06780d91d59026e00882b100d6004414f829b054654fc069908f0406127c038c679244d01ae37f832f002301ac008855f0ae654fc16f805501e201ac008855f0ae6026a035c05505be54fc008806b2a3603c2035c06b002201c4339838323a20474124407185be0154a9f801100d601c430a84838b7a4f22038c06b05b20b7c02a8011064a14c42808615055e0a6c33c80712a5501ae008806b2a3654fc16f805501e307a40f187910c2501ae035809b85be1852035c01100d619cc37f84bb266901ae16f8615002201ac16f8055064a14c446b87010ab2169426184cb0af2370c008953f05be01542c692ab01e2059c04d87370c210c96239889080d70b7c30a86ff065a0b7c30a86110022217c03585eb26c6027a035c2df0c2a1bfc30880550022217c04f84bb26c601ac39d401381ee004a008c011064a54fc16f82d900aa0abc885848303d2078c2ea87910c26134c71d8023083214c4280925b04b635e48a38d7513f5134e00882df00aa54fc24181e303d2)))) (q (q (ReplayFast.packedGroup 6 0xc8c2c24a2180220b8436a95c11495230e6c1859e9183096c460859e90e306d42d0477181a2455a368d53f00220b845108a350dee0abc51b93270da2305c2ae9335095a148c46146d1946e28d4510801105c21dc43688a510a511dc651a801105c228dc9938a21070616045128a3500220b8451b8a2106460abc2c086cf14a21dc44384a519b8643ac618847d12bd28de00882e10db200441708a351442292c26f8a37055e292c00882e1064616047658a250b0b16042c24a4b86460abc2c080110a1128de73991950d9e06724e2cc33138a302a51aca210c1d28ae37c90468b0b15f42c24a2985ca09a47414a278d421a8c54645858b0a1e4473793a09443004417086d9144200440f382e1144e1be404f4a2783ce3c3c04f4a2584b61b3c12e4a2183ce00440f182e10d9e17344b5869c922b103c25445099af22eac7378509037e245250fce951b56050c7704a179e1607040df8bae890719742be80f1090510ce7c884331f3116de158804f03c616dc2dc4a15942a09fc8624a1594b60a1455a4795976a30244fc8aff04fe1e52509c6b70562078c1334a118d6e27da507d2d52a220b924deceb71d66001485e8eb48b6f1a6c2db86bd137a00ca105c133141a3da41054a0d8d7a552a504d0f52a5a161a500c555136924ce65b8932930b18b49708ce89203045c48049578d762612167c2cf0d76255a4fbc9f70562077c13349f7a1d627cea90882b258a0b4c066813893d70ac408c811322f25482133c2672a2224f649e952084cf0b4c168826700c1279e9d891728597131c16549b398fe1af44d949c9a3320e1c25449b1889e4ce224bcc8906be32fa226c4971a1a113461e499b8ab6105a4c2d43b01fa5482499d10d1add12f605f84bc921341f4032410988f60422045c08b010e0932112c22505c9040635d962d08360404adb943a87a31af40ef82b10ba2106c1e888d790560b5246ac0cd019e199a425c5c10b8e17242d68629126519560e380368b3b157c0519374896f157c051936e85f7059c17541c780221b0403d84b70dfe071c2ac895b13463a5c7e186c310721ffc3e484db122e0bea0e3c4b700f627240e344b780f61674425807b0d8219542ce85c11d8a256c36484b7107216bc3e482fb99720bec641459d8caa16740f281df002201ec0e395052622157408e840f00064c541a88e9725621b1441c87ff11aa3f6a0e3c1bd0caa1b2441c87ff122e071a46ac62f190d167632a807b0b8216742ac880d8c8247f23c8cf6f0405195603d80f900f6167438083548c9b0dc443d45f787ae17da2cec09f00f510d63ff89171971071e4d88c8282f718c4265407b806e01ec008817b0d0e1aac74b89d3236608ec5bf81c71d021b2441c87c92c11071e74b87011aa105ee36288390ffe245c0e3807b02f618fc00884350ab60dc48d9955310fe042c6858a4917462e6466e4435949232e49d38cfa838f01ec8c1817b82f610d460f81c6886b1a1434186ab15ae2e544e989e70c62153426541c782f6071c3268435070b2f6445941c7838e524403d41c78d8205ec36288390f920e142ce88d50dd2279c41b87d30b82207cad781c705e228e452689a7145e413ca1f89092a4a16ac52186432bd6288a2cec8d50dd200443608601038e0bc4a1f8a42870b05ec1c2843507b244945128a1b116e329a21ac6e10dce1e421c2c6c510721f243ff817b00221b042e08a0d0c02266c0e383098c6222ca0e3d58f1386384459b417b802201ec380817b0dba188c1548c1f0d0e1aac4e989e7038e2dfa154c55713690a2602588d682f7004403d87010aae2d4c52494af0c620bc41ec956b136a32e2070c2890a9a522a03dc0370b8205ec03d86e9130901ee2e0830913d618a431185c100220c4c154822902f62a1c5bc852b0d5618043628c7d107e07dc2d6875d101a177c10982151c16095c07084350caa01ec14942a98b8205ec18482a913ae27ca154c5c102f616744f483850b820aa418489ea8b3b05ec184859d13e73a144f5459d8dd250fc2ce417b82f600da4f7cbf105de290a4f5d4791165273657388b2923b0bc4265417b861205ec4e689eb0d0a16bc3628d2b123a29224e6cb95139a342a4f5c62f0a2212da48ec511123919363268b5282f705ec4f4c601002105ee317943f29de05ec691498596f21aac82785af19050c261848b790d56307c641459d961a0bc4500438594120bc458a4309806e167435580110c5e0e1436285af10721ffc2e4835f0612077c0f28cb9130a139a46aca1b05e22c922cec0110612077c0f288d509ce1672495c02f1255279e4e982f115ad279676f94e4934b0bbc4fd48cd922623349b0448d86be12323c2c69f0f061e144d2881493c702449a149e18aa622ca17cc2f90a9e15444d749df805e354a4c0c1b71301273e10889ce815711d405545ed8d7617b24eec2ef208924ae015892a93b302ec6ee47f58aa21fd229dc5470a75039e073952693a30a7c5c549819302565a436cafb10d9273e21390ac86a7153c1a949cd8b5e51fa4e5c2830f2926c66858317197114ae3178629190d026e04d852a91670f6445942fb8a9e0d7ca2c82fa815f26c405749c98dfe230a4e2c35f06b230524e0c3a50a361e8a42cc563025a11a442c49bf8a1616ea4dec1330e7926e606e8f36936f050c76e496989fe25a24dac5210b51) (q (ReplayFast.packedGroup 6 0x36dc7ca84290792035405f864b0f6e3e3c11687c108be0fec9bc422d879202ec3cc909b1c1e12bc773814d14bd01466db8f3f034601fc7ca84290792035405d800922221ef43cc815308be05347cb83fb1d360e6402884a1067e44fa026c07f00ba3e541e482570cd6039c79f400d80023e4402e8f9907923e540768f871e7e00347c98085009a3e6c12b866b01cd01367c983371e7e03b47c380eb1b6e01747ca8f990792190c116804d1f1d08b601c842507fa1f043df81070f261eac1288462809b3e4c0428f3f034603b47c380eb1b6e01747ca83c9009a3e041288853045a039a026c04d047e38ba116c5d90cd25462006cf9508520f2406a80bf001a117c1fd83f4801b3cfc075805d1f2a10a41e480d50f821ef43cc822d0012420c00687311e5a0e542579534845b03b47c380eb1b6e3e5405f82571f3608b41f98331108e1764118422d81da3e1c1288f8104ae3e6c050827080033e64000822d211a3e4a216c16f1e5908b67ca8429017610b43df87ab0e3608b47c380ed01de38fc79f8db707fe23e474d81530e623e5c2688060845b3e5412a825704a23e347cd8f81045a379c299846585c63cb2231c81d10120d92216c3c91f2a035422f83ff07fa38fc7c780ed1f0e095c21640019f2a3e6421480011c7e03ac0768f8708c636dc02b8f3f1f2a10a406a87bd2106054c3988f2d238a3e5a231c3c91f2a035423290530cd23e6c2f5951880033e547cc84290792035403f80011dce01640d6849a8003000479f442d885a3e6a116c42d1f1d000603f8f951f3210a41e480bd08c612bc2c8800900ae00046db80ef1f0e1fe47c989b9045208b49088f808ff3015c6db83db20f116461e48f9501aa02fc3de845f08060ffc7c78f9323ea41e47cb83d502a636da231cf99034601fc7ca842907920354231849b8ff21ef4535845e88c70f2402b8db707b623c447b84d10b410f267ca80bf076a126c7cb83c907860ef46db8f8f1f2203bc075833d085a3e1c71f8f3f07563e6c335859104ae29b47cc81a310aa118c26c80591dcd29b67ca849b1f2e0ef47c883c31f1e0ed479f91a502923b9a533ca671d35118e7ca842900fe03542318a6b87f60ffc1f88f928937126c05f8a6b1f1e47d4268911b0e6129ae7ca83c5223636da24dc3b51f2a126c7c883b72a6e3e3a534c33f22fd299e0b5816f14c703647964a6180c23b9a266c731029a13346d78e9a873336dc79f8731029a3a6c03084af09a20e647c84a5f80c23a6a52ecf3f1b6e1cc40a687531d35296e0b482e6918b0a0c46245c38c06004215dc2bb0b85296635b82db267e27da143c3c9050d229e31588a694a718b49519277209529462ae811d10fd292e0b387732a79088e111824c896f18fc25b8c52946f268c0084327860649cc16c85e1064d1e3616d86b700221c5430189f68e2b1c54008445d9ff6117478244b19fa63f2c2588fd08d5f18843158c0688031abc5d44357993e31941ab8c20866b0cd4200835b0f1a0252327c1c10a9a16621f7c64f07dd0e668d783991fc2176c7c742cf86060b641674a359cca2d22512c011006d28563168ce88e13430438481292a0926f616d8128919328545f68a7505062b8a44ec6c50d4e30d229ec1bd21250b1e62e8c7d16f22274543419180220b82022ca4b032214f4022911b20da289405b80bb058e232434d805f0772075417248c980ea011483681910a7a292c88d8a25058e02dc51b9007119216041ed8a51095e04cc34e8de10b9a30c411489bd029e28d47334a519496446c29e83231449292e157853c946f40040a78eb691933ff40a78eb287a71bbc1e941918a7a0abc29e819105c200441f08a25228e0b9a29ed11b00ea3f440a78eab0a7a4d720c8c581032201d488d853d87b6401c7e88e5b1f9e3f244648fca83231b6416d853d00ea0abc0c84a01a10e138a0c8ca25228e064229ec0750a7a1be4022858120da149ca5380bb1402168486682af144a360c09b84af0d6a182426e898721d608a44de814f1e2928d685e8ffe8a7b14f4ace4a25944a05040a48eb8944b39dc0a78f068277134409d4a21aa7e05f250ed44b22c925f66eb85331b2d24762d68631123911be2378cd889ab027ca8d897c880b0eb42f7885509aa10124bece2d009e012c8f6458d8c5216323eec5af20821f744008f2892c30bc44c248c18d4651121c8c3770e3d0e06239836f07020e42428c52103b11a5623981ff0ab625f447691b318522584557935d00de004485f811717ce226c6d0869505c121361d286b90e81116600c84588f6f100c82f833a8ec7012c8cb81ea8eb717ac95b4425884a0ff442846d1827604f400d80bb20d916166bc8e6f0b0a36540a78d7e8b0b39bc6b18d66882b1054145828315b91056590827f178d055e0ab8ef31dea386c4648ef082af05247a98e351e9e23247a8412980220b8436885fb055e0044170812902ae157436a86d90dea046c43d847500a60e1c20a819882af004417086d10d664aa400882e10db21b5436885ff055e04a4191858102ae1604359855911824d9c2ac80110b0a18cc42687628b0b0b94120864106fa30ca094c01105c21b642c0801105c21b442ff82af0bf628845258585025204ec62f801b005e2722094cd791cde13f42878bcf199a04a46608cd1143a2a5c14586a10dbe18a43ad87b68b0b) (ReplayFast.packedGroup 6 0x1852012c50b0049015623c805487eb18ac33843f38c4a4fe21f7c62d242d0fb62a7888687ab145c79343d18a4e00421e4c50507da0d7c9fd42e986aa35cc61942c985a20b4c0e982c905d10e662ea871e802f005c8c9436d8d6e1be486682db0a3a0db209dc7c90fb604ea1cac62525ed0a669b592f107fa233a111c2990445067e1b891b30a420aa41e9819f2955010e0218ac4801f185400781e903c654fc15881910b9a0ee43099507081e14b419185810b09003e1578395001e075430a81e70b790e5600781d52a7e047473a83950732075416482cd2a3a184a166c9810fa10b2650782c9059a54741b6439983aa013c9ae953f0732283ca8e86ac873355b41dc86ac872b003c0ea953f009e39d408e935d00221f5c309892b0d59003e9ae83952a7e00441728a0b05d602cc07f811d10d60e641e48e8304ee18542288751001d0f26a9f8d330c290e66296806104050e56008886b054d0e2e7d2814086cf1b646e4435b8d6e4aa2003c0dd000d0d5e2869524869b16bc467433fa93e252219ac7f324d22382138d06900ea07ba061d51b01861734786860504e2181c008803703ce078c0f4953f0b7a425c1dc93d90a5a1422061c60501850a260a689b6843f291c51683e7140d030e303951b04e2030c10f8289066315549ce4289925a530400881e709ea53342d084ed05120cc464f8357021e13ea198d4cd09ea0cc45e48c1316462a4c13f81bf00de0e3c69a91528663533427a856e851324b44fc8a2d140e50dc50c42718c0e18d437e85f920c6279a061c1e7045a030c31a86fd141217e413888d50cf909c6874867c818708b406182890af615e42e685e104e228a2144c5790bf21bf431a82310cf9030e0f38607002218d437e95390bf2030c33e42718b72161a10fd51b0aae079c10f40c381860314333426599e23732116c6070021087e31b85d50bf20a2459d420d91362fea0d8c3a50d72404c28b958882ef018c0ef869682df142c708414f884202a49f9899a828307dc000413b88d60832083c6610bb655d43ce4101a3b2138206fcba7173e19145d140d58dee4b9204cd13d14510256419945280d737641088fba80cb1adc0f38ca700ca0254035809913ed01ae0f381e505621adc1cd858100ca03540ef83b906ce0f2c0358c152b3a134a04ac6030129035610f92f8813316040f281df05620404089821f079605f473a83b9068e303429489a8812b0194653865d0be22f2c0e48f6680cb1adc0ef81e70562329c37b85ff0c16433488d8a110736019497783d11cea47645e58c150392134a032c1df03ce19dc96982d105aa283416581b7106a1344a0685bf088a13da02ed5691bb101467d28000809b0c0c13240498c8a0a2c3f6403f80c204e408284a8807b1a9c2004035804e00b43bb400f806e1eb44988fba8013380c01e84031211000679f8001001236dc0078ee7028240d474d400f801236dc000911b1f2e053c40c8e9a8013019c0a681530e623a6c7cb80fd00123e6400784d1027604e4a9a8957019e3cb48c695a51f1e3e4c299842f1f29003e0338731007e1e8401f806702a63e5c00484331f32068c0a68e9b0e6203f406f805714ba04e435e84af098e51ac01a8e3f010e012438680871f2241ec6ff9193048a06747c08f871f1e4cf4007904c806b03f409c946b098e1af47968f9901be00d40b7804d011e3cb408c950500a20654015808d0abe3e4c19a85cd07163e3a028d07b0ed606741a68f8f066a3e4a026c0670836128428b933d13f500fe03381531f2e0024219814d1d361cc406f81b1002a38fc01f816b27b100fea9a84c7228e03f40338035095e1af40448f9120f6013c699819d23263e3c99e822911fa46ba007c799235d001e20194eb2339000679f80011b6e01440a98f96800302ec0758e3f1e7e00040b5817702de298c74d400181d638fc7ca800f1f1e100c0038f9100a23e5c79f80ef1f0e00041e4919d0e421f147048f9b02920f6c3ad84dd1dcd003e0038f91000202fc19e83d50809001e0758e3f00a23e5c0008f95007e3e3c0268f95084e3cfc0758e3f00a23e5c1e480bb207e1f043df87990e3623e474d800f000e0e5425784b514c1003e0758e3f001e3cfa01fcf3f01d638fc1e48f9501aa100c01e903f0f821efc3cc87930e3655ec032803f012a3b9c23f8e9b02d639f2028d11b00120002026c3fb07fe56f47c9400f81aa02ec47c8a670129002679f84cd1b6d00060048000801b0f5c26784c5119500267ca8f990b1e3cfa000cf9900023e440068e3f1e7e01fc02e8f9508520f2406a81a3001e002488887bd009a117c6db83fb07fe100c7c98f8f008e0f7c534400f801e3e5421481071b6e03bc7c3825504a23e347c080510f7e1eac38d80991f260cdc1ff835b08c902667ca80d5017a08b4908822905c610b404c422d87f6100c861833f1f1d01461e48f9501aa02fc02841079f2a10a41e480d5017e01343e0805188be0fec1ff84031f264de47c7404d80ce0f247ca80bb016e1e640a98731029a29747cb8e9b01fa018425786bd098e1f9c198876a801f01747ca8429079203547cd804d1f0e03bc79f8db7001e3e4c19b83ff08be041c3e087bf045a1eac1f7400f9f3601347c380ef1b6e3cfc02e83c91f2a02ec02882710eaa1ef43f2800f0e6205342578a5e84e301347c38f3f01de))) (q (ReplayFast.packedGroup 6 0x145c0ef8ee901160de41b5837706a246cc1da808908e62524019900f05624c54378823d0bb206c41d2881b0c0658448a381310ac6421c17085ab0b0647cc83683890c02108c0b681c7147e31bc681416d85c234842e388050f760ad410f888b112a35d40b6889702a605fc0b942b59a2234bc41e8c88847b077c045836b12924c5437886f3056211cc80785171dd20ddc1a891b301123e944af86b505c208f414f867d0c864df48f989d1043641cc1908335056a2afc15e8ab6866b071c55c43218642071c2b78a3f0a2235d2190cd271296348469c8335174108f6045836b06ee11cc4af86b50c1905fe11e832105c9022e28b808912263fcc77686f30de20f54045817f083a0b844888445873e0f8c8b895ad140105fe7f986f307aa022c77686f10a2e0abc488934b02fd0f5604483d50a2e1114139829f267511160448eed1fe61bc420e82e12122077c8d98eed1276366c28b83e307e20e7c0cb8161006e247a20ec2af1c450e1eaf18032858b1d644ea4289aa7e0ca4019408983ce022408086bd08e641ec28b899922ee04cca9f819c8203145c35e847312263bb4027907b0512257c1cf8101210e45c41f142898a2e11cc8bb881b250a04cc09a907f0b05045637f8c168113079c04484450c2102260f285cf070e02241578a0c81131af423980891c7a0e1c2e7813305ae18fc2ad8a0d0c7a04542c08445261e12ac24d8133004e18fc1fd85d90d7a0b14381959d0cd2107488580a1061e0ea432d844b0c9a116c1448f7b1e963ddc7b982610f5d116e6d88da91b4e367422d87ae85130a2446e464d9e7a3d0c7a08f491f161eba144c9cf0511112e7458e931d1a359c4e78e94822b04549384387811218fc2ad9305115d022623992850d7a079c2228387089612ac08b897b0111112e23992850d7a1bcc225811701131dac0448ead0115112e239928503ce0e1c22545cf8bce4d8224dc6bd0266042417182d6888b111424d85cf26c1111632693330a321af4a9f84448c9b126c28c86bd08e6128c876895f0c06014c4e4449b8a32532437890cc890351ac923442f844a027a208c5ad02f5103647481e7296d0e9e35c83a6808f12b402388a8867337947cf82111f7d0ca60ea93fd21310b761ed888c84e70b7c13942c7a28e104427142c38baa4aa2146cf9d1f46390c85e8fa084e7126c139911d0df620bc97290cb051a0044a9f8fa50c120b74163885f208e05dc1618e6d256620143e7832907162e244e9933116fd0ca654e92fb15290b1e37d80110c120a3413992e521960b1c55c8a6f153a2ac495987fd0fa6549455342c7905e432c7d28273058e05045ca42c78022182441790cb1f4a09cc16186fb0db620bc865828d04e6447434c92e5256620141c587f70f9e3e940088b89229a2dfc86e950520420b1c4e984f912510b7639a86fb25ca0ac48658d85235a4d2c10142c39736050455c428da19620bc1398ba71f4a05045624273905e09cc65986fb0022182430586db0562432c417953f0586217c146869924c60b740bb935906a257841948339172e28ec5a087b118e10ce642588070ede2aec63e8a43169a0a0c43e4329973a31ec52087b116950b7637d92e5219629fa161c82f1a0e1bec146882f25ca432c5cf9021025a13e4780428d8df620bc9728cda84e71bec41792e519b620bc88e80110c120a3413942a986be495c21742739a2a341c42f8a430aa209cc40287cf25f50a368a687cd10063454139c9171a4509c61398fdd0651044619c86af018630fa065c96509da1df4065855515f6079c0f181e90b7a129c92088f5081d032e161811101961df44b2896909da13fc4a380d380c6137408e8178819716bc36e80d305ba05ec06582dd12d21df44b285550cd2170417682710e020aa440640cb92ca16bc31180cb2402413a065c77d01964abc975860112d1032e2768f191216032c1ac886684e313fc5eb411189fe3372069c0d30222151427f8c5c81a7034c32682711c0e25a2088c11101a6380436288390ffe245c27f8cc4822309c4326811109fe330a138cc8b0a8a103414680d30a7e13b43608c8d1b2218ec1b985fd04e10a3697a80d3051a12042a18e01255d193627f8a230a8e332a069cbd929ae4f8c33384ed09fe33042a2864d01a5199e3608541199119865ec94c128ce4dcc31394e505e2192e51c8a230aca28ba31acd4920b518ae53e8c3f05062cd22eec5c32bb916fe28c8525137916de50984648b230bbc8a9838e8b0f11cc3a0457982ae3d547548ef683f72f8c5b081fb14e515be6808a310d8e2e3a286c89f0f2e26aa0a1cedb1b4a050c748450980a643b404a44dfa6222942266cb391a090c1635a90ed05b60e6ca4084df099a0c1430744fb85da18c43b4961525b513de350914889c314fc2d444dd8aaa3d1c78f44d385160fd2024c6210091133e31483591361019616d8064899b1a6423989bd0db512d629184b5150e154c4d384c78c121be42aa9311023a018c30586410de912d6436899e8937182c00841a7834e21ea246c2d91365119616d8a1088c70044228c6090f190bfe17f85b6888b11cc83d8690886715147724009876e002201ad53f1249006e00d8034885f153c246442da00e3db2213c94f12b510962ae895c87e715141f943ef85da0fba202c2b30ca9100e2a191ce835715440d544018bba) (q (ReplayFast.packedGroup 6 0x2212098c0f501ba0204042807f12a2221447382ef026224d42358160826326440a289670df203d444280dd11ce0bbc4a88081010a01fc2aa8131128a11c40b0c1bf0a75051607a888501ba051417788e6828b15344c880dd0102021403f895111ce48240e187430a7642c4233846b08e214e449a89450ac61ad404485190fae1392086c6a1268d03d64c880f5013e0434472810d181e051403f808302c20b8c7228dc50dae38cc70c81491c9d05861128167021a04942ce8c52821b0584086416d855e22220a2c0a7028a058637b8c1727c60204042807f12a2248c49a91fb0fbe1ee40b6840906be05820b6c62f02c3079c4bb410d93120204042896712a2248c086920b21821ecc9cc8934828b259c0538081010a01fc491810d218226244a889351a8a484c8fd410d8102021403f898912a225146a29213226d03d637c855901ea465c37c90550ab21e940868f2b07e2392437c807f01061a24a588e471c9a167c1db852711fe23aa086c24126cd03d606e945101ea043428e89bd056104362ac95b081eb5144086811d26ce1be42eb80f50705043608e93670c3e1564a288163021a05140c58161114205c40b68679054d05c60b8806f00fe15220b8c08500fe020c1f88e4b1abe372c1088e4082db021403f8e531cae35641dd83f11ca9058603f808301c623644558a7d11de23ac176827f2c1e23020a2c559032a1564a2893670df216a428e89bd0102020c0a282431e5d051604080851e69043637c8d7301eb0d544bb40f387a209ca06ec9910df60b7c2e1846304e225fc46981411141009e013802f122243aa06cc4810596235a058c0b11a4e0b6ca9986b70216013c06c86050dee182c23282c9219a142488d8171105613b416a946b09a2106c2d593270782182c6168c112072301206cc0b11a4e54cc02786b705b60c9ca9f80dd01b2077c50782d505a206dc07e8033033a21148ec8a590dde1bc407986f923d2119423c810d05d6262c0c5824d0ee203d2086c23f05c6065207ac3c1032e160c7dc8c0481e702c469380dd01b2038435b81df2a660b6c507898e81c3022423240d981ba02c46939533009e07ac716909927fe036435b82db13d6439c04f40dd8162349ca9986b705b654fc0f182ff04cd02c605880e101e6210c3c588390ed2037455d8b4d29f20bd4172821b169a13544108d2481e71b1436492eb09da42fc6f740e1aa7e038407986c50d92345497584ed05fe34cc4ef8def055e37c2079c8430f1603740588abb148650bc5a640e1864e03744dd8a43169a18c4459854719e903760708c7d01ba0384079832707b203d431789ef260e290a07ac68528fa27bc521862f132d03ce0f38d1481c30374521832713de2aec0f38d1501621a7c0df80e11072210c3c593bb1b16348c692862309b62f6440a40e1a07a1b2466d80891bdd037607c81e71a2a31f4317810d1966010426f8cdb25d60d4427f861a81630c9c5f8409781ba038432a80b1012e18c411485c1287e290c35d80f315ce0e12079c01121d60b64ad191b32a410386318822901ba01eca3c88b3091a2b9a06ec229013d02c605881c704521704ad08e2d24e502c611480b115ce1b0405882ed049603743818bdd1796371c6078bbe81bb02c406e86c910721ffc1768fe70c022fc206ec6c10a021b2405882ed176e20e49f1863126a22f2a058d3e30611025e0b5807b05e218c411485c11166151c2a68097002244a416c95a30162081c82740b1a7c614fc03d943f0d0a1b1441c87ff0b920d447f989571a0d025e1788631116615342a38097040e1b1204bc83910861e2c07089db09f644c2049c0930c5e025c05882f113c102c60498a390c5e152c4e640978126270c31785531399024e5a48ab91a062fbc51f81c304fe44c4598887c80b3142c27f8a8880770224020930f007615ec06c925e807714542d0401381120b8400980930082022c0448059012e128473984a3007602c406e86330eb206ec2b8928f118d03762d0857b14b502c6020808902d9025e02c80410112244c0b640598026024c020808b01120164619807b188101660458e370082022411484af1ec201647ae83bd217a3d8c1838f5a80b33d8406e807f00763d6c22391e507861c647b1956109a2132445f87591db23d947a68f5900b203ca01dc33d2901004e25780890116010498780b105c205b474780931c6e004c7ae80f51ebe0cdc01d82291ec203741ff80970e3a1e643f38581124d04be0168027005e058207ac08900824c3c058816d05c2024c0098f5d1c6e12bc23f94b11eb600247b04013811212bc11484d109920fc47af8ed91eca06b474780f500b238dc01d80131ec203743a683ff049e025c38e872f025e05143938c96828b0bdc5df40b18116490c0a280b102fe138a058c08b248639cc02084730112024c9878145016204da0bfc33d0cad02c606793790162451c0b682e10027389c7478f611eca38dc79180131ebd02c627180b109c905169878041011205fc0dc82e102da3a3c7b181451db105fe045930f08e6160c21f817f0f4618420bfc0890116490c73991c281270104044817f01261d6411f82e482ff0224a274041823a01042ae8192808304740458011008105ce4718a1e80830224045855d26660b848a38199008235b20b6c20d00f640c2098ce3d01164ef41a1408baa7e) (ReplayFast.packedGroup 6 0x56459b8aa7171a33d40fb805102fe2f740118cff00de308c4a987d702ea33cc0b88ca10b7e022c665812d1dd613e40698cec82eb05d40accb8d02fe008c67f806f1846182c0a04023804601bc61181590d4e33d40d88b37012e17f467941b182b21aac5c68e150d0e008c676806f1846079c0458cf319424f8c0b8850317ba1b248949323107105660ac81f483330794207415980de308c0d881e7166e2a9c0378c23050617f467a886319f5008e5538e01033233f40118bdd05161b1441c88430ed21e2c0ac81e7166e577c0ffd277104107d636288390ffe07fc6794023804605fc5c64023843e33cc0f4806f1846254c0f184e7194244a416c810b00460bfc9678713199506660618159843e33ca037caa7033233fc11a86c9107e1d741da801117ba01bc2428b3680df07d40cc83b500222f7410c8b8d154e33fc11a86c910821ccc41f875d00de081c51781bf052a056417a8123042a07b4af68610840f066467f8219171a07d467982071942022470a84df06a2085a10cc1f519e606642028cfe83eb2a9c0cc8cff046a1b2441f875d076a01bc00881e717ba54c459b4199876a00440cc81f503ce2cdc2ff814083eb08d41da8cf30d4207d467e862912322f740b88ca1043226f42df90c1044a28bc5ec959d19da0bbc6a393d084332a9c0378cf312322f740b88ca1046a0ed42c08dd50a461464676857d01ad07d62ff8199954e01bc0cc81f5076a183a0fac19919e62a9c67a8235076a07d45c681f700222f74028858102e204a465086b50db211ccabf8dbe83eb1bdc10c8b37033233cc1da80e105b60d6c866911b03ea328210cc19919e62a9c67a83b51fce201c3af821904fe08da0ccc3b5002218140f38198846f00445ee423589da0ed44a98bc10a26143c27e8ca119fe33b466586b51226089467985cb070108968738913261e1be42e0830482e305c4103c20719fd05c6553817108fe170411b8c2306ba08d41128a2f184601bc36c858110ae373a11bc60b02e108d60b88aa706ba089411a87cd1006171c2d685ff19e908d6276835d2b25089637b85ff219a33d45c685ad03ee171c403875f00de0852103c21f19da140c10386c8843f3804362820790721ffc0ffc91719f505c603e847f129a33f4314817119fe2a9c14581ff0dd64f8c804854f1c021b1494e884f1072210c21587ff0f16428c9dd911f04c6571c3e2878108be0d7491b87050cb107fe67e8aa7051605c467f8629040e319c0ff8a2f05de1e141c7420782e233fc18b835f040e085e9578cfa83ff05ac67e8aa7051605c467f86290a161b2462a8c63107220fc421835106ba1da4388878b117a21dc59b842b1686001c9a14171a98233f4553828b0c5205c40ff8a2e82e305c423f821727c61be41aa421799f64a840b8855f19f616bc67e8aa7051618a41768b3703ca292c51582bb19da201c0e4878b063a0bd42178c5283ff0bbc71c8783071d06ee08783ec82e3319ca2b8cfd0c5205c46118aa70516576c4138bc126a106660a08b3682e333f4553828b18ce0d7c75386030e5103d631681c32be603d20a0cbdd04520a9c67e814119da18b4553827f03923d340b88bd91a7e3504412417185da2a9c13f814119da51243c187ff0c5a05c465093e30d460616a60881482e304742df855d095a2bec1a885c919e50506553827f02822a9c13f82db171a05c467a804919f505c637c860318461b642fd8cf3099e241c63341418df22a9c873814119ea1acc30186db184601bc2c083668283332c2ec814114221adc304825d0696308a0a0cccb154e2e34096814102e23bba0bfcaa70566061467f85c302fe07dc67a418580222a9c15981c719e6079c59b8185033206c63038cfc83330a0c8998e28830b0acc0e38cf300222a9c0fb85fd19e905fe16f85c300a105c609e80cd2c9105866a5863482630904716412b9a022aa40fb8b8e80ef252c0618d28800754fc00181171c1a04aa001c37703d2078c0018077122904ae08b811f0e1a0ddc8f7812b0a2e4d84222848a8257181c2fe837723de0abc24140f58f0623ca06ec6a323510216176841081070c0c60140818a86294a02dc35f2abe209c269405780b6015c10b407d80fa260a03fc35109bd01f607a898301ba020403e8813102e20ec3f086c50d9225dc34386a7019625fc03f89232082254203fc4ed01ba17f40ff890d0a0e24d203ec0dd00fa021403f8083026218844bb861d0d0a1b1441c876907de04aa098c989026225fc2fc89768263021404185b30c3a25dc313812b83ce22e203ec0dd00fa1b1403e812b0d4a239c18195a105b20b22095c0dd1c52234a03ec8e700fa04ac4c486ff0262051693994232b4238b42f08dff048241ca098c0dd038e25da095c22d131101f6473807d01ba071c4bb81e7117220e43b4862d0262228203ec8390ed2239c03e822905b2051203ec8e710721ffc0b086291022483c458807d0102021403f95a105b244a40ef926d0b8a25fc2d586bb0d3a05c479a8e5f031604aa0b8c6bb264a0e5c019416190721da44bb82d903ce22e40a2c07f010618b40988235047209e417888650556027a098c07f010625ba07ac91724b2483a06ec0dd11ce03d409888b881eb228407a82ef010201fc041827f02c2051411b86e7030a1d243c4913082c306fc07a41458eda1e1c89840f581ea))))) (q (q (q (ReplayFast.packedGroup 6 0x17f4005406d805220e434f818480531b2406586c50d4e02c4036807d1bd211cc01489c10266288203ec06d011201f406a80b50129035628886c880fb1b2436286a701a901b607e80290d92142c49b83a500da1b24276801b03ca1d1c0ef839280db01f436286850d9201b407e80230a862f2c592932d0bfa3b7c17e8a9480db03f406c80e700fa1b2406c82ed00d903f636286a71bde1b22018c3010efe00c2073c6c50d061a1436480290bfa05ec76f40d9a7ca1b2203ec07d05b21b1435386c91bde4cb406c84ed10be17f473040d98e02556206ac5111a0d02d62fe8028812b340c04b8b3e80fb06f436440658c76551a02fc07d01cd014e03e80b4808701f4392403180fa1caa00cc04322962bb41458a64800f10ac003400b8052004402f80cb00160b6c00c800f00a6019426d80c31866073c0184065819614bc04f8a170cc215f47be405380160b6c01480530a5e017c2c0832301961e42029c01903ce30cc00582db001e18e46b884db105a14fc029405f80160b6c0824029803230ec00c805f1866002c16d8a7d0022245c401883f188200a436480892659017e02f85b50032243c2dc405f80160b6c30881e70022006400582db012a184453e80e30b9a31049b085b90d3e4f8c46d88ad1206209447d400ba3f2017c00c81ed001629f400880650c22079c620889d107e1d7410981711601019635d805f0032074c48785e70d3a103c0328c1d03da002c53e801101aa45e42fc862b042631043af86a925b10356032800b0032079c6198c1d18824cb4354886880cb0064487805f00ca074c15881130232002c1dc8d330bce1842032c6bd00be002c158806503ce022430881e50bce3662032c2b100be54fc032804f03a605d44154065aa7e0ac402f92470266013c699917880bf0ac402f80650d7a54fc506800b2c5a5794480811f0e1a184202fc0650d7a54fc16a8a0d00be002c15881191a66184430a919307961364200931280cb002c0328095059a50ea032c2b100ca002c4ab88810c25019600c8c1d00160044824852f142e3d8a02fc00b0562079c027861103be1aeca1d82d101fa54fc0db80330e8e0dd402f400b8032004435b80d90562079c085804f1866077c00582d501fa54fc019819d108a052c873808907720dd403281210b56183c8f480d509da40e4605414b8d6e0ac449e800b81b2077c00c81e70562013c35b800b2a7e283c0ac85e707721a740cc814b14560db44c089c511bd052e35b814b0db60364a9f81df141e179c34e81990562013c1dc852882970364a9f81df0d6e283c2f3869d03320064158804f077230740f3801121121b4c03287fb09de30aa06cc6b70022052c06c82a70dee17fc36d801121ea4b4c16a81b10561036600c814b24ca30cc35b8a7d00220acc15890eb1862013c3b58e2d03d645e434d82e50396000417a80d90c1e18ac2ec8fa70ece09643a78761043a088448b88070f1653e45db41b1809e005c03040d98d6e1bdc2ff86db01b224e20b8c27f176d052e00c890f05fe17ec509411180222eda082c0191881030631486a105161642029c0190022044402988b3134a2eda029cbb513f2387c61c4029960230ec2d780288063006461986a103ba00441b08a7d01c600c4459879480630064441402985fa2eda00cc171055e16040d8817105b60064018805300520ae40f481e32a0e16d40a5946b020a1c8c29680c113e100a601880190b0205c40d88029038a014c16d8e890a5a07d42f1946b029507d60188029036207140b886fd0dea166c16d8e890a5a4f140298375105a030c33e81f5040f079414441f5802243d43ec41c58062006401485810ba61bcc377817105b6185431c90eb0362169441a814a80a705c401482db00a605c416d8610805300a40d8c0190062160412d402982e20b6c00c80310a5e14c40449361002214bc29883250b0207142e6802882e3006401885810781005e35e9179002d025630880538186184a00cc5d502e200c40fa82db0c2a0abc02986bb21da0b0c22c80950032156c26d8675270e07ac0d888a883eb014c35d90ed058617b40139387003200ca0d8c0890a5d05c60b885d50c1d0256029809482e3175430882db0dee0d6c86c8a1082b343b44a4839a805308342868097206100660298029003207ac2ad8248818b05fc1014031818a00bc1a4801f005600c41dc834702fa0ec40678139017e45cc8ec86b702b21844061852f06661e42062c1b1018a02fc1d6885d075503160d88171018a54fc16d830f087e003c0fa852d066214ba0fac3a92c52173430841b182e203140d88581057e16120d8c2af02e105fe1578584818b3aec06283ab075e033c2f985e510c1031675d80c509a2131416b81b1075a03443d440c582e20b6c0bf80c5075218444ef848a82ff05fc1d641b189a258a42fa95ec82ff42042f984d92bd905d61c985b503d505c675d817502e206c40bf861083633aec37b85ff219a0ebc26884c50e7905d60ba860f02ff0ebc1d680c505fd05d675d8171a10217942f994c32b9250ec0db84d90271056635b85ef0c25050623c839f1f71038631991e081331d6404c40d38bc20b92037c52304e5008e0118cff00de308c069845117ba180c0118cff01a601bc611860b0626050459b81e719e603840b88ca081a7034c0118cff00de180c61140d39f4a) (ReplayFast.packedGroup 6 0x203c0fd81db01822aaa051c6df0aca07045738a9d021a2f5a049c0650a4a156c8d995b10af90196032809306e204942ad8421014e027a049c065003e313a032c37100ca14844288111015618fc0524065803e46cc049863b00ca195474b80cb08de028c3614065812618fc31d861f2366008ca4d80f11a421a8403280ef09da02dc0ec40ef8dbe20543f88d1121aa293a05bc0930c760dc431f855b094a25ac059801d0261024e2ad809306e2554c077887f016e207a077c093016602de6ff888e814b047c2ad9553129205e40a740938006007c8d98e970caa032c361809308de028e42087f70196340c86a8a3e8127156c1b89553003e46cc2fe81e10d7e26b4422899a811b245c6964065949e0bc45ac402b85e22d2200fc01f0c7e223c03a83712366156c01581ef0a42149404781e70afa18342ad863f2aa621fc276918107ca22f40328573011a08341578f64811b156c2b9802300524bac41c88410fb61fdc046905119ce28cca528595199d0236011903103e61654a528ccc80cb008c2ad863f2aa621fc08580f1054611bc32580290a8e20e43ff874524da1ba416781888057007c31f888f014a156c1b8955310fe00ac43c84a48057045c24a817c803f02dc00f802b11223c6c1fc80bf0096027c054402b803e156c015806519d60fe405f804b072202a2015c19f027203bc1b8855b0056023484683e30c1a1aec049801d023e012ca3a859712d5024e87591790e8e17da043d5a105b245e4a1d402b803e03bc1b8855b082e03f4377802b010e1a6c35d80b70ab6024c3b1801d015202ec556409386e221ec05191790bed021e1b88087067e1faa015c1390c19007e6fe801f015613b40cf8139016e0dc42ad91b318620abc08e80e30afa439433080932749007e23a801f005e00ac09c855b112201940be860c833f0dc42ad807500ca106488c8c3107f104e630491b30c061192077c0ef0c16180c32e410185b2255a077c0ef02022244300811d26fa52aa080c0ef06e2156c08080650832183421e839707f104062d3811d295503be05b83710ab612b425586990d36124c31b9555155902de70381108127018409c8477095501ce34d83b88037032c35e84ed0d820f6c1ef801b00e6173405b860d0202024a05bc69b06ea45c405b8de0812713b436086010a7a1bf48b880ef12ea14d2039c0cb09da0f6c9af8075033e10b48b880b700e60ee40498a01055e1a040ef81d523da207a049c0cb08e613b426b85a1188e0b6434081df013e024a0cfc0cb0d7a4464985418fa9de05d474b4185969253e455c41719fda07c418a8ff11cc60ffc5ae4045808a3d620b1c3c10019046e08e8525084a11dc08d41518a1e0032094c00b0251050e227800c8223067c42840f5917627fa02fc09313ad005631c82eb244e004414f824d0c024d8c0c7801526fa506a01ac8dd02860ce402f825104a63e0a00ac639244e0bac14f824d031e0b94505801126c618041da817124e60c4c0f382290cd20fec14e8413002a05a481d93d9006a00bc4af84230882262c35f817311ba12bc07484610f821f0c3cc8775052609441298f851c063e0a071c00300150146301800a801b05444fd8011176e061402885ff187e044461980f50df2003453e86f50a7e038c060415181ea00349b38184822317ec0c240f580222edc02881850bfe044461980f514fa30ac02881850d6630fc31481510e12079460a91ab00b622f4605415194fa04446198c3f05161a8407a818501c62c04176870927c6294a088c0f50626061407186050732079c61f93e3182a2c0431586a305da294a07acc2b062601440c280e313f6070c0888c330c0a079c2ee8c3f160218ac69f80f48223070c088854d14fa038c0868151187d04369dd878b021905462ff818480a330d40288c3b001a06140088bb700161c2453e8b6f182a008c9b3804908d630ac61f85050c0a1bdc8da84c080a327ec028811185de0442028cc3b0b66014407181511866188c265415183ce06140a88605187e0444580828505da0c4c02885d901c619741bd8a7d130a0a9c6a7415180a230cc08880e3010a2c02028c5d9001629f45b781f7001614fc006818500a226f437a92530dae4f8c61590bf185d00360c286f3001a30fca7e815102c6302a0a8c151186a07340068c3f030a02d43028c330022038c0f6808516b507360068c3f0c722c020b1ca7d02c6003461f86390de60614a7e86050a9e154c0e681dd03ee07b40008af1068626f20f6ca7d030a003461f860518661e6c08841dd82a20614608870913e907360068c3f030a02d45b38709138d058e0c2800d187e004405a872c82a3061400685ff187d003600886ef030a19a4005872d03ba1acc2fd815105621b6c0e6804f02621a7474182e501a200320a8c18503ba17ec61986b300222edc005872d14fa1bcc37780e3137a1b643eb89050d3a58442338c3b182a008c50e8543018227ec174816318160d4c6ef83e702a24a6a0eeca7d00222edc0058b6f186a012461d41cdaa7e0ac414883cb009e04c4411400d8cc6407c00693f0838b16bc14c41b78196073a0d8c011001600da0c2c00b144a31020b8c30321c105661a8870b0045052e36f937682434e2c2ca4105a1da107a07ec3710831039e275852880e300a403840d9839a1d9a06ac6df237d02d6305800a80fb)) (q (ReplayFast.packedGroup 6 0x31e41f3861719b206c40f280410d7a0184657895510ea3264085856302ba0ac4084909905ce0e1c03982bf09e1017e003950f006e008c014883900be04fc6574097800e340a04ac2a10139018600384ed019642fc651402580c200942c4809f0d3e35ec5608a65134e189c0c382f1116e20e4355802914dd021e30381b080ff17f40d8407b8c5a079c5324025804a2ac401b807b14f6030c56281e700fe01f455d407f805220fc3888a651c262b02012c007004a2ac40618ab8804b2ac40128061800e01660f38ab8804b01640038ab903622b1407d8a65152a18b428586c91072268c4d382f1004901660d880590a4201ec0f188a309b9016602c806080f7001c55c40618d9220dc3e988390f922a7454a86a908d24cc44d38327153a29bc09684bf0ac64f22003c061010e01ec23b8475040e001a030c0610caa00a4043800710721ffc317807f0b9101ee32a80610c5e00a441c87ff122e17142d5926d2506348a030c65500f6018464140878caa00a441c87ff122e01ec043814f1905021e0148435107101ee32a802910721ffc00381b100f6245c04b808709b60252043c65500f606c400f8007012e174489483d9005220e43ff89171076021c011409786d222f203dc655005220e43ff89170caa001c014883b00f60c9c04a84db00465304043ca490a8e021a04ac6550362007c01488390f92008c52481bd1c2232e2043cd2b01de2fd203dc1e5014e157c0ef866c80bf1504281813a800f01ec5a9807b00be001c0e3802910721ffc31881b124da1804691407b800e071c030c0291e7620e202fc007038e00a441c87ff122e01ec314805f000e071c01488390ffe0acc2e086c12252568416c95a303d638b495985c90002072c0eb80d90c1a1aec0438c03061602543ab879f012e190caf58060812f00a441f871103a23eb419d85eb1f51025601488390ffe4acc41f87110eba0acc100820504fa02dcaf8407b96ae017e03d805f0c62001c0e3802910721ffc15985c10362568416c83b52b4607ac95989170b8a00040e585b104c2041c10287570f02196421584311fc642347f5407b80be001c0e38029107220fc3ae87ff05661704ad08ac505b2568c0f589171fce02dc00081cb040a1d5c3c0865080bf001c0e3802910721ffc02f89171a55017e00380970e02071c014883f0e2257c413c82d9065d005e3558ad6800f001c32a809700be4f8c37380291076005c34f80230036035202fc0070b82025401180070caa00a4421878b10821fdc39982b3012e005c576851124464aeca2481c901d209540908707035e159c0184007802e170434f800700f6008c01b837d00524d0441c883b0ffe233402f885b122e313203dc1b7000f01ec01488390ffe170400380ab04662332055c0230dbe01ec01488390f92005c2e0869f023202ac40a862f01ea16ec4df8e108233008c36f807b005220e43e480170232151c26d84f728d205bc590411989b6008c03d80170ce601b402f88a502320c7a0bcc69f102a1a0c3468e5d0fea2d4200dc01f0361001e00385c102fa075440f400780f600a441c87ff000e0f640bc863124da006c5e581a5063606c43008119140905e603d83d9005220e400b85c1162e0be40bc8849135e1ed458241798b765392003c4db000e01ec01488390f9205e403d802910861e2c00b89c303122f2c20a838e831300a441c87c9004a4cc43148b2c82f3265452a933114ad001e26d8589002e18c4459831f00f604642858006823300a4421878b10721da45e581ff0549001e371801703620ed403d8631005220fc38888390ed21ffc71c8019051e269c67b95f11126001c9a140d581aa216c584405f8a8601b200dc01708fe01ec01488390ffe245c2e0934114064b6a00bcae70caa00a441c87ff00be1ba42e08017056243ac618943f0b8a02c42d586bb0d3a11f432a86e9287e02c401488390ffe17241a881b1074a073c04f801b0a360f8a00bc2af023219540d8805f0dd217040f581d31c5a50fc84c80b10316255c00b8601054e00647db8fa71ca208bc9f2405f8dd61ba42e081b1003e05e432a8097005220e43ff87db00be3ba408e855d2bf6008c0c9815d28ce14da0bcc18903621704290817902f906260d886a915ce3ba4a0782ed165d05f60d88521261213720bcc6e90b82007436288390ffe069c716881e829f18bc49040438e72010a09cc13905561c042ac85a28273156412391fc824b149c139411185660e2c69340fd803e003a072c10f266213cca184053895e28945cd897318f21aac28886c3107220fc42087c90fb61c443fb857507ea428461383cd0c8e19242b181a301ca206c0218053195e1ce43f4857712aa461c64c40ef8d4240a205cc1e70c7e093413c82e505ea02346908bfb01f228a43508a4f00160bbc00f8319197e1e0c2a894d9280634b2046c011011a157c52581df096d02368c18023149e004400f8cbf03ce348429e8e110f9a200c04640b784ae098410940ab8a8e150c4fe40a584b60f8c00640a3803e4f8a049c391036101960288464803f019430180650c16149413980931bd6007c1b891b31bf60474011935908ea119c30480a50166187c31f958304362f6405180ab0d422b9c05c83e5085a12f4a5580fc815740c44648f568147008c36f864b08de09b415186a1014610ec3bc877b1016) (q (ReplayFast.packedGroup 6 0x48480d90470cd2093474e917b05d602cca3193d9005e45f403e858502e6166c4b195d3020600d20adc14502b218e441686fd2036411c06180c902b64014175903b0bd218420adc1450c721bf40618121043600aca158d3882b3051431c80c320361bf482380cf13b2086c01581210cfa190c1188d390c0203220a2c27900561bf406181212036411c0818639105a030c090801523ce201c3c5813b80da0e3c0214127801a0644140849d0781005601593630c8608b4090801504362022088c02b001a0d641158022800f001c0884121800e348205cc00701710236003808c81c7001c0714077800e01da001c00700050466003840c822b001c1064109800e349a083c0070d29040e003849681f7001c4a540f7800e13d207ac0070899032600380c881e3001c07840ef800e0a6a074c0070e1d03660038d1881ab001c49840cb800e2c4a05bc0070f5902ae00381028153001ca6c40a3800e528204ec0071325025e003898c8127001c6694087800e316a03fc00718d901f60038ac680e3001c59e406d800e2fea034c0071a5d01860038c8880af001c6714053800e3442026c007197d010e0038a4e8057001c6964029800e0df46b98d20804b001c5d4401b800e2d6200bc01f0c25001e00d800703ce001c00b8093000e005c512837703d2078ca9f840f0b7a29e200bc00700fe001c0f3801b002e4f8c012809f005201c441c883b00561b94021804d1489010e04f86e500e220e434f805300e220ec04f804280574f8c34f802b013e4f8c370817880a72934687818716ad01365a9869f0fde2922021d4ef0d3e010c5a687ef1485010e029891a806f00b4105401b864e006a014c087000d006e00385d3000e006c0438007005214fc0f38037161e01b400381e7002e00c604f8ae6805314fc0f381b1006e00a441c869f0abe181ca6094b515ce2052015d4b51029006e0038017010e1b0438186f4802f001c06180170c7600aca5a801b036217f41b99069011e3a9401b80190052010c41c87690ca601345fc401b8056005c00380310036015a018cae7036207a40184057800e030c01594b5004a015c03081791071018601480710bfa289202bc057107200a436286ab0475015e37194b500c238e45928cb900ae32f2030c6e3296a270c5248a4d00af0a0c431807f1da5010e5a98b5710c62d3200bc00703ce008c00380c3002e00a4021883916a62c545ab881107ce455403e8b4c802f005c2ac8007078e00da021c017000e030c02182ed00ae1f1c5fc405780860bb40128007002e0a0c02685d31d4901360038bf510c601f45f84043800e005ca67806d01264b3a00bd4cf0046010c2b5806d004615ac0218007299e53040618025002e1a7c89286ab23fe274c4e58b78802f005c14b91248087008c00380c3004a2b9c0d881e903c6010ca9f82cf031e17f44d0804d05e229245218a4d00a719144b6404da74e270a021c3cf000d00c6380863b0aae0dcc83480a90b4a02ec6a889328057079c003c007006228fc02180071692346c026805308e600c44a0869f004600aca148c79186202441f381b107ee397c28b82af03fa12a2015c05f00560134021801f00ae289202fc5470045014e02981b080af00a441d800712821a7c51a877880a7032c015804d008600c461880071282007c9a084492852008c1fb8d1b1692340c63c85211cd100ae0218031000e00aa026c0430062001c026802b805628fa026c007009a014c4a0800713c9014e01880071285013602180071469010e018804300a600a441c87c9000e32bc51f8edf0099014e0038043195e00c451f8b9b0d563b7c36188390f9201367088022808700c40128043000e25e40bb81b08087010c0038d03147e31bc00381b1011611ba021c007147e340c2a68d1b0d3e32bc28186c9107221043e488110fee010c63c81272bee40640e0810f2b26193c613848907fa347c347958b0c31010e0038d03195e06c41da8a3f07f6140c36488410fee1ccc41c87c90a9a001c63781c11c22043cac993310c9e056c1a28489085201a40d6846d06ca15dc3f2878e806300c4003804d00ae04e468d8d1f1a06188402f8b9b1c5220e441b87d300c2010c3758023000e2e6ca928cd90082014c09d8cae80bf001c0188057027200a4894894f107201840858a3c80af001c360809f064e28dc2138b9b019633649e48859195d010e0d8800712820184a7280a328ed00c6003804d004a00dc1598029107e210c3ae87110f16010c46480571a362d245f781851a3e2854176913104c6191c85181a10061010e02181b1003e00dc01488390f92001c76f8caf02b222f2021c04d004a00dc014883f0e22001c0218d0318f22fbc2698d1e8087008c0d8816b0ab2292c2128ec5006e00a441f871110721f6c3e4800712e6346c63c8bef195e3b7c68f83e70516318c64c8955080619bc2148455035203dc0af864900850136011804d0dfa46d40038c790ab235c45a493130c3e250434f854500be00a441d8145245a2fba02fc04d0ab2001c3608a25006e2e6c4d1895b2792336413d8cae809b05ac0038941013e08a404b805f009a00dc189811500462e6c68d8c79195e1aac31285030b261b0c41c87c90fb63dc42198c9901ee15a40af82f30e7d013604f809700be0134011802910821fdc41c87db0f9254fc0038d1b17de) (ReplayFast.packedGroup 6 0x2b401d80cb00820034045808905c2004c08a80bb223636840ac80f101d63d747ad84d1027d00ee065808b002200ea065c0ad001a0484045808900220644a82809501ee049205dc08b015a041c0a88f62802f3d646e687a7029a1d4c755400d8baa0224056808b001a005c0c885811ad9005e00684730956490c04580ad0112134400b80bb23c6049a00bc191025e04da006c08b015a005ca8d80c30196022423985cd0baa1294b1480110019005e07a9607015a013c0f381e302ea005a07ac11d0baa02b40458089122603d40088158801b0b8408a8f5b1eba00340acc2e1022a3d8209cc08b0021032e0658089011600443eb40cb8116127c15783dc805b00b4194408b8006032c044808b21d6404a065c0ad0116048428b8109217e032c372811e819702b428b90bf012a048408485ad003e022c06580230dbe132a092d2a10055047e04a801b123a010a07eca0b28c102b607e86b508e6049408f80ad0116464a056c1390a32022435a81250b0e11cc0ac833d015a46220acc12529921bc415790d88273146404486b5024a161c239884d074e0ea442a412581fa1ad428c924311da116428c924301fa1ad4239808b215d03f628c80fd0baa490a07ec6090d6a14640448473023e045c2c38d370d3902b606787532a99022604480ad01f7182400540ad81c6022635e808908e602b408f9192815b1af40448473001642bc77640a783ce006a043c0810ba604440348063013e3a94036802301fa01342a186a30dbe029c07d86ed015a021a07dc063013e3a9407d80868223546c04040fd8aba54fc04081e90e3e038c001811d06de078c00881f8815b0a143c5876f015903ee176806c81030204031809e81b3364c098408181021bbc0908063039e13b4787408181b201844168069010e3a94036828505da008c36f81210d4203f4040804c81b3008c2a2882d00d2021c752806d050a0bb436f81210d42294a056d50d1041029e03180ad01b1021e00d806380560564088813902be0b8c011816502ba54fc0f38121014e4a3c9a2812501f600ec030805708e21f74043811d00c504960888dc300d1029e0f3812102b2059c011815d0222370ca9f80a7024a03ec034415f82b2059c0af8125022204e41f5815f82b2008c0ae81111b8654fc0f3812105ca00ac10d85af02be029c0ad88170fc24104030415f88d601320adc39500c1056608885590ee60652092c425001504460f38121013a044407c8061024a009c217802b0b5e008c173816703ca0b943a3821b07260e5408088d100ad0496011812501f20184034805303ce048401585af07ce05640369423004a079c09083570792015c020804c82b301840f381210b5e01f417584d30436209c4088394824b008c0ae80f900c2079c0908125005503ee030804d020603ea092c3e701da0494020804d0a7a4042092c0530202015c27c94e6822304440114119804e0b9a088c02b022203e4030411180a6079c09083fb07ce046400a8027024a004c2ae80571496109408841258212013423583fb0206188c173815d2066238208cc121021216b403480ed016e410a076c06908a6014a056c61f0232079c98940a7814e157c31f8a4b03ca077c0199017001d012e00d862d00d100a60ac8011024a013400881250052043c02140298e0215642d28701021647b401480ed065a02fc51b91a28053042c8f680f302721c040258029015905662aa8701136a004209fc2e1040612846b6410180a6159402b40fb88d61f72006c3b7001903c61df800c81d70f1400640b988ae0032039c0730ad902ae0809128814718bc154406f80de109a001c60900050286350858c8137151433f40958046151c021408f80220452043c359001901fe4008916806b3d7436c8f74804f023c0f380a3002a00d400f800b027e282c175816905c2009a01ac08f03ce0484051803505ea005407d807f0016021c17d8424810f1a8405c407f812a023c0f381210056028c01a80150c7202ac26f82eb06a2008c078815d23ce4f843fe807f278e021a04ac08f0146005431c80410155023e050803527c6028c00a863903ce048401180951d06088c015808f0b5e056a04ac0a303be54fc0f282eb0136059c019802303ce048401a80a127c618e4005898b012a0c3c1ce8159144203ac084824d0b5a023c015815b80c2040c49f415988f20d0412f40eb8142028c15682eb013603ac0c6867b097503ae05181e703ca0bac04d81670c72262ca9f81df0066028415882bf0582261c422840700c1026e05182eb1416028401a80150c7202ac186800b0ac202cc9ec903b09760ac40cd867b13aa093407590870136161205cc0a9028902ae51482c48143028c00a86392a7e282c17581e701f202cc0b4903b056202ac12680a101720c3c17040b98c66002caa48601215102ae12280b88147028c01586dd05c600d417a801503ce04843508623028a2394055823f23a5028e01582e3043600d400a815903ce23940908023014616bc029806107ce0e5440988170f961eec3f0902b00ae004c026810308d610cc243858b07e5056601a801500561b7417a815903ce048407d86a1028905660f3801f002a00ac36e81211ef2188c0a2c05300da25c402140358c72030c0908145200a190c01a821b101200aa01ac14502b2056c31c9005076a20b437e8d710186)))) (q (q (ReplayFast.packedGroup 6 0x2429380130df221c42d44013800a1be4866852700150046ad88004801f2a742b28ab08013001400786d90562013c36680090b02004c00880152102058a008c005002617ec00786d905621b34369801100161cb4a9f870907961a7400e86f501b23a0c17280d104ee407cb1493f4802700142c0800f0db20ac4369953f00261c2400d801d29c6001400786d905621b3400486d30c1e12ec618809f02c6439c1d7401d809e06342ac909904ea14a200dc005001e1b64158801302261c2400580110fae1b34369953f0d3a41ec3b585cd216a476430784bb1b8606d40734013800a003c36c82b1009e1b3436980130c1e005434e9193097642a424f962a802b1a6c24a8d988027001436c82b1009e1b3436985d30b9a1bd434e84911b31003e008800b0fae0f742c0817e801312841614007800a1bc400486db0d32003c00a8006801f00142ae801b0c12003c01690b4801f0ac4004c0050de2003400e8009219a1b42004c01d21c600748e0800908ee11d443980050aba002424c801b003a0f6c2ad8e9d001e09cc30582a7004a15e2004c005003600741ed855b0aba3a7400782730aaa182c006847f002612a41539035017e15fc01281571f823ef47e28e591dee00247e34025800a09cc00c401d855e0014006800f2706006c301801d0766033c01f8584803b003c052401b80360014378800d0db61a6435b8581003a12a4acc8202803b001400689bd002b128c1584013800e003e00683230946401c2c24007800a1294378926321b612a48c580070db6001435b800d0afa08a4acc800f014a3a7400282731d0d003eacc82dd0405001e15784a8800b005400780c3010e001c00180e3000a003417083330025003e00380150006003a00ac0810029006e0068128802b005400d80150056530409085af000a03dc04a817a802b00140134013800a001c006852f0105002625c8008800b0c9c00380110006001400980230dbe001c0088003024200140848087023d004e00a860c800b001c0088003000a43ac043808a800b00440028023000e077c015801f001a04042be801305620c8c00e802f07ee01841f380e91e2d007600380630006048401585af003e03f410d815b00fe204a009c007001a0404031809503ca54fc0cc8003024200ac2d7801f022e1c5c4a480b30e8e0e841a7821b07ca056c40b87e1294a015a002c007001a1c0400885210aaa230c04e80e902ee001c03780430022007c0308029015e006c0488005055e3872003c04d00fa004c00d8007004a007402b8a15104e1f24998806c803b004c00e40258076004401280130242006c04b808700860bc40924025800e19a42fe80b6802701340128061000e079c09086690112153c1af814f100a1f3c01e80ed00c6102c02180130302026a01ec03b0052028c2358022804b023401d400780fa01a40258053004a029c0034025807a09bc01e803b2252042c9f180150152329c0388093011e11a409095a3004a1222054c04d007a00ec894810b002a006c02b808f229a0484ad180258f9a200c7f380ab0211001e0038024811f08b401d405380d2012c061803b002a021c730404b809a01a4025803d011e014a053c9e90075023e01d80110c02030c09081090b5a015c27980c709b60182025c0690096043c036c0870085012e01d80110c0200ec16c803d0096070401280e500ad012e01d8109002a010c00d802324d61f344018fe72a36048201ec03b002a007201dc08f00d20134043804300da1a8c0438095011e0224177810f007a012c15380d5007601f43ea8161055e34f201dc2f505ce057404380950076015a04bc0970099023e013808e813714f4247408f811e136c00d80a900da4f8c044804d00fa014c3518824812f150c011408f822203dc03e808900c201b400d804d00860244a14808f0186045489887831a7638e2047c061012201b413f804d0112048408189e329ee1dbc34580dc8113022409086230055012e01e804a811300ac31380a6810704547b1407799f2336a013c02301120574015803d004e079c09082e50436020c03b80610c46026a03bc06300ed020e0318077007a136c0f381210d4202240ae8063012a00ac311802705ca086c2d7923d01060fa4054843907f608a4029809502961bb43a58569008601b404b8115028a38144ee94bb04c6036a041c47108d6020c02b4089823200f60f38063012a04840368043007a01a203bc04305de01b201ec0a9018201f201dc18326610076043800d00760074084804b064e01a405b803d012a0134021801b00fa00943518a1503ee20a44b0880b0d16177a025c03b01061a8c054804b00ed020e006804c80ef035404a80f7102a1e0c09d401d807600742fe800e803b00ec04a800d02423de4077802b0152007407b87e30ef500760418077003a006a041c47b011501de35c9192803b003401d812100220e9435c808301520074a4982c70a36013403480430a7a06aa020c97128e6277201dc00d0076030c26d80770112180402081088113048404a8011019203dc009403b805654fc0448831024200ec07b80952541022e84b802d044e05a2044c03b001a04240208607005601f404486270035022607b80a9011e0134021801b00da38e445a40418152047c090403b81520044303812113d2047c0844013805602a41a6400d8272) (q (ReplayFast.packedGroup 6 0xa4543802127c629ec55881c914ca53f45628019054e23cc3c18d41034900a600586a114f6006c55881c9002e29bc1fd854b0c5e1cb43eb8d7b005200c4532809f2206269ca1480911c620adc70b4029801600146bd8ac114f6006c558854b0d42072431780092bf22b14229802902362a5428285991d8e1fc2014c005001629ec00d8ab1002e57e456287d71146269c02088a70216043c27681df0b0a011c54a401ba982006a013c2af0001006e004800500162b040138a8700522ae431786a10c0600cc54a802d098e00bc6aa8ac500360712019c02700522ae45608a87000a180c3058023003601e2014c0050c1200a2016c005004e12d2014c0050bf62aec3028ac5004e2a1c0a18ac10b6625640114027800a529c2ab800500022fcc4de4021800a0004006801f137900763118ac0801f017c0078025195d005e00282db0001003e54a800b1796003c01186df0181004ea60810c801f001465e860b0011002e00282df000300140058001005a16da005c017000a000400586030c12003c0098327016a343c6858d0317d22ce45664017800a00740008029016a005c2828cbc803b0014000800b0c0600dc0148e230a3e58b419395ff2a66013c00780b50d6e00747e8882b0162009ca8a82a709d205b48ec8020802f0014000800b0c0618240078029064e007400b8bcb195e32cc14581c92566515418e4017800a00040058603006e00a428f962d2a66013c0858609001e0c9c05a801d0a0a3f44415801717e22fbc01383632a2a2efc07c82a6802f0014000800b0a3e07247b1400f800a00a40008327001602d435b801d158a003c158810b002e182428f8603152a14147e8882b05aa048c53d8ab91576072495981550e66201200bc0050002005c158811300161adc30189f2802f001400b8001016a2b140148327003a004c01981e7144e27b455c8d430c5229ec6aa910280670014000800b0c1200a4730402d800a01440004029800a0004005800d0c12019200bc00f0002002c00993e30a9a152ca82801f1339003e0098ab080030014004860b000a002400b80010c062aea000c0050012180c00280350df64d2c01680090066147cacb800f202a000400980230afa00a49d24035801e4054000802d002e004c3ac8633217602648b8866500d613347da821101ad00ce002800f005a09cc32f875922e2080a016c02d003a0ac401995991df100ce0158017005a0dfc66d402d8056002400b80131a0e001428f801d0ec900ae00286030011005e0048005001e17641078001003a004c00b87150a3e182c01590bb1fa200b492e95710746160a016c01d03723be40a48f588057001400b851f0e2a1ad400781410056197ca9f8311056241bc0d99099009e1ac2015c0050bb2005c01d851f0c12388c38a800d001e083c000801d00263f547e895711fa60e8c1ed91cb086e37347e48fcf0072162c653812b06be0a1c13281f7225a0f4c5b94017800a1764007801d005600b4139860b002e19943198443088212c200bc005005a09cc015801d0026005c01980e11fa23d640a983db1b9900ce00285d9005600b400b95a504e6003c00e803324fe197c7998fcd1fa614cc0114033805600b400b85d9003a00cc7e88ef909663f4a019c005001e083c00095a504e6004c18881b3004600a47fb8fef1eca0f6c0a9897c805300cc0144017800a09cc00785d9041e000400e80132ae2197c0708016805b00ac00785d9041e004c276802d20420f5c1f0805d0afa001400785d9041e000422e85db1dfa051c01a402b805a00aa01dc65d005f182c002402d800a182c2ec865c8057408400785d9041e000400e8013005a00bc01d8fd51e0a0824015403b8002176c1eb8efd00570f8402e8147005500be002801d002609cc070876519a900b601683d707b6080a016c00f0bb2083c0008013273e3354015858f1fc6176c7fa402b9eba176c7b34017800200849cf84b31c41003e01180cd001e00b400b400f8056004c017800e805b0014009802d00564384000800903ee180c01780768067003c0fb80768057033406880130b06001400e8fd304d202f439a87d7005500b6016802f800a1c5405e800922e2147c3eb8202802f00740228016805b033406880130b0600a406680bd027a00ae8b893a4803b001417a801d0df60caa014d4a317290076002801d00a2001400e82f50d6e0b4c16880050052002c0098465001a388c28f8133026a1bc4b1681d3258a47dca9980d1009e160c039402981f60012013c0050c16180c88d83db20da5464010401d800a0bd417382e50562002407f804f003a1494b15818d004a04c436986f4804b00143048008803b00140048609000a0024305953f05620bd417380ff05ca075402780332b5e086c00980d3003a1bc430186cb0cba067478f8025004e00040fb82b71a0e00a42f8802b00aa07c42778cda8057130c1584029800201acad68f04804f006c55c88091581009615884c3000a54fc15882f505ce03fc17281d5009e00cc00e86cb00aa1bc40ce8f1f026237fc082802501a656bc009819702e22dc462e84ef16e5009600282b105ca0754a9f82e701fe013c01986cb1089007617a82e50562075402781312a7e0b9c07f80330dea001c0c685d0802b001437c84e10141004e00a80128037418455d401581e60012009c2b1000a) (ReplayFast.packedGroup 5 0x601385050001000e7d281f70065000600f8589002a001403a8019002e17640e488991f4a00cc0fb8ba70002000a019c01f00120f6c1ef8033051900560128019002e347c00a8b9a800b009400b802709de00e401d8b9b0392001201dc01f0012014401384ef0b5a031c01c83df0b12006400b85d9039222640028b7915ae2e9c45e8fa50005001600f8017095e1b4409680048073007c0198017095e1b4400c85d9006207dc0968fa51dd5009e00480370012011401e802f004d00d6033801e803700240128019002e2e6c014802f1a3e00560248d1a800700cc00c80170006012c7a28d4703ee03044e940018cd200cc00c828b000200d46a6801b05da021400a80028037006400b8ad703ee006c7c440018cd2006400b80f9000200ec5bc8849104e037c43b4001804a03e400c8001006607dc02480391906006c1af804d1f3900f600c8017007a00ec02480388027010463e400b804a002402280211a2a00640058a430aa206fc01780131a4901460178008809f3eac936401f8066007c062400380064f8a026c003130d01060208354807b000c01e4045800632ca01dc00316fd00e60018cb8804f000c65e401f802e0132007c003001d00360fb8030800f013c01d862f0071000e0198007001a009c2538477008212b41b58379005e007c00186f52a7e21bc320403f8d260112000c03f000100ce0198000801f003c50d404180820002005c00b13dd013e005892e809b002c3eb40059dc60012025c00b2b39011ea538004808b4d9c00240438a4e0012020c6d5000900fe3678004807b002c5e5403b80162ef201cc00b17d900de3018004806b002c15340338db20012018c00b16c500b60058bf88053002c5f7402180162fc200ec00b17d1006e00580170e59003600681290001006600c801d152a1a8c00d401d800a00042df80068037002c0028021003a002400d89a714f62ac40e4801714de1414072810f153a010428f8d46803b00a400e8ab880530014302807b1589008600580190046157454a846b00362ac4282855f150e29ec01082ed14ca079c55c8ddf15810086002801b156200642ae8a950012008c23585050dbe157c54387370c122ae200cc00b000a29ec00d8ab10392008455c8605158a00a453288f30f121fdc00c8399152a4f8c28292230c1202e200cc005001629ec00d8ab10392008455c8605158a00a453288f30f0618b417682a70032269c2a68d3f0e7500a602c802180522a1c01680f9001600140168029150e18fc00d8ab100422a542828a7b0392269c087803100660e3456240338d4218a40204031800a00046a386d720cd00b6002800b0036))) (q (ReplayFast.packedGroup 2 0x8c007846b0036003c2d6852b001629340dd8c86801700d400c828b009d00160048043007d000e00080091a0e010c01f800a8003002401280270002014401b80190006349468a86290016016c0094003801200dc0108001801200bc00f8025000a01d400c80170bb2009c000802d006200a428288c50005) (q (ReplayFast.packedGroup 1 0x11c003800d1fad000600180010039000e004803700a2009401a80010006006400280171a062e5413581f71fad001600480030086014400280110aae) (ReplayFast.packedGroup 0 0x40018025005100060158003004200240128001006a00640018051002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36532 : (runProg 6 (evenMask 217) (s36532,get4 s36532 0) p36532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,(R Z7787 u104 104),(R u1 Z3 1)⟩,⟨Z941,Z5007,Z941,Z941⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨(R u116 Z2698 116),Z6889,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4117 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1194,(R Z5142 u84 84),Z1194,Z1194⟩,⟨Z2147,(R Z5748 u117 117),Z2147,Z2147⟩,⟨(R u57 Z2936 57),Z7050,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4494,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5257 u63 63) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2253,Z5838,Z2253,Z2253⟩,⟨(R u126 Z3306 126),(R Z7253 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z669,(R (R (R Z4718 u63 63) u117 117) u127 127),Z669,Z669⟩,⟨Z1758,(R Z5473 u109 109),Z1758,Z1758⟩,⟨(R (R Z2450 u109 109) u127 127),Z6751,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3613,(R Z7568 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,Z7850,(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),Z5027,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1976 u104 104),(R Z5685 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2774 62),Z6911,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z289,(R (R (R Z4187 u63 63) u84 84) u127 127),Z289,Z289⟩,⟨Z1224,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1224,Z1224⟩,⟨Z2177,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7104,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4550 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1637,Z5274,Z1637,Z1637⟩,⟨Z2279,(R (R Z5862 u63 63) u127 127),Z2279,Z2279⟩,⟨Z3380,(R Z7296 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R Z4914 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1794,(R Z5504 u117 117),Z1794,Z1794⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z6783 u28 28) u80 80),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3653,Z7614,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1109 82),Z5048,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2022 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2821 u117 117),Z6965,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4330,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1374,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1374,Z1374⟩,⟨Z2213,(R Z5789 u109 109),Z2213,Z2213⟩,⟨Z3071,Z7152,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z547 12),Z4614,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1694 65),Z5298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2351 62),(R Z6307 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3449,(R Z7416 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z771 12),Z4935,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1827,Z5608,Z1827,Z1827⟩,⟨Z2560,Z6815,Z2560,Z2560⟩,⟨Z3691,Z7714,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3971 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5070 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,(R Z5726 u109 109),Z2053,Z2053⟩,⟨(R Z2874 u117 117),(R (R Z6996 u28 28) u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4450,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5240,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2236,(R (R Z5815 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u62 Z3181 62),(R (R Z7197 u80 80) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨Z1732,Z5436,Z1732,Z1732⟩,⟨(R Z2396 u109 109),(R Z6726 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3519,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u82 Z897 82),Z4986,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u116 Z1864 116),Z5633,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2637 u52 52),(R Z6858 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3739,(R Z7747 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R Z7809 u104 104),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z5011 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1949,Z5661,Z1949,Z1949⟩,⟨(R u116 Z2706 116),Z6893,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1199,(R Z5148 u84 84),Z1199,Z1199⟩,⟨Z2159,(R (R Z5752 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u57 Z2941 57),Z7064,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4509 u63 63) u127 127),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1584,Z5261,Z1584,Z1584⟩,⟨(R u12 Z2257 12),(R Z5847 u117 117),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3319,Z7265,Z3319,Z3319⟩⟩,⟨⟨Z678,(R (R Z4727 u63 63) u127 127),Z678,Z678⟩,⟨Z1762,(R (R Z5480 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2454,Z6757,Z2454,Z2454⟩,⟨Z3618,Z7584,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5032 u109 109) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5691,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2783 62),(R Z6922 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z294,Z4206,Z294,Z294⟩,⟨(R Z1231 u84 84),(R Z5172 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2186 u122 122),(R Z5775 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3021 57),Z7124,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4566,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1654 u94 94),Z5278,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2290 u76 76),(R Z5869 u117 117),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3386,(R Z7303 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4922,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1808,(R (R Z5508 u63 63) u127 127),Z1808,Z1808⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6787 u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3661,(R Z7645 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1118,Z1118⟩,⟨Z2035,Z5711,Z2035,Z2035⟩,⟨Z2829,Z6975,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z328 71),Z4346,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,Z5210,Z1384,Z1384⟩,⟨Z2220,(R Z5794 u109 109),Z2220,Z2220⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7158 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4630 u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1701 65),(R (R Z5302 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2360 62),(R Z6493 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,(R Z7422 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z777 12),Z4955,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1836,Z5615,Z1836,Z1836⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6829 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3708,(R Z7733 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4074,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z1163 71),(R Z5095 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5732,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z7023,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4468 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5244,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2240,(R Z5820 u109 109),Z2240,Z2240⟩,⟨(R u62 Z3192 62),(R Z7222 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z647 u109 109),Z4674,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1739,Z5445,Z1739,Z1739⟩,⟨Z2405,Z6735,Z2405,Z2405⟩,⟨Z3528,(R Z7461 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z4990 u63 63) u127 127),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1885,(R (R Z5637 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u116 Z2644 116),(R Z6864 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3754,(R Z7753 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,Z7822,(R u1 Z16 1)⟩,⟨Z976,Z5015,Z976,Z976⟩,⟨Z1960,Z5667,Z1960,Z1960⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6897,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z267,(R Z4146 u84 84),Z267,Z267⟩,⟨Z1205,(R Z5154 u84 84),Z1205,Z1205⟩,⟨Z2163,(R Z5757 u117 117),Z2163,Z2163⟩,⟨(R u57 Z2946 57),(R Z7074 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z455 12),Z4514,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1604 u127 127),Z5265,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u12 Z2261 12),(R (R Z5852 u63 63) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3335,(R Z7273 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4731 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨Z2472,Z6761,Z2472,Z2472⟩,⟨Z3633,(R Z7590 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,Z5036,Z1090,Z1090⟩,⟨(R u7 Z1993 7),Z5696,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),(R Z6933 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z298,(R Z4239 u117 117),Z298,Z298⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2194,(R Z5779 u117 117),Z2194,Z2194⟩,⟨(R u57 Z3034 57),(R Z7133 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z532,Z4582,Z532,Z532⟩,⟨Z1659,(R Z5285 u109 109),Z1659,Z1659⟩,⟨(R Z2294 u76 76),Z5957,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3427,Z7349,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4927,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1816,Z5592,Z1816,Z1816⟩,⟨(R u57 Z2515 57),(R Z6792 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3670,(R Z7689 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5058 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2043,Z5715,Z2043,Z2043⟩,⟨(R Z2847 u63 63),(R Z6982 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4366 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1389 u89 89),Z5217,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2224,Z5799,Z2224,Z2224⟩,⟨Z3107,Z7169,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1712,(R Z5308 u117 117),Z1712,Z1712⟩,⟨(R u62 Z2367 62),Z6713,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3501,(R Z7437 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z827 1),Z4964,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,Z5619,Z1846,Z1846⟩,⟨(R u116 Z2598 116),(R Z6841 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3715,(R Z7737 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z164,Z4088,Z164,Z164⟩,⟨(R u71 Z1171 71),(R (R Z5119 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z5738,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7040,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4477,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u62 Z1520 62),Z5248,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2245,(R Z5825 u109 109),Z2245,Z2245⟩,⟨(R u126 Z3202 126),Z7240,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z655,Z4686,Z655,Z655⟩,⟨Z1749,Z5454,Z1749,Z1749⟩,⟨Z2423,Z6740,Z2423,Z2423⟩,⟨Z3545,(R Z7468 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z921,(R Z4994 u109 109),Z921,Z921⟩,⟨(R Z1919 u109 109),(R (R Z5646 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2648 116),Z6871,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3759,(R (R Z7759 u28 28) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,Z7829,(R u65 Z20 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5019,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z1972 u104 104),Z5677,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2740,Z6905,Z2740,Z2740⟩⟩,⟨⟨Z271,(R Z4166 u84 84),Z271,Z271⟩,⟨Z1212,(R Z5162 u84 84),Z1212,Z1212⟩,⟨Z2169,(R Z5761 u109 109),Z2169,Z2169⟩,⟨(R u121 Z2956 121),(R Z7079 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4537 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5269 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2271,(R Z5858 u117 117),Z2271,Z2271⟩,⟨Z3372,(R Z7283 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4908 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1790,(R Z5495 u117 117),Z1790,Z1790⟩,⟨(R Z2480 u64 64),Z6776,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3645,(R Z7594 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u18 18),(R (R Z5041 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u71 Z2016 71),(R Z5703 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),(R Z6938 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4251 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1361,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1361,Z1361⟩,⟨Z2207,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z7141,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4590 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1674 1),(R Z5294 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2319,Z6031,Z2319,Z2319⟩,⟨Z3443,Z7384,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),Z4931,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z5601,Z1820,Z1820⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R Z7694 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5066 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,Z5719,Z2048,Z2048⟩,⟨(R Z2851 u63 63),Z6988,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4423,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1421 90),Z5235,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2230,(R (R Z5806 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u116 Z3117 116),(R (R Z7192 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4657 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1724,(R (R Z5312 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u126 Z2390 126),Z6720,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3509,(R (R Z7444 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z849 65),Z4982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,(R Z5625 u109 109),Z1853,Z1853⟩,⟨Z2613,(R Z6847 u28 28),Z2613,Z2613⟩,⟨Z3733,(R Z7742 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4102,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,(R Z5125 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z2917 116),Z7045,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4486,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1559,Z5253,Z1559,Z1559⟩,⟨(R u12 Z2249 12),(R (R Z5833 u109 109) u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3302 126),(R Z7248 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z664,(R (R Z4692 u63 63) u127 127),Z664,Z664⟩,⟨Z1753,(R (R Z5463 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2432,Z6744,Z2432,Z2432⟩,⟨Z3599,(R (R Z7479 u80 80) u104 104),Z3599,Z3599⟩⟩,⟨⟨Z932,Z5000,Z932,Z932⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5651 u63 63) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 Z2693 116),Z6884,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3763,(R Z7765 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R Z7798 u104 104),(R u1 Z4 1)⟩,⟨Z942,(R Z5008 u117 117),Z942,Z942⟩,⟨Z1937,Z5657,Z1937,Z1937⟩,⟨(R u116 Z2700 116),Z6890,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4118 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1195,(R (R Z5144 u84 84) u117 117),Z1195,Z1195⟩,⟨Z2151,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2151,Z2151⟩,⟨(R u57 Z2938 57),Z7055,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4500 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1580 93),Z5258,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2254,(R (R Z5842 u63 63) u127 127),Z2254,Z2254⟩,⟨(R Z3315 u127 127),(R Z7254 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z675,(R (R (R Z4719 u63 63) u117 117) u127 127),Z675,Z675⟩,⟨Z1759,Z5474,Z1759,Z1759⟩,⟨(R (R Z2451 u109 109) u127 127),Z6753,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3615,Z7570,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1051 93),(R (R Z5028 u63 63) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1977,Z1977⟩,⟨(R u62 Z2777 62),(R Z6912 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z291,(R (R (R Z4188 u63 63) u84 84) u127 127),Z291,Z291⟩,⟨Z1228,(R (R Z5169 u84 84) u109 109),Z1228,Z1228⟩,⟨Z2180,Z5768,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4551 u63 63) u127 127),Z493,Z493⟩,⟨Z1639,Z5275,Z1639,Z1639⟩,⟨Z2280,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2280,Z2280⟩,⟨Z3382,(R (R Z7297 u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R Z4915 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1796,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1796,Z1796⟩,⟨(R Z2503 u80 80),(R Z6784 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3654,(R Z7623 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R (R Z5050 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u71 Z2023 71),Z5708,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z6967,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4334,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R Z5190 u84 84),Z1375,Z1375⟩,⟨Z2216,(R Z5790 u109 109),Z2216,Z2216⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7153 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4618 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1695 65),(R Z5299 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2354 62),(R (R Z6311 u28 28) u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,(R Z7417 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z774,(R (R Z4936 u63 63) u127 127),Z774,Z774⟩,⟨Z1829,Z5610,Z1829,Z1829⟩,⟨(R Z2581 u52 52),Z6818,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3694,Z7719,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5071 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2054,(R (R Z5728 u109 109) u117 117),Z2054,Z2054⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6997 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4452,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1487 93),Z5241,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2237,(R (R Z5816 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u62 Z3182 62),(R Z7198 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4669 u63 63) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1734,(R (R Z5442 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,⟨Z3521,(R (R Z7449 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4987 u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1866 u104 104),(R Z5634 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2640 116),Z6859,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3741,(R (R Z7749 u28 28) u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,Z7812,(R u1 Z13 1)⟩,⟨(R Z966 u84 84),Z5012,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1950,(R (R Z5662 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u116 Z2709 116),Z6894,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1200,(R Z5150 u84 84),Z1200,Z1200⟩,⟨Z2160,(R Z5753 u109 109),Z2160,Z2160⟩,⟨(R u57 Z2942 57),(R Z7069 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,(R (R Z4510 u63 63) u127 127),Z440,Z440⟩,⟨Z1585,Z5262,Z1585,Z1585⟩,⟨(R u12 Z2258 12),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩,⟨⟨Z683,(R (R Z4728 u63 63) u127 127),Z683,Z683⟩,⟨Z1763,(R Z5482 u109 109),Z1763,Z1763⟩,⟨Z2459,Z6758,Z2459,Z2459⟩,⟨Z3619,Z7587,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1078,(R Z5033 u109 109),Z1078,Z1078⟩,⟨(R u7 Z1987 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2786 62),Z6924,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z295,Z4207,Z295,Z295⟩,⟨(R Z1233 u84 84),(R (R Z5174 u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2187 u122 122),Z5776,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3022 57),(R Z7128 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4570,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5279,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2291 u76 76),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3388,(R Z7304 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),Z4924,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1813,Z5588,Z1813,Z1813⟩,⟨Z2507,(R (R Z6788 u80 80) u104 104),Z2507,Z2507⟩,⟨Z3663,(R Z7649 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3874,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1121 82),Z5054,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2038,Z5712,Z2038,Z2038⟩,⟨Z2832,Z6976,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z329 71),Z4350,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,Z5211,Z1386,Z1386⟩,⟨Z2221,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2221,Z2221⟩,⟨(R u116 Z3102 116),(R Z7163 u104 104),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4642 u109 109),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1703 65),Z5304,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2362 62),(R Z6495 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,(R (R Z7429 u80 80) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z811,Z4957,Z811,Z811⟩,⟨(R Z1842 u52 52),(R (R Z5616 u63 63) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2589 116),Z6831,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3710,(R Z7734 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4078,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1165 71),(R Z5096 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5734 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,Z7024,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),Z4471,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5245,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2241,(R Z5821 u109 109),Z2241,Z2241⟩,⟨(R u62 Z3193 62),Z7223,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z652,(R Z4677 u117 117),Z652,Z652⟩,⟨Z1740,Z5447,Z1740,Z1740⟩,⟨Z2408,Z6737,Z2408,Z2408⟩,⟨Z3530,(R (R Z7463 u80 80) u104 104),Z3530,Z3530⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4991,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1888,Z5638,Z1888,Z1888⟩,⟨(R u116 Z2645 116),Z6865,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3756,(R (R Z7754 u28 28) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R Z7823 u104 104),(R u1 Z17 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5016,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1968,Z5670,Z1968,Z1968⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6898,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z268,(R Z4150 u84 84),Z268,Z268⟩,⟨Z1206,(R Z5155 u84 84),Z1206,Z1206⟩,⟨Z2164,Z5758,Z2164,Z2164⟩,⟨(R u57 Z2947 57),(R Z7075 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4518,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨(R u12 Z2262 12),Z5854,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3337,Z7274,Z3337,Z3337⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4732 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1782,Z5492,Z1782,Z1782⟩,⟨(R Z2475 u64 64),Z6763,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3635,(R Z7591 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u18 18),(R Z5038 u117 117),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1995 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),(R Z6934 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4244,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R (R Z5179 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2196,(R (R Z5782 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u121 Z3046 121),Z7137,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,(R (R Z4586 u63 63) u127 127),Z535,Z535⟩,⟨(R u1 Z1663 1),(R (R Z5288 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2310,Z5959,Z2310,Z2310⟩,⟨Z3437,(R Z7353 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),Z4928,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,Z5595,Z1817,Z1817⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,(R Z7690 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3878,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1135 7),(R Z5060 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R (R Z5716 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2848,Z6984,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4367 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1390 u89 89),(R Z5218 u117 117),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2225,Z5800,Z2225,Z2225⟩,⟨(R u116 Z3114 116),(R Z7173 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1713,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1713,Z1713⟩,⟨(R u62 Z2368 62),Z6715,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3503,(R (R Z7439 u80 80) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4965 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u116 Z1847 116),Z5620,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u82 Z2599 82) 116),(R (R Z6843 u28 28) u104 104),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3716,(R Z7738 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z180,(R Z4090 u109 109),Z180,Z180⟩,⟨(R u71 Z1172 71),(R Z5120 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R Z5739 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z2905 116),Z7042,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z387,Z4478,Z387,Z387⟩,⟨(R (R Z1521 u26 26) u29 29),Z5249,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R u12 Z2246 12),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3207 126),Z7241,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,(R (R Z4689 u63 63) u127 127),Z657,Z657⟩,⟨Z1750,Z5457,Z1750,Z1750⟩,⟨(R Z2425 u63 63),Z6741,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3547,(R (R Z7469 u80 80) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z922,Z4995,Z922,Z922⟩,⟨(R Z1920 u117 117),(R Z5648 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2649 116),(R Z6874 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3760,(R (R Z7760 u28 28) u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,Z7837,(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5020 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z5678,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2741,Z6906,Z2741,Z2741⟩⟩,⟨⟨Z284,(R Z4170 u84 84),Z284,Z284⟩,⟨Z1217,(R Z5163 u84 84),Z1217,Z1217⟩,⟨Z2171,(R (R Z5764 u109 109) u117 117),Z2171,Z2171⟩,⟨(R u121 Z2961 121),(R Z7097 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,(R Z4539 u117 117),Z484,Z484⟩,⟨(R (R Z1629 u28 28) u64 64),Z5270,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2273,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2273,Z2273⟩,⟨Z3373,(R Z7284 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z705,(R Z4909 u84 84),Z705,Z705⟩,⟨Z1791,(R (R Z5498 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2481,(R Z6780 u80 80),Z2481,Z2481⟩,⟨Z3647,(R Z7596 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u18 18),Z5042,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2018 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),(R Z6939 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4252 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2209,Z5786,Z2209,Z2209⟩,⟨(R u121 Z3059 121),Z7145,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4594,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1675 1),Z5295,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2320,(R Z6043 u80 80),Z2320,Z2320⟩,⟨Z3445,Z7394,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),Z4932,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,Z5602,Z1822,Z1822⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7696 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5067 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2049,Z5723,Z2049,Z2049⟩,⟨Z2857,(R Z6992 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z337 7),Z4424,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1424 90),Z5236,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2232,(R (R Z5810 u63 63) u127 127),Z2232,Z2232⟩,⟨(R Z3120 u122 122),(R Z7194 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4659 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1725,Z5431,Z1725,Z1725⟩,⟨(R u126 Z2391 126),Z6723,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3510,(R (R Z7445 u28 28) u80 80),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z853 65),(R Z4983 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1854 116),(R Z5626 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2632,Z6853,Z2632,Z2632⟩,⟨Z3735,(R (R Z7743 u28 28) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4110,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1187,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1187,Z1187⟩,⟨(R u121 Z2125 121),Z5744,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2922 116),Z7046,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4488,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1574 u29 29),(R Z5254 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2250,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3303 126),(R Z7249 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z665,Z4698,Z665,Z665⟩,⟨Z1755,Z5467,Z1755,Z1755⟩,⟨Z2434,Z6745,Z2434,Z2434⟩,⟨Z3603,(R (R Z7482 u80 80) u104 104),Z3603,Z3603⟩⟩,⟨⟨Z935,(R (R Z5001 u63 63) u127 127),Z935,Z935⟩,⟨Z1924,(R (R Z5652 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u116 Z2694 116),Z6885,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3764,(R Z7767 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z7799,(R u1 Z6 1)⟩,⟨Z943,Z5009,Z943,Z943⟩,⟨Z1945,Z5658,Z1945,Z1945⟩,⟨(R u116 Z2703 116),(R Z6891 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4119 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z5146 u84 84),Z1197,Z1197⟩,⟨Z2154,Z5750,Z2154,Z2154⟩,⟨(R u57 Z2939 57),(R Z7058 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4502,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1581 93),Z5259,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u12 Z2255 12),(R Z5843 u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3317,(R Z7256 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z676,(R (R (R Z4720 u63 63) u117 117) u127 127),Z676,Z676⟩,⟨Z1760,Z5475,Z1760,Z1760⟩,⟨(R Z2452 u127 127),(R Z6754 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,Z7571,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1054 93),(R Z5029 u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),(R Z5689 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2780 62),Z6913,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z292,Z4196,Z292,Z292⟩,⟨(R Z1229 u84 84),(R (R Z5170 u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2183 u122 122),Z5772,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3018,Z7121,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z496 12),Z4554,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1650,(R (R Z5276 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2282,(R (R Z5867 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3384,(R Z7299 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4917 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,Z5506,Z1799,Z1799⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6785 u80 80),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3656,Z7627,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3866,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1114 82),(R Z5051 u117 117),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2024 u104 104),(R Z5709 u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2826,(R Z6972 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),(R Z4338 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1376,Z1376⟩,⟨Z2217,(R (R Z5792 u109 109) u117 117),Z2217,Z2217⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7154,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4619 u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1698 65),Z5300,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2356 62),(R (R Z6329 u80 80) u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3452,(R Z7419 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z775 12),Z4953,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1831,Z5611,Z1831,Z1831⟩,⟨(R (R Z2582 u18 18) u52 52),Z6821,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3696,(R Z7723 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4051 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,(R Z5730 u109 109),Z2055,Z2055⟩,⟨(R Z2876 u127 127),(R Z6998 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4466 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5242,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2238,(R Z5817 u109 109),Z2238,Z2238⟩,⟨(R u62 Z3183 62),(R Z7199 u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4670 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨Z2402,Z6732,Z2402,Z2402⟩,⟨Z3524,(R (R Z7450 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4988,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1871,Z5635,Z1871,Z1871⟩,⟨(R u116 Z2642 116),Z6860,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3750,(R Z7750 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,Z7814,(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R Z5013 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,Z5663,Z1955,Z1955⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6895,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1201,(R Z5151 u84 84),Z1201,Z1201⟩,⟨Z2161,Z5754,Z2161,Z2161⟩,⟨(R u57 Z2943 57),(R Z7071 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4511 u63 63) u127 127),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u93 Z1590 93),Z5263,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2259,Z5850,Z2259,Z2259⟩,⟨Z3328,(R Z7267 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z685,(R (R Z4729 u63 63) u127 127),Z685,Z685⟩,⟨Z1764,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1764,Z1764⟩,⟨Z2461,(R Z6759 u104 104),Z2461,Z2461⟩,⟨Z3620,(R Z7588 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5034 u109 109),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5693,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2787 62),Z6925,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z296,Z4208,Z296,Z296⟩,⟨(R Z1234 u84 84),(R Z5175 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2188 u122 122),Z5777,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3032 57),(R Z7130 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4575 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5282,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2292 u76 76),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4925,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1814,Z5589,Z1814,Z1814⟩,⟨(R u57 Z2509 57),(R Z6789 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,(R Z7651 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R (R Z5055 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,(R Z5713 u117 117),Z2041,Z2041⟩,⟨Z2837,(R Z6977 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z330 71),Z4358,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1387,Z5215,Z1387,Z1387⟩,⟨Z2222,Z5796,Z2222,Z2222⟩,⟨(R u116 Z3105 116),(R Z7166 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1704 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2364 62),Z6519,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3498,(R (R Z7434 u28 28) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1843 u52 52),(R Z5617 u109 109),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z6839 u28 28),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3712,(R Z7735 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4082,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1167 71),(R Z5100 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z5736,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7037,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4474,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1515 62),(R (R Z5246 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2242,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2242,Z2242⟩,⟨(R (R u62 Z3194 62) u64 64),Z7224,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z653,(R Z4679 u117 117),Z653,Z653⟩,⟨Z1743,Z5452,Z1743,Z1743⟩,⟨Z2412,(R Z6738 u28 28),Z2412,Z2412⟩,⟨Z3531,(R Z7464 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z917,Z4992,Z917,Z917⟩,⟨Z1893,Z5640,Z1893,Z1893⟩,⟨(R u116 Z2646 116),Z6866,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3757,(R Z7755 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R Z7824 u104 104),(R u1 Z18 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5017 u117 117),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1969,(R (R Z5671 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6900,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨Z269,(R Z4154 u84 84),Z269,Z269⟩,⟨Z1207,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1207,Z1207⟩,⟨Z2166,Z5759,Z2166,Z2166⟩,⟨(R u57 Z2948 57),(R (R Z7077 u80 80) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z473,(R Z4522 u109 109),Z473,Z473⟩,⟨Z1614,(R (R Z5267 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2269,(R (R Z5856 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3351,(R Z7278 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4904 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1787,(R (R Z5493 u63 63) u127 127),Z1787,Z1787⟩,⟨(R Z2477 u64 64),(R Z6764 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3642,(R (R Z7592 u28 28) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1099 u18 18),Z5039,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1996 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),(R Z6935 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4249 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,(R Z5180 u84 84),Z1355,Z1355⟩,⟨Z2198,(R Z5783 u117 117),Z2198,Z2198⟩,⟨(R u121 Z3047 121),Z7138,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z538,(R (R Z4587 u63 63) u127 127),Z538,Z538⟩,⟨(R u1 Z1666 1),(R Z5289 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2316,(R Z5969 u80 80),Z2316,Z2316⟩,⟨Z3439,(R Z7356 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),(R Z4929 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u121 Z2535 121),Z6807,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3672,(R (R Z7692 u28 28) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z5063 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2046,(R Z5717 u109 109),Z2046,Z2046⟩,⟨(R Z2849 u63 63),Z6985,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z334,(R (R Z4368 u63 63) u127 127),Z334,Z334⟩,⟨(R Z1391 u89 89),Z5219,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2226,(R (R Z5801 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u116 Z3115 116),(R Z7189 u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4650,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1720,Z5310,Z1720,Z1720⟩,⟨(R u126 Z2386 126),(R Z6716 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,(R Z7440 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4979,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1848,Z5622,Z1848,Z1848⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z6844 u28 28),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3718,(R Z7740 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4094,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5121 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5740,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2909 116),(R Z7043 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4480,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z5251,Z1553,Z1553⟩,⟨Z2247,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2247,Z2247⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7243 u104 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z660,(R (R Z4690 u63 63) u127 127),Z660,Z660⟩,⟨Z1751,Z5458,Z1751,Z1751⟩,⟨(R Z2426 u63 63),Z6742,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3550,(R Z7470 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z924,Z4997,Z924,Z924⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2655,Z6878,Z2655,Z2655⟩,⟨Z3761,(R (R Z7762 u28 28) u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,(R Z7843 u104 104),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),Z5022,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1974 u104 104),(R (R Z5679 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2744,(R Z6907 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z287,(R Z4178 u84 84),Z287,Z287⟩,⟨Z1222,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1222,Z1222⟩,⟨Z2173,(R Z5765 u109 109),Z2173,Z2173⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7100,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z485 90),Z4546,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5271,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2274,Z5860,Z2274,Z2274⟩,⟨Z3375,Z7287,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),(R Z4910 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1792,Z5500,Z1792,Z1792⟩,⟨Z2486,(R Z6781 u80 80),Z2486,Z2486⟩,⟨Z3649,Z7608,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1103 82),Z5044,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2019 71),Z5705,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),(R Z6942 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4318,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,(R (R Z5187 u84 84) u117 117),Z1372,Z1372⟩,⟨Z2210,(R (R Z5787 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u121 Z3060 121),Z7146,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4602,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1689 65),Z5296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2321,Z6127,Z2321,Z2321⟩,⟨Z3446,(R Z7411 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z764 12),(R Z4933 u117 117),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1823,Z5605,Z1823,Z1823⟩,⟨(R u121 Z2548 121),(R Z6813 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7708,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5068 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2050,(R (R Z5724 u63 63) u127 127),Z2050,Z2050⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6993 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4434,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z5237,Z1427,Z1427⟩,⟨Z2233,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2233,Z2233⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7195 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z599,Z4663,Z599,Z599⟩,⟨Z1726,Z5432,Z1726,Z1726⟩,⟨(R u126 Z2393 126),Z6724,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,(R (R Z7446 u28 28) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),Z4984,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1858 116),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2634 u52 52),Z6856,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3737,(R Z7744 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,⟨Z1189,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1189,Z1189⟩,⟨(R Z2131 u109 109),(R (R Z5746 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2928 u104 104),(R Z7048 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z415 65),Z4490,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5255,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u12 Z2251 12),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3304 126),(R Z7250 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z666,(R (R Z4706 u63 63) u127 127),Z666,Z666⟩,⟨Z1756,Z5471,Z1756,Z1756⟩,⟨(R (R Z2448 u109 109) u127 127),Z6747,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3610,(R Z7483 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z938,Z5002,Z938,Z938⟩,⟨Z1925,Z5654,Z1925,Z1925⟩,⟨(R u116 Z2695 116),(R Z6886 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3775,Z7772,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R Z7808 u104 104),(R u1 Z7 1)⟩,⟨Z958,Z5010,Z958,Z958⟩,⟨Z1948,(R Z5659 u117 117),Z1948,Z1948⟩,⟨(R u116 Z2704 116),Z6892,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4121 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1198,Z1198⟩,⟨Z2157,(R (R Z5751 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u57 Z2940 57),Z7061,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1582 93),(R Z5260 u109 109),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2256,(R (R Z5846 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3318,Z7261,Z3318,Z3318⟩⟩,⟨⟨Z677,(R (R Z4726 u63 63) u127 127),Z677,Z677⟩,⟨Z1761,Z5478,Z1761,Z1761⟩,⟨(R (R Z2453 u109 109) u127 127),Z6756,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3617,(R Z7578 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R Z5030 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),Z5690,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2781 62),Z6919,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z293,Z4204,Z293,Z293⟩,⟨(R Z1230 u84 84),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2185 u122 122),(R (R Z5773 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3020 57),(R Z7123 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4562,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5277 u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2285,(R (R Z5868 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3385,(R Z7300 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,(R (R Z5507 u63 63) u127 127),Z1805,Z1805⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6786 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3658,(R Z7633 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1115 82),(R Z5052 u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2033,Z5710,Z2033,Z2033⟩,⟨Z2828,Z6974,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),Z4342,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1377,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1377,Z1377⟩,⟨Z2219,(R Z5793 u109 109),Z2219,Z2219⟩,⟨(R (R Z3094 u28 28) u64 64),Z7157,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4620 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1700 65),Z5301,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2358 62),(R Z6335 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,(R Z7420 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z776 12),Z4954,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1833,Z5614,Z1833,Z1833⟩,⟨(R (R Z2584 u18 18) u52 52),Z6826,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3707,Z7727,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,⟨(R u71 Z1161 71),(R Z5092 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2083,Z2083⟩,⟨(R (R Z2877 u117 117) u127 127),Z7005,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4467 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5243 u117 117),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2239,(R (R Z5819 u109 109) u117 117),Z2239,Z2239⟩,⟨(R u62 Z3191 62),(R Z7217 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4671 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1736,Z5444,Z1736,Z1736⟩,⟨Z2403,(R Z6733 u80 80),Z2403,Z2403⟩,⟨Z3525,(R (R Z7452 u28 28) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4989,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1879,Z5636,Z1879,Z1879⟩,⟨(R u116 Z2643 116),Z6862,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3753,(R Z7751 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z7819,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),Z5014,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z5665,Z1957,Z1957⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6896 u104 104),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨Z247,(R Z4142 u84 84),Z247,Z247⟩,⟨Z1202,(R (R Z5153 u84 84) u117 117),Z1202,Z1202⟩,⟨Z2162,Z5755,Z2162,Z2162⟩,⟨(R u57 Z2945 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4512 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u93 Z1591 93),(R Z5264 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u12 Z2260 12),(R (R Z5851 u63 63) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3333,Z7268,Z3333,Z3333⟩⟩,⟨⟨Z687,(R (R Z4730 u63 63) u127 127),Z687,Z687⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨Z2463,Z6760,Z2463,Z2463⟩,⟨Z3632,(R Z7589 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1084,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1084,Z1084⟩,⟨(R u7 Z1992 7),(R Z5694 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),Z6928,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z297,Z4214,Z297,Z297⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5176 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2189,(R (R Z5778 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u57 Z3033 57),(R (R Z7132 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R Z4576 u117 117),Z519,Z519⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5284 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2293 u76 76),(R (R Z5872 u63 63) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3425,(R Z7333 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4926,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1815,Z5591,Z1815,Z1815⟩,⟨(R u57 Z2512 57),(R Z6790 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,(R Z7688 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3876,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1129,(R (R Z5056 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2042,Z5714,Z2042,Z2042⟩,⟨Z2838,Z6978,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z331 71),Z4362,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1388 u89 89),Z5216,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2223,(R Z5798 u117 117),Z2223,Z2223⟩,⟨(R u116 Z3106 116),Z7167,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1706,(R Z5307 u117 117),Z1706,Z1706⟩,⟨(R u62 Z2365 62),Z6529,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3500,(R Z7436 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z825 1),Z4960,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1844 u52 52),Z5618,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u82 Z2596 82),(R Z6840 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3713,(R (R Z7736 u28 28) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4086,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1169 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7038 u80 80),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4475,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1516 62),Z5247,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2243,(R (R Z5824 u109 109) u117 117),Z2243,Z2243⟩,⟨(R u126 Z3201 126),(R Z7238 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,(R Z4680 u117 117),Z654,Z654⟩,⟨Z1746,(R (R Z5453 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2414,Z6739,Z2414,Z2414⟩,⟨Z3534,(R Z7465 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z919,Z4993,Z919,Z919⟩,⟨Z1894,(R (R Z5642 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u116 Z2647 116),(R Z6869 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3758,(R Z7756 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3808,Z7827,(R u65 Z19 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5018,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1971 u104 104),Z5673,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2735,(R Z6902 u80 80),Z2735,Z2735⟩⟩,⟨⟨Z270,(R Z4162 u84 84),Z270,Z270⟩,⟨Z1210,(R Z5158 u84 84),Z1210,Z1210⟩,⟨Z2167,(R (R Z5760 u63 63) u127 127),Z2167,Z2167⟩,⟨(R u121 Z2955 121),(R Z7078 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4534,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1620,Z5268,Z1620,Z1620⟩,⟨Z2270,(R Z5857 u117 117),Z2270,Z2270⟩,⟨Z3353,Z7280,Z3353,Z3353⟩⟩,⟨⟨(R Z703 u94 94),(R Z4906 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1788,Z5494,Z1788,Z1788⟩,⟨(R Z2479 u64 64),(R Z6769 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3644,(R Z7593 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,Z5040,Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R Z5702 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2812 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4250 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5181 u84 84),Z1358,Z1358⟩,⟨Z2204,(R Z5784 u117 117),Z2204,Z2204⟩,⟨(R u121 Z3048 121),(R Z7140 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4588 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1672 1),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2318,Z6029,Z2318,Z2318⟩,⟨Z3441,Z7379,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),Z4930,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R (R Z5597 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3674,(R Z7693 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5064 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,Z5718,Z2047,Z2047⟩,⟨(R Z2850 u63 63),Z6986,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4422,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1393 u89 89),(R (R Z5221 u63 63) u127 127),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2228,Z5804,Z2228,Z2228⟩,⟨Z3116,(R Z7191 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4654,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1723,(R (R Z5311 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u126 Z2388 126),Z6718,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,(R Z7441 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4980,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u116 Z1852 116),(R (R Z5624 u63 63) u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u82 Z2605 82),(R Z6845 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3719,(R Z7741 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4098,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R Z5124 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z5741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z2911 116),Z7044,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4485,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1558,Z5252,Z1558,Z1558⟩,⟨Z2248,(R (R Z5832 u109 109) u117 117),Z2248,Z2248⟩,⟨(R u126 Z3301 126),Z7244,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z663,(R (R Z4691 u63 63) u127 127),Z663,Z663⟩,⟨Z1752,Z5462,Z1752,Z1752⟩,⟨(R Z2427 u63 63),(R Z6743 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3572,(R (R Z7474 u80 80) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z926,Z4999,Z926,Z926⟩,⟨(R (R Z1922 u109 109) u117 117),Z5650,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2665,Z6882,Z2665,Z2665⟩,⟨Z3762,(R Z7763 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7845 u104 104),(R u65 Z23 65)⟩,⟨Z1046,Z5023,Z1046,Z1046⟩,⟨Z1975,(R Z5680 u109 109),Z1975,Z1975⟩,⟨Z2772,Z6909,Z2772,Z2772⟩⟩,⟨⟨Z288,(R (R (R Z4186 u63 63) u84 84) u127 127),Z288,Z288⟩,⟨Z1223,(R (R Z5165 u84 84) u109 109),Z1223,Z1223⟩,⟨Z2175,(R Z5766 u109 109),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7102 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4548,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5273 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2276,(R (R Z5861 u63 63) u127 127),Z2276,Z2276⟩,⟨Z3376,(R Z7294 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4913 u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1793,(R (R Z5502 u63 63) u127 127),Z1793,Z1793⟩,⟨(R Z2501 u104 104),(R Z6782 u80 80),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3651,Z7609,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1108 82),(R (R Z5046 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2021 71),(R (R Z5706 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),(R Z6961 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,(R (R Z5188 u84 84) u117 117),Z1373,Z1373⟩,⟨Z2212,(R (R Z5788 u63 63) u127 127),Z2212,Z2212⟩,⟨(R Z3069 u127 127),(R Z7147 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z545,Z4610,Z545,Z545⟩,⟨(R u65 Z1692 65),(R (R Z5297 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2348,(R Z6305 u80 80),Z2348,Z2348⟩,⟨Z3447,(R (R Z7413 u28 28) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z770 12),Z4934,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1825,(R (R Z5607 u63 63) u127 127),Z1825,Z1825⟩,⟨(R Z2556 u117 117),Z6814,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,Z7709,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z5725 u109 109),Z2052,Z2052⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6995 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4442,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1433 90),Z5238,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2234,Z5814,Z2234,Z2234⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7196 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z620 u29 29),Z4666,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1729,Z5434,Z1729,Z1729⟩,⟨(R u126 Z2394 126),Z6725,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3515,(R (R Z7447 u28 28) u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4985,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u116 Z1860 116),Z5632,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2635 u52 52),Z6857,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3738,(R Z7745 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4114,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z5140 u84 84) u109 109),Z1193,Z1193⟩,⟨Z2136,(R Z5747 u117 117),Z2136,Z2136⟩,⟨(R u57 Z2935 57),Z7049,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4491,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u63 63),Z5256,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2252 12),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3305 126),(R (R Z7252 u28 28) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z667,(R (R Z4707 u63 63) u127 127),Z667,Z667⟩,⟨Z1757,(R (R Z5472 u63 63) u127 127),Z1757,Z1757⟩,⟨(R Z2449 u109 109),(R Z6749 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3611,(R Z7485 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z940,Z5006,Z940,Z940⟩,⟨Z1928,(R Z5655 u109 109),Z1928,Z1928⟩,⟨(R u116 Z2697 116),Z6888,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3776,Z7778,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36532 ok36532)
