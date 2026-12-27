import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265123215508996046876) (lf 57349) (lf 57349)) (node (lf 35738356260897) (lf 125358016593996) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029808136231) (lf 855785094605422618) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 85232590831888008332066826) (lf 954857686116761644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663051) (lf 1117012562409242714) (lf 1663051) (lf 1663051)) (node (lf 1126035161941164210) (lf 7010528450110397169700) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 12482723851)) (node (node (lf 3691307043) (lf 1008906378532274230) (lf 3691307043) (lf 3691307043)) (node (lf 14295916741) (lf 693636807732150284) (lf 14295916741) (lf 14295916741)) (node (lf 3350935) (lf 999903577189630000) (lf 3350935) (lf 3350935)) (lf 100062672109592)) (node (node (lf 1499191) (lf 7822338327135587500096) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 82466593570838) (lf 14832803997) (lf 14832803997)) (node (lf 3408193) (lf 1044943972181082182) (lf 3408193) (lf 3408193)) (lf 7527046286976412385308))) (node (node (node (lf 581639) (lf 126454307012636) (lf 581639) (lf 581639)) (node (lf 5570617411) (lf 981901274113589332) (lf 5570617411) (lf 5570617411)) (node (lf 136904835916005) (lf 999889283538255904) (lf 136904835916005) (lf 136904835916005)) (lf 3473785)) (node (node (lf 51129505521677) (lf 8412724198492798189612) (lf 51129505521677) (lf 51129505521677)) (node (lf 59928820162629) (lf 16643981418) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781943) (lf 8191327236412815376420) (lf 16577781943) (lf 16577781943)) (lf 14227767307)) (node (node (lf 90067113590792198824411146) (lf 9150611981338590085174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526963769431) (lf 891797393312530444) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 909831590682116158) (lf 3211543) (lf 3211543)) (lf 1035933474257109016)) (node (node (lf 135801968320663) (lf 1026926274868330560) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 8191102048734865047574) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 1044957166723465310) (lf 3195211) (lf 3195211)) (lf 8412535038512355262492))) (node (node (node (lf 1466515) (lf 837764094462738476) (lf 1466515) (lf 1466515)) (node (lf 55531042021381) (lf 136353669906516) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315693645) (lf 5369102368) (lf 7315693645) (lf 7315693645)) (lf 3473791)) (node (node (lf 35736342749209) (lf 7822257256844736544822) (lf 35736342749209) (lf 35736342749209)) (node (lf 7449731143) (lf 137999044952090) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315186360) (lf 7305766428382346068006) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 774704900767711256)) (node (node (lf 90673421238059478307602444) (lf 918836585679126586) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12765570287955625000986) (lf 855777391849848844) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3490077) (lf 108864000081990) (lf 3490077) (lf 3490077)) (lf 1035944469373550616)) (node (node (lf 11584834534455804051498) (lf 126456722931776) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6913040483) (lf 101165136986134) (lf 6913040483) (lf 6913040483)) (lf 3424599) (lf 7822284264148849655836))) (node (node (node (lf 84022336846697872777953286) (lf 105564659515436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027664488512300269574) (lf 1117019159478976598) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974931) (lf 1044939574134423584) (lf 974931) (lf 974931)) (lf 1026906483658555403)) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 111058526748720) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 972878685991010346) (lf 1941725) (lf 1941725)) (lf 918828887084204056)) (node (node (lf 1466419) (lf 8265123232001670463546) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 12348932108) (lf 6241869853) (lf 6241869853)) (node (lf 3424567) (lf 8560172060188781084734) (lf 3424567) (lf 3424567)) (lf 1026943867054456856)) (node (node (lf 4094009373) (lf 112157300277324) (lf 4094009373) (lf 4094009373)) (node (lf 107598678076773038304280612) (lf 1044917583902015510) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440993) (lf 9150503880653881835548)))) (node (node (node (node (lf 548875) (lf 119857237147676) (lf 548875) (lf 548875)) (node (lf 1441187618913386528) (lf 13691076684) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 127008828350631) (lf 7969885237237047148570) (lf 127008828350631) (lf 127008828350631)) (lf 3285391)) (node (node (lf 120409073885339) (lf 1008900880974135340) (lf 120409073885339) (lf 120409073885339)) (node (lf 120410282221763) (lf 1035951066711900256) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 855774093315014692) (lf 2023543) (lf 2023543)) (lf 1008911876090232843)) (node (node (lf 12215181474) (lf 12214517814) (lf 12215181474) (lf 12215181474)) (node (lf 52232775721031) (lf 82466593488908) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 972886377069330480) (lf 3383707) (lf 3383707)) (lf 102260353220632)) (node (node (lf 11437512784544503578646) (lf 918839884214009920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338139) (lf 972859988789952534) (lf 6510338139) (lf 6510338139)) (node (lf 3522881) (lf 8560289158177139441734) (lf 3522881) (lf 3522881)) (lf 8264916049926136627228))) (node (node (node (lf 614411) (lf 6863008545114027376684) (lf 614411) (lf 614411)) (node (lf 15235326147) (lf 8486511196778003169364) (lf 15235326147) (lf 15235326147)) (node (lf 136355080093924) (lf 855775192826560544) (lf 136355080093924) (lf 136355080093924)) (lf 3219847)) (node (node (lf 10478164998020038606860) (lf 9150593961442522431532) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 120960038027460) (lf 138001460477964) (lf 120960038027460) (lf 120960038027460)) (node (lf 1693419988264583272) (lf 855775192826642470) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008926169741606923)) (node (node (lf 12483657899) (lf 7527136375461634375738) (lf 12483657899) (lf 12483657899)) (node (lf 53332287332377) (lf 3221487628) (lf 53332287332377) (lf 53332287332377)) (node (lf 3424537) (lf 1044939579503476798) (lf 3424537) (lf 3424537)) (lf 954875276826345496)) (node (node (lf 9076626847213796245654) (lf 8265123235300205346880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 882787994900496406) (lf 53332689952801) (lf 53332689952801)) (lf 3211601) (lf 7084387479601361141788))) (node (node (node (lf 14161240211) (lf 8486340038001930223660) (lf 14161240211) (lf 14161240211)) (node (lf 13758931139) (lf 119853881704534) (lf 13758931139) (lf 13758931139)) (node (lf 15906676909) (lf 104465953177632) (lf 15906676909) (lf 15906676909)) (lf 105557411430411)) (node (node (lf 53330676293661) (lf 8412553067204515938358) (lf 53330676293661) (lf 53330676293661)) (node (lf 1513262256791076940) (lf 138001460477984) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2056411) (lf 8560145025396877279270) (lf 2056411) (lf 2056411)) (lf 918820090991050776)) (node (node (lf 15839109290) (lf 8043735281518988918842) (lf 15839109290) (lf 15839109290)) (node (lf 122610379350171) (lf 93465870680076) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277089) (lf 111063023337546) (lf 3277089) (lf 3277089)) (lf 119852807929880)) (node (node (lf 11584834533905444192282) (lf 136352327729216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181492323) (lf 7969849206241004863510) (lf 7181492323) (lf 7181492323)) (lf 3440987) (lf 8412580074508629049372))) (node (node (node (lf 12215050386) (lf 8043699245025388494892) (lf 12215050386) (lf 12215050386)) (node (lf 15503777987) (lf 8412724223781565628506) (lf 15503777987) (lf 15503777987)) (node (lf 679987) (lf 1044943972181000224) (lf 679987) (lf 679987)) (lf 918828887084204039)) (node (node (lf 15235113123) (lf 8265060179407863906358) (lf 15235113123) (lf 15235113123)) (node (lf 14698569875) (lf 122058139672670) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652350) (lf 855777393057972266) (lf 210014640652350) (lf 210014640652350)) (lf 1008900880973791256)) (node (node (lf 1532083) (lf 119859250413626) (lf 1532083) (lf 1532083)) (node (lf 6241820749) (lf 1044939574134423564) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 972881979022901310) (lf 3391803) (lf 3391803)) (lf 1035953265466703896)) (node (node (lf 4362592315) (lf 8412697194487219961932) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 1044917584304865302) (lf 130307497681061) (lf 130307497681061)) (lf 3375461) (lf 8412670146501176623132)))) (node (node (node (node (lf 1597587) (lf 1008892085552283676) (lf 1597587) (lf 1597587)) (node (lf 140750441922744) (lf 1026937269984608340) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076843046387410583718) (lf 1044919782925271066) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391859)) (node (node (lf 119859250954395) (lf 11543429164) (lf 119859250954395) (lf 119859250954395)) (node (lf 119860459299010) (lf 1117015860944126048) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147447) (lf 1044936279626416164) (lf 8121147447) (lf 8121147447)) (lf 1116998268757737479)) (node (node (lf 3288653861) (lf 9150566945342316298294) (lf 3288653861) (lf 3288653861)) (node (lf 52232641372183) (lf 909809593067159564) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 122052099571760) (lf 3260685) (lf 3260685)) (lf 102261695397912)) (node (node (lf 105015777091751) (lf 8043735284817523802176) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087631) (lf 7010501420816051503126) (lf 6376087631) (lf 6376087631)) (node (lf 3227973) (lf 8560262138778398425162) (lf 3227973) (lf 3227973)) (lf 94568469331996))) (node (node (node (lf 9887797121270128132100) (lf 8043600165833586163756) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 14161633475) (lf 1026937270387376212) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164705535475786) (lf 1044926379994693664) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3441021)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 129757137707204) (lf 1130494776270176282) (lf 129757137707204) (lf 129757137707204)) (node (lf 141303956299993) (lf 891813892429758502) (lf 141303956299993) (lf 141303956299993)) (lf 14630469643)) (node (node (lf 26941055131685) (lf 8265006138411358617658) (lf 26941055131685) (lf 26941055131685)) (node (lf 136904298930389) (lf 101166075904012) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195163) (lf 107764488208452) (lf 3195163) (lf 3195163)) (lf 1026932871938015256)) (node (node (lf 16711622839) (lf 9150566950839874437184) (lf 16711622839) (lf 16711622839)) (node (lf 12986944727638820388896) (lf 999881586956959766) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375445) (lf 8043618171436002656284))) (node (node (node (lf 14228357266) (lf 7527136367765052981292) (lf 14228357266) (lf 14228357266)) (node (lf 125907840311491) (lf 123152416637014) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960527) (lf 12348686368) (lf 7449960527) (lf 7449960527)) (lf 819740897712504843)) (node (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 5839167571) (lf 138004279394336) (lf 5839167571) (lf 5839167571)) (node (lf 892989) (lf 1044926379995037734) (lf 892989) (lf 892989)) (lf 1008892084880637976)) (node (node (lf 3288719399) (lf 954865382698156090) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675162) (lf 127550328537100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 12348932176) (lf 3244331) (lf 3244331)) (lf 7114244120)) (node (node (lf 1126004372998078618) (lf 8412670172889455689804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007363) (lf 882787995705966614) (lf 15504007363) (lf 15504007363)) (lf 3178845) (lf 9150449837458353291292))) (node (node (node (lf 12215050386) (lf 918828889097732140) (lf 12215050386) (lf 12215050386)) (node (lf 15638143175) (lf 9150593986731289870426) (lf 15638143175) (lf 15638143175)) (node (lf 2023635) (lf 999917870841004064) (lf 2023635) (lf 2023635)) (lf 981879282806915079)) (node (node (lf 6778363941) (lf 9150503894947532996662) (lf 6778363941) (lf 6778363941)) (node (lf 51133264076869) (lf 138001460625470) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018049) (lf 118759604551728) (lf 17249018049) (lf 17249018049)) (lf 11543085080)) (node (node (lf 12282388643) (lf 123157785346106) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 999910174259494924) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 8560262132181328658494) (lf 3522875) (lf 3522875)) (lf 15435874328)) (node (node (lf 4228309023) (lf 9150566957436944203852) (lf 4228309023) (lf 4228309023)) (node (lf 1062977070778040484) (lf 882790193923620890) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3506533) (lf 9150539909450900865052)))) (node (node (node (node (lf 4630618117) (lf 1026906484061798428) (lf 4630618117) (lf 4630618117)) (node (lf 4765294659) (lf 1117009263874195540) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 90163174998048) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 18143888236557) (lf 8486484153190006341676) (lf 18143888236557) (lf 18143888236557)) (node (lf 59928820162635) (lf 1117018059967381604) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986798647) (lf 7969849213937586257956) (lf 7986798647) (lf 7986798647)) (lf 13690830855)) (node (node (lf 162734700625956) (lf 123157516910646) (lf 162734700625956) (lf 162734700625956)) (node (lf 1777753) (lf 1044917583901540364) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1044957166320730160) (lf 3244303) (lf 3244303)) (lf 105558888153112)) (node (node (lf 135802102669479) (lf 116561118134336) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034212570) (lf 828753600967917590) (lf 15034212570) (lf 15034212570)) (node (lf 3260743) (lf 118754638495824) (lf 3260743) (lf 3260743)) (lf 7527091322972686172188))) (node (node (node (lf 1812127763) (lf 9150404810258172526636) (lf 1812127763) (lf 1812127763)) (node (lf 55530505150531) (lf 126458065109076) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941613) (lf 104457765781536) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 2080595991) (lf 1116987273641803820) (lf 2080595991) (lf 2080595991)) (node (lf 7449747535) (lf 1130512368456482842) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185273) (lf 999900283486847014) (lf 141303956185273) (lf 141303956185273)) (lf 15301640203)) (node (node (lf 26941055082509) (lf 105565599039546) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 999889283538255884) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 108863999836230) (lf 3375389) (lf 3375389)) (lf 116554004594712)) (node (node (lf 1531963) (lf 123158187999296) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 101165136740374) (lf 140752589668572) (lf 140752589668572)) (lf 3490133) (lf 837755299711893532))) (node (node (node (lf 47830836387863) (lf 8265006130714777223212) (lf 47830836387863) (lf 47830836387863)) (node (lf 15369674949) (lf 15301640278) (lf 15369674949) (lf 15369674949)) (node (lf 13503516619794991923246) (lf 12348932128) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954848888546885639)) (node (node (lf 11208532131) (lf 8265006136212335362102) (lf 11208532131) (lf 11208532131)) (node (lf 6107619411) (lf 1130507971483648042) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 999890384124100646) (lf 2056429) (lf 2056429)) (lf 10469212184)) (node (node (lf 7449468971) (lf 1008908577555529786) (lf 7449468971) (lf 7449468971)) (node (lf 1810525) (lf 12348686348) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 1044957171689521246) (lf 3457325) (lf 3457325)) (lf 1026940568519524376)) (node (node (lf 4094124077) (lf 9150539935839179931724) (lf 4094124077) (lf 4094124077)) (node (lf 59930430971973) (lf 8560181045397803286550) (lf 59930430971973) (lf 59930430971973)) (lf 3318163) (lf 8265060165114212745244))) (node (node (node (lf 153937533730841) (lf 8043735273822407524396) (lf 153937533730841) (lf 153937533730841)) (node (lf 1777861) (lf 9150612001129799385178) (lf 1777861) (lf 1777861)) (node (lf 2056371) (lf 828753601907441700) (lf 2056371) (lf 2056371)) (lf 981884780365135883)) (node (node (lf 15369281699) (lf 8486457137089800208438) (lf 15369281699) (lf 15369281699)) (node (lf 12544308438262509879364) (lf 138004279394384) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3195139) (lf 891817184522125360) (lf 3195139) (lf 3195139)) (lf 954863182198259736)) (node (node (lf 1515699) (lf 1035930175990972474) (lf 1515699) (lf 1515699)) (node (lf 15101305045) (lf 828747003898052630) (lf 15101305045) (lf 15101305045)) (node (lf 3277119) (lf 909835981749305414) (lf 3277119) (lf 3277119)) (lf 16643981336)) (node (node (lf 12886466746) (lf 123158993305676) (lf 12886466746) (lf 12886466746)) (node (lf 1892455) (lf 1044919782924877850) (lf 1892455) (lf 1892455)) (lf 3424615) (lf 1035913683047989276))))) (node (node (node (node (node (lf 155653) (lf 8412697168098940895260) (lf 155653) (lf 155653)) (node (lf 35738356162593) (lf 9150611993433217990732) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 909828290133966874) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457387)) (node (node (lf 85232590957989897410068490) (lf 116559775957036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979623499) (lf 136354072559706) (lf 58829979623499) (lf 58829979623499)) (node (lf 991349) (lf 765702101975515172) (lf 991349) (lf 991349)) (lf 954868679756480519)) (node (node (lf 6912663591) (lf 1026920777310191670) (lf 6912663591) (lf 6912663591)) (node (lf 14832836821) (lf 82465519747084) (lf 14832836821) (lf 14832836821)) (node (lf 3449251) (lf 1044939574134423600) (lf 3449251) (lf 3449251)) (lf 12214255640)) (node (node (lf 34638307581975) (lf 918839882871832640) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 101165136347158) (lf 14832738461) (lf 14832738461)) (node (lf 3440961) (lf 8191327255104513048646) (lf 3440961) (lf 3440961)) (lf 7822194192156302082076))) (node (node (node (lf 106507) (lf 10469851164) (lf 106507) (lf 106507)) (node (lf 13356277955) (lf 119860995244116) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 1044925280483049504) (lf 15638257893) (lf 15638257893)) (lf 3506553)) (node (node (lf 10478020867438799962124) (lf 8486511174787770613804) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 44535388872717) (lf 16844587020) (lf 44535388872717) (lf 44535388872717)) (node (lf 136356019617974) (lf 8560262117887677497380) (lf 136356019617974) (lf 136356019617974)) (lf 123151745466379)) (node (node (lf 90068884478223274941366282) (lf 126456051843126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287348761) (lf 909811792090447884) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 104465953325118) (lf 3227927) (lf 3227927)) (lf 105560230330392)) (node (node (lf 7010591510958326464662) (lf 105560230510656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690051105) (lf 8560036930209727168534) (lf 53332690051105) (lf 53332690051105)) (lf 3244363) (lf 819740901202378780))) (node (node (node (lf 1728659) (lf 8043618180232095678508) (lf 1728659) (lf 1728659)) (node (lf 11953868503918561476612) (lf 1008926169741606998) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315693613) (lf 122052099309600) (lf 7315693613) (lf 7315693613)) (lf 3506559)) (node (node (lf 53328528793625) (lf 837769592020877366) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449862223) (lf 138000118136864) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315055288) (lf 855775194034716710) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 819740897712504856)) (node (node (lf 130303739125925) (lf 112162668904506) (lf 130303739125925) (lf 130303739125925)) (node (lf 12765570287955624935450) (lf 909820588183601164) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3522845) (lf 111063023091786) (lf 3522845) (lf 3522845)) (lf 116555346771992)) (node (node (lf 11584834534455804051482) (lf 9150620994035402981440) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 7181475939) (lf 7231979443291280621590) (lf 7181475939) (lf 7181475939)) (lf 3490135) (lf 864776896133988380))) (node (node (node (lf 84023517438318590189256710) (lf 9150449846254446313516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12027736546106338197510) (lf 868438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 1044942872669356064) (lf 974899) (lf 974899)) (lf 85769020735499)) (node (node (lf 12013854883) (lf 9150449851752004452406) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 138002265882672) (lf 14295916739) (lf 14295916739)) (node (lf 140754267504860) (lf 1044936280029069354) (lf 140754267504860) (lf 140754267504860)) (lf 954857684640038936)) (node (node (lf 3959873587) (lf 8412697184591615311930) (lf 3959873587) (lf 3959873587)) (node (lf 6510321749) (lf 882809985133166604) (lf 6510321749) (lf 6510321749)) (node (lf 3473719) (lf 7969885257028256448574) (lf 3473719) (lf 3473719)) (lf 1035951066443415576)) (node (node (lf 11658630518499585654812) (lf 13690912844) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 107598678058756990325784612) (lf 82470754713622) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490145) (lf 954848888681562140)))) (node (node (node (node (lf 548883) (lf 9150566931048665137180) (lf 548883) (lf 548883)) (node (lf 141300197744825) (lf 1117004865827848268) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108013067185963206) (lf 8560181047596826542106) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3342703)) (node (node (lf 120409073868947) (lf 1026915279752052780) (lf 120409073868947) (lf 120409073868947)) (node (lf 119860459299010) (lf 126458870415456) (lf 119860459299010) (lf 119860459299010)) (node (lf 991351) (lf 90165322580004) (lf 991351) (lf 991351)) (lf 1026926274868150283)) (node (node (lf 15436406946) (lf 1116992771199778870) (lf 15436406946) (lf 15436406946)) (node (lf 52232775720983) (lf 101165136265228) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 999907975236206640) (lf 3178765) (lf 3178765)) (lf 981886979388424216)) (node (node (lf 11437512780695877238806) (lf 112163071557696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338135) (lf 999881586956828694) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 999907976310145094) (lf 3547567) (lf 3547567)) (lf 8412490002516081475612))) (node (node (node (lf 42334217805837) (lf 7084369473998944649260) (lf 42334217805837) (lf 42334217805837)) (node (lf 13624729795) (lf 1008922871877861460) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084331) (lf 91264834125856) (lf 61030211084331) (lf 61030211084331)) (lf 3375485)) (node (node (lf 10478164998020239958028) (lf 8486529189186280128556) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 129756131049668) (lf 138003608223756) (lf 129756131049668) (lf 129756131049668)) (node (lf 1693419988264583256) (lf 91264834207782) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026940568519524363)) (node (node (lf 102266125508770) (lf 7822284280641524072506) (lf 102266125508770) (lf 102266125508770)) (node (lf 66526426865689) (lf 12348293132) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490073) (lf 104465953570878) (lf 3490073) (lf 3490073)) (lf 112155958018072)) (node (node (lf 9076653869361651826838) (lf 8412697187890150195264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287299617) (lf 891795194289455126) (lf 53332287299617) (lf 53332287299617)) (lf 3244369) (lf 7527109337371195686940))) (node (node (node (lf 1286291) (lf 837764095804915756) (lf 1286291) (lf 1286291)) (node (lf 14295802051) (lf 14630469718) (lf 14295802051) (lf 14295802051)) (node (lf 15906480301) (lf 107764488110112) (lf 15906480301) (lf 15906480301)) (lf 123151744958475)) (node (node (lf 53330676293657) (lf 8486340043499488362550) (lf 53330676293657) (lf 53330676293657)) (node (lf 184724396580942) (lf 138002265882656) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056379) (lf 8191246172719034187814) (lf 2056379) (lf 2056379)) (lf 954848888546885656)) (node (node (lf 129753983303844) (lf 8265096210403906191418) (lf 129753983303844) (lf 129753983303844)) (node (lf 122610245066907) (lf 12348424204) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 118759604551760) (lf 3309863) (lf 3309863)) (lf 123151745466392)) (node (node (lf 105015911276699) (lf 954875276960628812) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 8191210135125922136086) (lf 15504023779) (lf 15504023779)) (lf 3473755) (lf 8486367050803601473564))) (node (node (node (lf 1237138) (lf 8265060173910305767468) (lf 1237138) (lf 1237138)) (node (lf 15436669122) (lf 8486511200076538052698) (lf 15436669122) (lf 15436669122)) (node (lf 13651122103079349665842) (lf 1044946171204288544) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 918828887084204043)) (node (node (lf 8338730055520019054755) (lf 8412634131997808754742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981901281160872082) (lf 138004280049768) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 210014640521278) (lf 104465953177648) (lf 210014640521278) (lf 210014640521278)) (lf 1026915279751708696)) (node (node (lf 1466531) (lf 9150566947541339553850) (lf 1466531) (lf 1466531)) (node (lf 6241820701) (lf 909835981346619404) (lf 6241820701) (lf 6241820701)) (node (lf 3440955) (lf 999903577189777470) (lf 3440955) (lf 3440955)) (lf 125351439925272)) (node (node (lf 4362592311) (lf 8486484170782192386124) (lf 4362592311) (lf 4362592311)) (node (lf 130307766132901) (lf 738675003700281370) (lf 130307766132901) (lf 130307766132901)) (lf 3391845) (lf 8486457122796149047324)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (node (lf 17181450430) (lf 1035944469373567060) (lf 17181450430) (lf 17181450430)) (node (lf 1108013067185733798) (lf 8560262112390119358490) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424627)) (node (node (lf 981886983818403986) (lf 1116987273641639980) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14631395522) (lf 136354475212896) (lf 14631395522) (lf 14631395522)) (node (lf 974951) (lf 7231979450987862016036) (lf 974951) (lf 974951)) (lf 1116998268757737483)) (node (node (lf 7046750245) (lf 8412724203990356328502) (lf 7046750245) (lf 7046750245)) (node (lf 103367511432038939215151174) (lf 82468740972556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 127550328799280) (lf 3326221) (lf 3326221)) (lf 12482723864)) (node (node (lf 105015777091735) (lf 8265096213702441074752) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054863) (lf 738672807629848598) (lf 6376054863) (lf 6376054863)) (node (lf 3162439) (lf 999910175333400650) (lf 3162439) (lf 3162439)) (lf 9150359765465805717532))) (node (node (node (lf 9887797121271134789642) (lf 8264961094718503436332) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 15235375299) (lf 125358553464916) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164705535475754) (lf 91266847391776) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3473789)) (node (node (lf 2214846487) (lf 1035922479409578028) (lf 2214846487) (lf 2214846487)) (node (lf 5436465227) (lf 1130496975293464602) (lf 5436465227) (lf 5436465227)) (node (lf 141303956299961) (lf 909828290939273254) (lf 141303956299961) (lf 141303956299961)) (lf 15033171979)) (node (node (lf 26941055131661) (lf 8412580091001303466042) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711885013) (lf 855774093314916364) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 999906881764573252) (lf 3244315) (lf 3244315)) (lf 112157300195352)) (node (node (lf 136902151184567) (lf 8412724209487914467392) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564942040) (lf 1044917583901753366) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391829) (lf 8264979100320919928860))) (node (node (node (lf 1237015) (lf 7822284272944942678060) (lf 1237015) (lf 1237015)) (node (lf 125908377182403) (lf 15033172054) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960495) (lf 118759604551712) (lf 7449960495) (lf 7449960495)) (lf 864776894657298443)) (node (node (lf 2885984291) (lf 7527136373262611120182) (lf 2885984291) (lf 2885984291)) (node (lf 6107603027) (lf 1130507971080994852) (lf 6107603027) (lf 6107603027)) (node (lf 761917) (lf 8191327237512327004198) (lf 761917) (lf 761917)) (lf 1026906483658555416)) (node (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029609626) (lf 104465953177612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260715) (lf 999917876880851032) (lf 3260715) (lf 3260715)) (lf 704536)) (node (node (lf 1126004372998013082) (lf 8486457149184428113996) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504007331) (lf 8560172038198548529174) (lf 15504007331) (lf 15504007331)) (lf 3195229) (lf 7822338307344378200092))) (node (node (node (lf 48930482233367) (lf 112161729380396) (lf 48930482233367) (lf 48930482233367)) (node (lf 1777863) (lf 8486529214475047567450) (lf 1777863) (lf 1777863)) (node (lf 2023603) (lf 1044953867785797664) (lf 2023603) (lf 2023603)) (lf 1008900880973791243)) (node (node (lf 6778298373) (lf 8043735279319965663286) (lf 6778298373) (lf 6778298373)) (node (lf 102762974726248130400632900) (lf 1130531062570352702) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248821441) (lf 127555697705008) (lf 17248821441) (lf 17248821441)) (lf 1116987273641295896)) (node (node (lf 12282388627) (lf 9150593969139103825978) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 111058056986636) (lf 14832853205) (lf 14832853205)) (node (lf 3178813) (lf 7969885260326791331908) (lf 3178813) (lf 3178813)) (lf 1117019159478976536)) (node (node (lf 96111964126363120197550110) (lf 8412724216084984234060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1044961022799544484) (lf 909811792090497050) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539301) (lf 981870486714236956)))) (node (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (node (lf 5033730115) (lf 8265123246295321624660) (lf 5033730115) (lf 5033730115)) (node (lf 7047274597) (lf 855774093314916384) (lf 7047274597) (lf 7047274597)) (lf 3408249)) (node (node (lf 33537319477275) (lf 981879283881033772) (lf 33537319477275) (lf 33537319477275)) (node (lf 44535388921869) (lf 136354743648356) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 8560145024297365651492) (lf 7986667575) (lf 7986667575)) (lf 13690830859)) (node (node (lf 1400875) (lf 9150593966940080570422) (lf 1400875) (lf 1400875)) (node (lf 53332287348821) (lf 765696601867108364) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 127550731649072) (lf 3260687) (lf 3260687)) (lf 981890277923356696)) (node (node (lf 105015642841255) (lf 9150539929242110165056) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034212570) (lf 7010510428015306260502) (lf 15034212570) (lf 15034212570)) (node (lf 3293511) (lf 1044957166320730192) (lf 3293511) (lf 3293511)) (lf 7822239228152575868956))) (node (node (node (lf 5570256915) (lf 7084387488397454164012) (lf 5570256915) (lf 5570256915)) (node (lf 55531042021443) (lf 9150621005030519259220) (lf 55531042021443) (lf 55531042021443)) (node (lf 7315742821) (lf 107756703318048) (lf 7315742821) (lf 7315742821)) (lf 3383707)) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 5302214727) (lf 1130514567479771162) (lf 5302214727) (lf 5302214727)) (node (lf 141303956054201) (lf 1044936279760633894) (lf 141303956054201) (lf 141303956054201)) (lf 15435874315)) (node (node (lf 90673421238059478307651620) (lf 9150449853951027707962) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51133398278171) (lf 1044925280483049484) (lf 51133398278171) (lf 51133398278171)) (node (lf 3391773) (lf 972886383511928902) (lf 3391773) (lf 3391773)) (lf 981901273039798296)) (node (node (lf 34638710399019) (lf 8486529200181396406336) (lf 34638710399019) (lf 34638710399019)) (node (lf 140752589668568) (lf 972878684648833046) (lf 140752589668568) (lf 140752589668568)) (lf 3539285) (lf 102265050841116))) (node (node (node (lf 47832447000599) (lf 8412580083304722071596) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377247941) (lf 1117018059967332438) (lf 125908377247941) (lf 125908377247941)) (node (lf 958563) (lf 104458973855776) (lf 958563) (lf 958563)) (lf 954848888546885643)) (node (node (lf 11476967587) (lf 8412580088802280210486) (lf 11476967587) (lf 11476967587)) (node (lf 5839151171) (lf 1130514568553513002) (lf 5839151171) (lf 5839151171)) (node (lf 2056413) (lf 101166478655530) (lf 2056413) (lf 2056413)) (lf 1116978477548142616)) (node (node (lf 7449468967) (lf 1026922976333447226) (lf 7449468967) (lf 7449468967)) (node (lf 6510321755) (lf 118759604551692) (lf 6510321755) (lf 6510321755)) (node (lf 3522861) (lf 122058139615326) (lf 3522861) (lf 3522861)) (lf 119853881704472)) (node (node (lf 4094124061) (lf 981896874993303628) (lf 4094124061) (lf 4094124061)) (node (lf 57731139018789) (lf 909809593470238742) (lf 57731139018789) (lf 57731139018789)) (lf 3342687) (lf 8412634117704157593628))) (node (node (node (lf 1269787) (lf 8265096202707324796972) (lf 1269787) (lf 1269787)) (node (lf 1908933) (lf 1035947768177016922) (lf 1908933) (lf 1908933)) (node (lf 1859795) (lf 7010510435711887654948) (lf 1859795) (lf 1859795)) (lf 12214255627)) (node (node (lf 15369347237) (lf 954863183674900534) (lf 15369347237) (lf 15369347237)) (node (lf 12544308438262711230532) (lf 1130531064315183192) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3227907) (lf 909831583300042800) (lf 3227907) (lf 3227907)) (lf 100061329932312)) (node (node (lf 1466533) (lf 126456320278586) (lf 1466533) (lf 1466533)) (node (lf 15101305037) (lf 693636811356061718) (lf 15101305037) (lf 15101305037)) (node (lf 3309887) (lf 7969903275824812474438) (lf 3309887) (lf 3309887)) (lf 6715389547731715719196)) (node (node (lf 12886466742) (lf 9150593979034708475980) (lf 12886466742) (lf 12886466742)) (node (lf 61029942616135) (lf 828753601236353050) (lf 61029942616135) (lf 61029942616135)) (lf 3457383) (lf 85769021210652))))) (node (node (node (node (node (lf 548869) (lf 8486484144393913319452) (lf 548869) (lf 548869)) (node (lf 1441187619047702576) (lf 1035940071595622476) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108203214755541699262988326) (lf 999900282681540634) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506539)) (node (node (lf 102814874558611) (lf 9150539918246993887276) (lf 102814874558611) (lf 102814874558611)) (node (lf 99739700883462732043010058) (lf 125359358771296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 8560054952304818077732) (lf 958565) (lf 958565)) (lf 105558888153099)) (node (node (lf 88859811120685952352403462) (lf 1035927976699150390) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832804037) (lf 738672804676943884) (lf 14832804037) (lf 14832804037)) (node (lf 3514795) (lf 972885277557686320) (lf 3514795) (lf 3514795)) (lf 1116992771199516696)) (node (node (lf 11437260579116744491030) (lf 8043699256020504772672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 891795194289324054) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 8560262136579375169606) (lf 3473729) (lf 3473729)) (lf 774704903586414620))) (node (node (node (lf 221195) (lf 1116978477548781596) (lf 221195) (lf 221195)) (node (lf 13624713411) (lf 9150566961834990714964) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 91262686642208) (lf 16712016103) (lf 16712016103)) (lf 3539321)) (node (node (lf 10478164998020239958042) (lf 1008900881645305900) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 51132458639373) (lf 138000118136844) (lf 51132458639373) (lf 51132458639373)) (node (lf 2039929) (lf 828755801064947750) (lf 2039929) (lf 2039929)) (lf 7114244107)) (node (node (lf 102815948431523) (lf 12214681654) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526426882073) (lf 999883785980035084) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 972881985465417790) (lf 3277079) (lf 3277079)) (lf 12885426200)) (node (node (lf 9076653869361651925158) (lf 12885606464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 101165136478230) (lf 53332690018385) (lf 53332690018385)) (lf 3342667) (lf 100066027552796))) (node (node (node (lf 10403111059) (lf 8264979109117012951084) (lf 10403111059) (lf 10403111059)) (node (lf 11953940561512599404548) (lf 1026940568519524438) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315497005) (lf 127550328537120) (lf 7315497005) (lf 7315497005)) (lf 3539327)) (node (node (lf 35736342732825) (lf 8043618185729653817398) (lf 35736342732825) (lf 35736342732825)) (node (lf 1513262256791076940) (lf 7852130336) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1121531562716496056) (lf 7969849215037097885734) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 837755296490422296)) (node (node (lf 11611226276) (lf 9150503897146556252218) (lf 11611226276) (lf 11611226276)) (node (lf 12765561280206010400794) (lf 999892582073188364) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178785) (lf 972888582535184458) (lf 3178785) (lf 3178785)) (lf 14227767320)) (node (node (lf 11584834534455803985946) (lf 12885770304) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6778806339) (lf 7305766419586253045782) (lf 6778806339) (lf 6778806339)) (lf 3359067) (lf 8043645193033766928412))) (node (node (node (lf 84023517546408279848181766) (lf 7822338316140471222316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12027736550504854511622) (lf 136347495776342) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 811091) (lf 108857020432416) (lf 811091) (lf 811091)) (lf 10469212171)) (node (node (lf 15235080355) (lf 7822338321638029361206) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 138003608223792) (lf 14295916691) (lf 14295916691)) (node (lf 7449862207) (lf 7231979454286396899370) (lf 7449862207) (lf 7449862207)) (lf 94563771711512)) (node (node (lf 3959840787) (lf 8486484160886587736122) (lf 3959840787) (lf 3959840787)) (node (lf 6510321741) (lf 909831583300042764) (lf 6510321741) (lf 6510321741)) (node (lf 3522871) (lf 8191246185913173721150) (lf 3522871) (lf 3522871)) (lf 123152416636952)) (node (node (lf 1564735) (lf 1117004865827684428) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 8191327228716233981974) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3514795) (lf 8043735265026314502172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412724189696705167388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953567416) (lf 136353133035596) (lf 12953567416) (lf 12953567416)) (node (lf 1108013067185963174) (lf 7969903251635556663322) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3482023)) (node (node (lf 102265051635858) (lf 1035922479141011500) (lf 102265051635858) (lf 102265051635858)) (node (lf 13691871426) (lf 9150621011627589025888) (lf 13691871426) (lf 13691871426)) (node (lf 8121147495) (lf 1044925280483147812) (lf 8121147495) (lf 8121147495)) (lf 105560230330379)) (node (node (lf 126456052375714) (lf 8412697182392592056374) (lf 126456052375714) (lf 126456052375714)) (node (lf 48934106488855) (lf 855766396733407244) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 972888576092618800) (lf 3195149) (lf 3195149)) (lf 1008908577555300376)) (node (node (lf 11437512784544503480342) (lf 9150503900445091135552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338127) (lf 1044917583901622294) (lf 6510338127) (lf 6510338127)) (node (lf 3178821) (lf 972888576092667978) (lf 3178821) (lf 3178821)) (lf 8486276978811053899804))) (node (node (node (lf 9887652997285959254020) (lf 7527091331768779194412) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 14161600707) (lf 123159530176596) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801067) (lf 972868784883023904) (lf 61030076801067) (lf 61030076801067)) (lf 3391869)) (node (node (lf 14832345243) (lf 1026915280154820652) (lf 14832345243) (lf 14832345243)) (node (lf 129757137707210) (lf 909809595953266710) (lf 129757137707210) (lf 129757137707210)) (node (lf 1693419988130267224) (lf 855785095410728998) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 119853881704459)) (node (node (lf 12483649698) (lf 864793388808405050) (lf 12483649698) (lf 12483649698)) (node (lf 66526963769369) (lf 127550328406028) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522841) (lf 891820490707484740) (lf 3522841) (lf 3522841)) (lf 981896874993221656)) (node (node (lf 9076653868811560468630) (lf 981890278997311552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 82468741185558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342673) (lf 7822257242551085383708))) (node (node (node (lf 1745043) (lf 102266124582956) (lf 1745043) (lf 1745043)) (node (lf 15369543875) (lf 1117012562409111638) (lf 15369543875) (lf 15369543875)) (node (lf 130307430383788) (lf 108863999754272) (lf 130307430383788) (lf 130307430383788)) (lf 196615)) (node (node (lf 10625756950164884652056) (lf 837769593363054646) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 184724396580940) (lf 118755108257824) (lf 184724396580940) (lf 184724396580940)) (node (lf 958557) (lf 972868784883367974) (lf 958557) (lf 958557)) (lf 85767678558232)) (node (node (lf 15839109284) (lf 8412670162993851039802) (lf 15839109284) (lf 15839109284)) (node (lf 122610245001371) (lf 104457765781516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 122058139484240) (lf 3522857) (lf 3522857)) (lf 125351037157400)) (node (node (lf 105015911211163) (lf 8043735291414593568844) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 8560145016600784257046) (lf 15369789635) (lf 15369789635)) (lf 3490139) (lf 864776897476165660))) (node (node (node (lf 12215050386) (lf 8412634126500250615852) (lf 12215050386) (lf 12215050386)) (node (lf 14564253893) (lf 1008926170412744794) (lf 14564253893) (lf 14564253893)) (node (lf 2056439) (lf 122052099571744) (lf 2056439) (lf 2056439)) (lf 954857684640038923)) (node (node (lf 1351717) (lf 918834386655871030) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 16845832302) (lf 1744981) (lf 1744981)) (node (lf 210014103650366) (lf 107764488110128) (lf 210014103650366) (lf 210014103650366)) (lf 1035922479140667416)) (node (node (lf 1466515) (lf 8412724206189379584058) (lf 1466515) (lf 1466515)) (node (lf 6241755165) (lf 108857020432396) (lf 6241755165) (lf 6241755165)) (node (lf 3473723) (lf 1044939574134571070) (lf 3473723) (lf 3473723)) (lf 15301640216)) (node (node (lf 4228341815) (lf 981896876067078220) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 747682203089240090) (lf 130307497435301) (lf 130307497435301)) (lf 3424613) (lf 954848890023739420)))) (node (node (node (node (lf 13020446866) (lf 9150593952646429409308) (lf 13020446866) (lf 13020446866)) (node (lf 17181450424) (lf 116555346788436) (lf 17181450424) (lf 17181450424)) (node (lf 1108012517094375590) (lf 972862189290061850) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539315)) (node (node (lf 119859250946194) (lf 8265123224305089069100) (lf 119859250946194) (lf 119859250946194)) (node (lf 1679437) (lf 126459138850916) (lf 1679437) (lf 1679437)) (node (lf 974935) (lf 7305766427282834440228) (lf 974935) (lf 974935)) (lf 981896874993221643)) (node (node (lf 7046832167) (lf 8486511180285328752694) (lf 7046832167) (lf 7046832167)) (node (lf 103367511432038939215151126) (lf 972859988789870604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 999917870841004080) (lf 3162383) (lf 3162383)) (lf 1116994970222805016)) (node (node (lf 135802505339063) (lf 8412670166292385923136) (lf 135802505339063) (lf 135802505339063)) (node (lf 105784551419033653416149022) (lf 7969732112650693017622) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211591) (lf 999917870841004112) (lf 3211591) (lf 3211591)) (lf 6863008536317934354460))) (node (node (node (lf 9961593105864873558022) (lf 8412535047308448284716) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 8338874188302428700867) (lf 9150611997831264501844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13355929156955920744490) (lf 93461709930528) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506557)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (node (lf 5436465223) (lf 137999044444186) (lf 5436465223) (lf 5436465223)) (node (lf 136905775456441) (lf 101166210482214) (lf 136905775456441) (lf 136905775456441)) (lf 1117015860944044039)) (node (node (lf 24741897609229) (lf 8486367067296275890234) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950553) (lf 909817289648668684) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 1044942878038360132) (lf 3277083) (lf 3277083)) (lf 13690830872)) (node (node (lf 16711688377) (lf 8486511185782886891584) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095064) (lf 855785094336987158) (lf 123709958095064) (lf 123709958095064)) (lf 3424597) (lf 8412553052910864777244))) (node (node (node (lf 30238247673875) (lf 864785692227010604) (lf 30238247673875) (lf 30238247673875)) (node (lf 14295867589) (lf 1117015860944044118) (lf 14295867589) (lf 14295867589)) (node (lf 7449927759) (lf 122058139484192) (lf 7449927759) (lf 7449927759)) (lf 918820090991050759)) (node (node (lf 3422855203) (lf 7822284278442500816950) (lf 3422855203) (lf 3422855203)) (node (lf 5704933443) (lf 1130507971215212582) (lf 5704933443) (lf 5704933443)) (node (lf 1711431637323710524) (lf 8560262118987189125158) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 1035913683047514136)) (node (node (lf 7449485359) (lf 9150539925943575281722) (lf 7449485359) (lf 7449485359)) (node (lf 9224362949183415074970) (lf 107764488110092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 1044953873154637912) (lf 3326251) (lf 3326251)) (lf 136347495612440)) (node (node (lf 1126002723126591642) (lf 954875278302806092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1035953273856082082) (lf 891795194960723990) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211615) (lf 918820091662532636))) (node (node (node (lf 1261056276323049494) (lf 9150503889449974857772) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1908935) (lf 1026940568922259546) (lf 1908935) (lf 1908935)) (node (lf 2056419) (lf 1044957166320730144) (lf 2056419) (lf 2056419)) (lf 11543085063)) (node (node (lf 11611185315) (lf 8265096208204882935862) (lf 11611185315) (lf 11611185315)) (node (lf 12544308438262711230546) (lf 138001460871230) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141303889002688) (lf 12348932144) (lf 141303889002688) (lf 141303889002688)) (lf 837769590141796376)) (node (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (node (lf 14832853197) (lf 127550328799244) (lf 14832853197) (lf 14832853197)) (node (lf 3244349) (lf 8191327254005001420868) (lf 3244349) (lf 3244349)) (lf 868376)) (node (node (lf 106115691405495) (lf 8486511192379956658252) (lf 106115691405495) (lf 106115691405495)) (node (lf 1062975421309026468) (lf 84667764310042) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359079) (lf 1008892084881113116)))) (node (node (node (node (lf 188423) (lf 9150611967044938924060) (lf 188423) (lf 188423)) (node (lf 5570601027) (lf 8412697198885266473044) (lf 5570601027) (lf 5570601027)) (node (lf 8121032807) (lf 909817289648668704) (lf 8121032807) (lf 8121032807)) (lf 3424633)) (node (node (lf 51129505521691) (lf 119858310889516) (lf 51129505521691) (lf 51129505521691)) (node (lf 51132458688581) (lf 15435907174) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130791) (lf 972867685371740196) (lf 16712130791) (lf 16712130791)) (lf 116555346771975)) (node (node (lf 58827831877675) (lf 1026920777712959542) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882133) (lf 101165404733452) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 882809992917844030) (lf 3293455) (lf 3293455)) (lf 1008911876090232856)) (node (node (lf 100617327796375) (lf 981890277923536960) (lf 100617327796375) (lf 100617327796375)) (node (lf 1835231) (lf 747680006884605974) (lf 1835231) (lf 1835231)) (node (lf 3342663) (lf 8560289168072744091736) (lf 3342663) (lf 3342663)) (lf 8043600157037493141532))) (node (node (node (lf 1237139) (lf 7527109346167288709164) (lf 1237139) (lf 1237139)) (node (lf 55531042086981) (lf 14227947604) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742797) (lf 108856349163552) (lf 7315742797) (lf 7315742797)) (lf 3408255)) (node (node (lf 6375596059) (lf 7084387493895012302902) (lf 6375596059) (lf 6375596059)) (node (lf 6375989323) (lf 137999044706330) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 101166210727974) (lf 136904835801273) (lf 136904835801273)) (lf 868363)) (node (node (lf 90673421238059478307651596) (lf 8043699252721969889338) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232909840411) (lf 101166210138124) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 999907981276201030) (lf 3440925) (lf 3440925)) (lf 1008922871206674456)) (node (node (lf 34638710399003) (lf 1026926275271098432) (lf 34638710399003) (lf 34638710399003)) (node (lf 140752589652184) (lf 999900282413105174) (lf 140752589652184) (lf 140752589652184)) (lf 3359063) (lf 9150422815860589019164))) (node (node (node (lf 47832446984211) (lf 8486367059599694495788) (lf 47832446984211) (lf 47832446984211)) (node (lf 1026937276964839618) (lf 126450951569494) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 958547) (lf 972881979022753824) (lf 958547) (lf 958547)) (lf 981870486713761803)) (node (node (lf 12013838499) (lf 8486367065097252634678) (lf 12013838499) (lf 12013838499)) (node (lf 6107586627) (lf 1130525563669954602) (lf 6107586627) (lf 6107586627)) (node (lf 2105581) (lf 855777391849898026) (lf 2105581) (lf 2105581)) (lf 837764092583575576)) (node (node (lf 7449600047) (lf 12482953274) (lf 7449600047) (lf 7449600047)) (node (lf 6241869909) (lf 122058139484172) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 127555697754216) (lf 3359031) (lf 3359031)) (lf 14630469656)) (node (node (lf 4362575917) (lf 1008918473160179788) (lf 4362575917) (lf 4362575917)) (node (lf 59930162274341) (lf 972859988790345750) (lf 59930162274341) (lf 59930162274341)) (lf 3375457) (lf 918820093004709916))) (node (node (node (lf 50031738724379) (lf 8412670155297269645356) (lf 50031738724379) (lf 50031738724379)) (node (lf 1908953) (lf 126458467762266) (lf 1908953) (lf 1908953)) (node (lf 1859763) (lf 747687703466000420) (lf 1859763) (lf 1859763)) (lf 981886979388424203)) (node (node (lf 125355869642914) (lf 116560447045686) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564368595) (lf 122053643321438) (lf 14564368595) (lf 14564368595)) (node (lf 3318163) (lf 104458973855792) (lf 3318163) (lf 3318163)) (lf 1008906378532012056)) (node (node (lf 1515685) (lf 12483117114) (lf 1515685) (lf 1515685)) (node (lf 15101304989) (lf 8559982887014198624278) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 909835983762571334) (lf 3350935) (lf 3350935)) (lf 6862963500321660567580)) (node (node (lf 12819316918) (lf 8486529206778466173004) (lf 12819316918) (lf 12819316918)) (node (lf 61029942616103) (lf 855768595756875802) (lf 61029942616103) (lf 61029942616103)) (lf 3359083) (lf 10469687324))))) (node (node (node (node (node (lf 155659) (lf 981870487788011548) (lf 155659) (lf 155659)) (node (lf 1441187619047702560) (lf 126457528238156) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 128108608643239) (lf 1044936278955327514) (lf 128108608643239) (lf 128108608643239)) (lf 3539307)) (node (node (lf 120407060603027) (lf 981879282807259180) (lf 120407060603027) (lf 120407060603027)) (node (lf 99740291179273090748661770) (lf 9150612004428334268512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958549) (lf 101166076002340) (lf 958549) (lf 958549)) (lf 981890277923356683)) (node (node (lf 127005875298467) (lf 100062672371766) (lf 127005875298467) (lf 127005875298467)) (node (lf 990910679573217476) (lf 747680004065902604) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3547567) (lf 108857020432432) (lf 3547567) (lf 3547567)) (lf 864793387331960856)) (node (node (lf 11437512784544503578662) (lf 8265060184905422045248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 82468741054486) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506497) (lf 972886378545872966) (lf 3506497) (lf 3506497)) (lf 8043555121041219354652))) (node (node (node (lf 352267) (lf 136349911810076) (lf 352267) (lf 352267)) (node (lf 14161584323) (lf 8412724220483030745172) (lf 14161584323) (lf 14161584323)) (node (lf 16712016101) (lf 101166210138144) (lf 16712016101) (lf 16712016101)) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 123156845821996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1062970472097464516) (lf 16844718092) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13872496543863466164312) (lf 101166210220070) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 704523)) (node (node (lf 11544125602) (lf 136351656640566) (lf 11544125602) (lf 11544125602)) (node (lf 66526963769429) (lf 84669777526796) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 999903583229689918) (lf 3326231) (lf 3326231)) (lf 1116998268757737496)) (node (node (lf 9076653869361651925142) (lf 1116998268757917760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 855766396733620246) (lf 53332690018337) (lf 53332690018337)) (lf 3178833) (lf 9150404801462079504412))) (node (node (node (lf 12013756563) (lf 8412553061706957799468) (lf 12013756563) (lf 12013756563)) (node (lf 11953940565910645915652) (lf 1035947767908483158) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676941) (lf 7382368288) (lf 15906676941) (lf 15906676941)) (lf 94560952975371)) (node (node (lf 53328528777241) (lf 8264979114614571089974) (lf 53328528777241) (lf 53328528777241)) (node (lf 184723389923404) (lf 16844718112) (lf 184723389923404) (lf 184723389923404)) (node (lf 1153058409375531192) (lf 8191210143922015158310) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 864776894657298456)) (node (node (lf 129753983303844) (lf 954865381355978810) (lf 129753983303844) (lf 129753983303844)) (node (lf 12765570287405265141786) (lf 1044928579017981964) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244321) (lf 1044946176573243466) (lf 3244321) (lf 3244321)) (lf 1117009263874179096)) (node (node (lf 11584825526706189451290) (lf 1116998268758081600) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6778806307) (lf 855766397941694486) (lf 6778806307) (lf 6778806307)) (lf 3391835) (lf 8265006121918684200988))) (node (node (node (lf 84023517546408279781031942) (lf 918828887755554860) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98531217821735768159698950) (lf 16643981398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 972886377069330464) (lf 811059) (lf 811059)) (lf 819749693805658123)) (node (node (lf 12013887651) (lf 918834385313693750) (lf 12013887651) (lf 12013887651)) (node (lf 14698569923) (lf 7852638256) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652382) (lf 7305766430581369323562) (lf 210014640652382) (lf 210014640652382)) (lf 981879282806915096)) (node (node (lf 1499315) (lf 981886980462428218) (lf 1499315) (lf 1499315)) (node (lf 6510321693) (lf 972881979022753804) (lf 6510321693) (lf 6510321693)) (node (lf 3359035) (lf 8560181067388035842110) (lf 3359035) (lf 3359035)) (lf 15033171992)) (node (node (lf 35738356244535) (lf 8265123241897275113548) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304034852) (lf 8560289131788860375062) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539297) (lf 8265096193911231774748)))) (node (node (node (node (lf 1335443) (lf 8486511165991677591580) (lf 1335443) (lf 1335443)) (node (lf 140750441922744) (lf 1008922871206690900) (lf 140750441922744) (lf 140750441922744)) (node (lf 1044962122311188646) (lf 972862187813601306) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3359091)) (node (node (lf 119857237680274) (lf 94565114232876) (lf 119857237680274) (lf 119857237680274)) (node (lf 14631403723) (lf 15033253984) (lf 14631403723) (lf 14631403723)) (node (lf 8121147479) (lf 855785095276511268) (lf 8121147479) (lf 8121147479)) (lf 12885426187)) (node (node (lf 15436529831) (lf 119858981978166) (lf 15436529831) (lf 15436529831)) (node (lf 52232641470535) (lf 882787994900283404) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 118753162035248) (lf 3244301) (lf 3244301)) (lf 1026922976333217816)) (node (node (lf 101717107957927) (lf 954868679890862144) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087639) (lf 6125057705276382412822) (lf 6376087639) (lf 6376087639)) (node (lf 3195205) (lf 8191327257303536304202) (lf 3195205) (lf 3195205)) (lf 774704904928591900))) (node (node (node (lf 9887797112474035109892) (lf 7822239236948668891180) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 999890383049900064) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 14765236378) (lf 125355869110316) (lf 14765236378) (lf 14765236378)) (node (lf 1062970472097464516) (lf 137999044313114) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303956300009) (lf 882806693175001126) (lf 141303956300009) (lf 141303956300009)) (lf 14630469639)) (node (node (lf 1417261) (lf 8043645209526441345082) (lf 1417261) (lf 1417261)) (node (lf 15101272277) (lf 747687700647411724) (lf 15101272277) (lf 15101272277)) (node (lf 3162395) (lf 909834889216999492) (lf 3162395) (lf 3162395)) (lf 1008918473160097816)) (node (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600517664) (lf 972859988790083606) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342675) (lf 837755298369716252))) (node (node (node (lf 1745053) (lf 9150422824656682041388) (lf 1745053) (lf 1745053)) (node (lf 117111747289283) (lf 1026943867054456918) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960551) (lf 111063023042592) (lf 7449960551) (lf 7449960551)) (lf 196619)) (node (node (lf 10625756967207516225564) (lf 102266795671606) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1728595) (lf 138003608223776) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 999890383050244134) (lf 893021) (lf 893021)) (lf 981870486713761816)) (node (node (lf 3288719403) (lf 8486457139288823463994) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675210) (lf 118753161773068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 127555697705040) (lf 3195179) (lf 3195179)) (lf 126450683002904)) (node (node (lf 1126004372998078634) (lf 8265096220299510841420) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369789603) (lf 7453367393773962166294) (lf 15369789603) (lf 15369789603)) (lf 3539291) (lf 105563585773596))) (node (node (node (lf 1491095) (lf 8486421102795223040044) (lf 1491095) (lf 1491095)) (node (lf 1630405) (lf 123159932829786) (lf 1630405) (lf 1630405)) (node (lf 2023651) (lf 127550328799264) (lf 2023651) (lf 2023651)) (lf 94563771711499)) (node (node (lf 6778298403) (lf 112162400469046) (lf 6778298403) (lf 6778298403)) (node (lf 51132995625029) (lf 1130514569895690302) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018081) (lf 12348686384) (lf 17249018081) (lf 17249018081)) (lf 94565113888792)) (node (node (lf 12550856883) (lf 1008908578226700346) (lf 12550856883) (lf 12550856883)) (node (lf 105180088500219139439820828) (lf 1044943972181000204) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3506491) (lf 8191327250706466537534) (lf 3506491) (lf 3506491)) (lf 1117018059967332376)) (node (node (lf 4228309039) (lf 119860458373196) (lf 4228309039) (lf 4228309039)) (node (lf 1062977070778040516) (lf 101165404782618) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457381) (lf 116558702215196)))) (node (node (node (node (lf 2483134469) (lf 8486529180390187106332) (lf 2483134469) (lf 2483134469)) (node (lf 1597507) (lf 14227783764) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 747687700647411744) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 1286173) (lf 8412697176895033917484) (lf 1286173) (lf 1286173)) (node (lf 44535388921925) (lf 15301689444) (lf 44535388921925) (lf 44535388921925)) (node (lf 974903) (lf 855774094523088932) (lf 974903) (lf 974903)) (lf 112157300195339)) (node (node (lf 7046832165) (lf 1008906379203444790) (lf 7046832165) (lf 7046832165)) (node (lf 103367511432038939215052822) (lf 999881586956746764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211535) (lf 1044953867785797680) (lf 3211535) (lf 3211535)) (lf 954868679756480536)) (node (node (lf 101717107859607) (lf 954868681233039424) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212570) (lf 8191093041535610290198) (lf 15034212570) (lf 15034212570)) (node (lf 3227975) (lf 1044953867785797712) (lf 3227975) (lf 3227975)) (lf 7084369465202851627036))) (node (node (node (lf 1204243) (lf 100067101294636) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 1035944469642133588) (lf 1613893) (lf 1613893)) (node (lf 13355938164155175485482) (lf 12348424224) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539325)) (node (node (lf 6375612447) (lf 11543593004) (lf 6375612447) (lf 6375612447)) (node (lf 6376005711) (lf 1130507970409906202) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185305) (lf 972878685722574886) (lf 141303956185305) (lf 141303956185305)) (lf 15301640199)) (node (node (lf 33538124898317) (lf 864793390150582330) (lf 33538124898317) (lf 33538124898317)) (node (lf 136354476007636) (lf 90165322481676) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326235) (lf 107764488454212) (lf 3326235) (lf 3326235)) (lf 1117004865827602456)) (node (node (lf 136352328261814) (lf 1008911876761583680) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564942040) (lf 909828289865531414) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473749) (lf 8486340029205837201436))) (node (node (node (lf 30238650343447) (lf 8043645201829859950636) (lf 30238650343447) (lf 30238650343447)) (node (lf 15369609413) (lf 125351439925334) (lf 15369609413) (lf 15369609413)) (node (lf 7449927727) (lf 127555697704992) (lf 7449927727) (lf 7449927727)) (lf 918820090991050763)) (node (node (lf 2886000675) (lf 864791189785149494) (lf 2886000675) (lf 2886000675)) (node (lf 5704933395) (lf 138000118186026) (lf 5704933395) (lf 5704933395)) (node (lf 2105595) (lf 8560289140584953397286) (lf 2105595) (lf 2105595)) (lf 85769020735512)) (node (node (lf 4228243499) (lf 981886979388653626) (lf 4228243499) (lf 4228243499)) (node (lf 9224371956382669815962) (lf 111063023042572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391789) (lf 118759604731992) (lf 3391789) (lf 3391789)) (lf 1008926169741606936)) (node (node (lf 4362575931) (lf 116561923440716) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 7969885235038023893014) (lf 1876069) (lf 1876069)) (lf 3277151) (lf 8043699236229295472668))) (node (node (node (lf 153937533673494) (lf 954857684774584364) (lf 153937533673494) (lf 153937533673494)) (node (lf 15638143173) (lf 125358956118106) (lf 15638143173) (lf 15638143173)) (node (lf 2056403) (lf 127550731649056) (lf 2056403) (lf 2056403)) (lf 11543085067)) (node (node (lf 125905692565667) (lf 8412670160794827784246) (lf 125905692565667) (lf 125905692565667)) (node (lf 12544308436063486623812) (lf 1130531063107223622) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162371) (lf 882809985133166640) (lf 3162371) (lf 3162371)) (lf 864791188308672536)) (node (node (lf 12550824083) (lf 9150611983537613340730) (lf 12550824083) (lf 12550824083)) (node (lf 14832853149) (lf 6125012669280108625942) (lf 14832853149) (lf 14832853149)) (node (lf 3309885) (lf 972885279034245188) (lf 3309885) (lf 3309885)) (lf 136347495776280)) (node (node (lf 105565935583414) (lf 1008918473831350348) (lf 105565935583414) (lf 105565935583414)) (node (lf 1062977070777794724) (lf 999883785980084250) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3408231) (lf 1026906483659030556)))) (node (node (node (node (lf 319495) (lf 1035913683316555804) (lf 319495) (lf 319495)) (node (lf 5033746499) (lf 8486484175180238897236) (lf 5033746499) (lf 5033746499)) (node (lf 8121032805) (lf 90165322481696) (lf 8121032805) (lf 8121032805)) (lf 3449251)) (node (node (lf 33537051025421) (lf 9150566939844758159404) (lf 33537051025421) (lf 33537051025421)) (node (lf 42336231399437) (lf 136354877866086) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 1044925280483409956) (lf 16712130743) (lf 16712130743)) (lf 116555346771979)) (node (node (lf 58827831861283) (lf 125356540198966) (lf 58827831861283) (lf 58827831861283)) (node (lf 48934106603545) (lf 855768595756695564) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326223) (lf 891817192172601406) (lf 3326223) (lf 3326223)) (lf 1026926274868150296)) (node (node (lf 105015642742935) (lf 1008911876090413120) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827034) (lf 7969741119849947774998) (lf 1827034) (lf 1827034)) (node (lf 3162443) (lf 1044953868188581976) (lf 3162443) (lf 3162443)) (lf 8264961085922410414108))) (node (node (node (lf 1269907) (lf 7822257251347178405932) (lf 1269907) (lf 1269907)) (node (lf 55530505150469) (lf 1117009263874359380) (lf 55530505150469) (lf 55530505150469)) (node (lf 7315742765) (lf 111055640854560) (lf 7315742765) (lf 7315742765)) (lf 3441023)) (node (node (lf 6375596055) (lf 7527109351664846848054) (lf 6375596055) (lf 6375596055)) (node (lf 7449731147) (lf 1130525562596212762) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315186392) (lf 7231979452087373643814) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 16643981323)) (node (node (lf 90673421238057828838834188) (lf 8486421110491804434490) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12765570287955625001034) (lf 855775192826560524) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3473693) (lf 1044943977549987910) (lf 3473693) (lf 3473693)) (lf 1026937269984591896)) (node (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1044936278686892054) (lf 1859683) (lf 1859683)) (lf 3408215) (lf 7527136358968959959068))) (node (node (node (lf 47832447049751) (lf 864785693569187884) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 15435874390) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 999903577189629984) (lf 974947) (lf 974947)) (lf 1026906483658555399)) (node (node (lf 15235063971) (lf 864791191127326774) (lf 15235063971) (lf 15235063971)) (node (lf 102157552558725185994768402) (lf 138001460478000) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105565) (lf 1044928579018031146) (lf 2105565) (lf 2105565)) (lf 864785690750451736)) (node (node (lf 4362477613) (lf 1116994970223034426) (lf 4362477613) (lf 4362477613)) (node (lf 6241869901) (lf 127555697704972) (lf 6241869901) (lf 6241869901)) (node (lf 3408183) (lf 7969876249829001691198) (lf 3408183) (lf 3408183)) (lf 1117012562409111576)) (node (node (lf 4362575901) (lf 1026932871938097228) (lf 4362575901) (lf 4362575901)) (node (lf 107598678076773038304280644) (lf 999881586957221910) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408225) (lf 112160655638556))) (node (node (node (lf 85231410240267290920763402) (lf 8486457131592242069548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127557845958852) (lf 14630600794) (lf 127557845958852) (lf 127557845958852)) (node (lf 1728691) (lf 765702099828031524) (lf 1728691) (lf 1728691)) (lf 12482723847)) (node (node (lf 1368103) (lf 9150539923744552026166) (lf 1368103) (lf 1368103)) (node (lf 14832804051) (lf 138004279443560) (lf 14832804051) (lf 14832804051)) (node (lf 3326211) (lf 972881979022753840) (lf 3326211) (lf 3326211)) (lf 1026920777309929496)) (node (node (lf 12349489316) (lf 136351925076026) (lf 12349489316) (lf 12349489316)) (node (lf 14832804045) (lf 747680004065984534) (lf 14832804045) (lf 14832804045)) (node (lf 3375425) (lf 972886377069412422) (lf 3375425) (lf 3375425)) (lf 7084324429206577840156)) (node (node (lf 1581121) (lf 1026932872340865100) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 972862187813339162) (lf 57731273252903) (lf 57731273252903)) (lf 3391851) (lf 1116978477548617756))))))
set_option maxRecDepth 524288 in
private def p27924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13de27b800c955700e400e8e6a9553127472a4aa7888e37e20e8c4cb03a10d46264835086a713241a9435589920d521a7c4c9069d074e26581d2839f132c0e7435789920d5a4c3c44709c5169627a84e28ab318342ac457b89e6372a2a9c4f31b99153e22582a68a6b154c29a454b8bb215ea297c38b110d145e2be85a4885f189c297402d804604e400b802c806b396401a41bf8022097201ac0351d463a240df8aef006a3a8c56c854b085e2aa456440d781b203f201ace7d006a2adc26b8213156a2abc1018abf155e2aec74384db0992135c26c8abd07720ea44d48283055a261a01ac1bf15de009456480b11d1e2b7c56a854b09ae084c2658035025a036c5694035803e054401a85170c52153c56c80d7085e3a9c0914aa383d2233a0dfcaa31cd22b8c565820309ae084c2658adb037e24e2551ce691cfa2a8a28dc51b00692a8e26b821309b613642658149015e2b0c0df8aa715460cf45678eaf15552a8e26484cb125e210c101813315452a9e26484cb158e2a9c5728099067a1ec2561c4c915ae2a945618add0132080c19e87c495532bc457784db09b22aa415680af053602643ee4ebd8622276a285c50b00613ace3ca81eb0f513a267448e868a2b00d428a86271d653aee29885949d73381c20a4eb7890637122d0c6290b4139ce01a8e7300c53ad6264829295eb18f4273454b8a962bd2759c5a7058d3abe0998eae8a3f147c01a4e899d122b026f2c3a91bc93ac628a80349d5f080c0df883a8af315e401a46118c5e18442354e5d83d6230a2bcc51b0c1215e227cc00d006a397427c45918c2e16422cec57d0b39142e28580349d5b145c01a4de5806a0b2c6f285149cdf03647374eab86b60b641c383408243009c0904e9989063a62754c1dd02be0822753c15f13893a960eb81e904093a8e2658e9a9d4318f42b4c62f0ad1154e30485529d0f2abc26d84d7015e1dd441180c5138a085474382129d3f16b42be85129d3b18742c145018a0216b274dc0e10259398e2548e4189aa186c317862c919b398c4668e4103ca135c10944ab89060b4c195835d0955141628285b895a704445694e99891612a274bc63d0b8f18bc2e34e639cb2398c55b4e958eb60e3c3a84e93807e025230ec61f0c39147628e803491bf170c2f286428b6718bc2d948cd83fe132c46f88cc9c83132c49b88df83da07a446f4567840a39042b348cd83d62332748c495071613aa747caef057e2bd2746c4191ba93a2e0b181ed03853a26559842f1575396601f8e589d0f132c73181af03f1064e0c980689cd3132c73481289d0b007401a8e7300cd3a0e31d85668a1b18a42864dd789d618e626a8dd70c71142e28a86270a153a062ce8501806a140428f45198a3200d273fc03504c614642cbc6170b2d099e10f831104cd39f6264839e9cf7003c0964e798ee239de22787749ceb2bb40c88e629ce339c401a45238c2e148a739c5230c2e1462738c51b0a4a0182737c191021139b630485349cd702e403045318c5214c2734c4d9099605240a68e6581b604b22c9c6270b253976314851695db135c2658e5c8a8b00d4732854480d300f4034454b8996152c57681af03f9152e26581f889fb13f42a54e678c7a17fe31785fe9ccb189c28a4e63899607f2730c0d90211397e06c810a9cbb08540fc4e5b89b611dc12c83069cb3132c26480949b8b122c6e2456584aa0dfc18345078a0e1592072c0e301ca120272bc05b02062e7a72ac3331ca7109425f44ab85ea16e425585058a0a188a728c367018e0eba727c07d0149393630c85098a1218e4725c48b09d5389671285668a07187428185830409392624f81b10985391e24f84f10366130a722c0cb0dd5390e6fe80149c8314242bf4e3f8afe38f628486391c77125c2754e39840e062471bc57f0abb18ec2ae4e35875a38ce2d9862f0bbd38c624184aa9c5f0dd42714e2d80b60622309c61308d538ae29e85b58c3e16d2714c0790a571414295456f8b9a17942b74e278b62171631d85c49c4b18ec30c4e238a0615840c44e218b6216f631d85bc9c3f0e0c0574e1d89360c8c70dc05b0629386623a8ddc9c2f0dfc223825b054d38562538e13875a178630e861f0bc138461f784e1060d383e24b81eb030d037606e80db03a938360ea8e0b81b6049a704c22b0515381e11582929c0b10744bd41d589960752701c5990a4b18242924e0182d205fa6ffc4d50bda187c3184dfd81ba037c2404dfb897e12741354df9889622ba6fbc04305d537d61bd82ac9be713c42634df1893a13126f7c03d00a137b61bd82b09bd70cd42634de98896138a6f3c2c50b26379631385a69bc71354102862d0c5e16026f0c0f90029377e248832d09552d9e586807316cd37761c184e29bb70d7c141843d1bb30cfc26a85c51baf18ec3154dd5890612a41f08dd38c3617ae31785ea9ba313542ac860d0c65373e23b8dcd8896372e1bd84e29b930d7c14183449b8f0d6c1a04dc58952370e2748dc18c3236fe31d86389b7b120c2478325095536ee024808e9b7311ec238840a9b6b36d45168db7863a294a6dac321064e285a6d9c483092212aa6d8cdb103ae077c3dd4db18f9e076c49c4daf933207744414dad83be07844304dab8f9e07743c84da985c60b9400a4da782c6079c0eb81c09b4b0d6c1c38da385b20cfa253c483094d) (q (ReplayFast.packedGroup 6 0x81a7d7c47b08fe03aa7d6c16f03a13eae1c083069f530acc14b8fa7850a090c2c885a29f4b0894145434b86960252041c33d01053e8e05c803900cd3e8611984808aab048c2aa85db08b13e7e0658f9d95ca12b27cdc5b50b053e662fe85ca9f2f01ac0d64f958c3617ac1ef4f938996138a7c8c48d094d3e3e19985649f1b0f0c1ef4f8b86fa0ee2774c3631dd13dd61e58f749f130d6c1c4833e9f0f093400a4f8588860774078815f02813e0e22784029f0312747bfc4f1098115f62f48499020615f42014f7d974a329c0c18cea99c7338c5af813319e53dee2de83149ef3016c5874f7786d63cf27bac42307dd3dae1b184871ed53dce1f8847d02fd3dc607883e6961f3dc45898297161d3dc614d829f17a13dbe02d8bbc9e133c241d74f6b82c63daa7b6cdbf09d13dae0f68f1e9ed316e41794f6786d23d4a7b2c38305593d8e2f28f618c3612b27afc5b305e93d7626a85711d153d6e19783069eb30c747a94f5799ba04e45a04dc5890607b46e24f5589aa150c0544f5395aa16ba7a8c13502622d327a7cb33026632227a6c3c307c13d2e0fe82129b970d8c6e54f498b5e3d1e30e8e029e8b12442554dcb89060c9c30a85af0b72372a7a1c283067d3d061948f3f85a60bd2716c49b1c593cf6168831f05e93cee1b5849b00b60c7c79cc3151c420bd279bc28308693cd627080ae9e6717f42b64f319b5610ca797c1891e5612a231cc63909d13c7e0ec8f1e9e5b12447964e239c4618fa796c1891c623cae28386249e530e241a04f278a0a0bd270cce190b5d3c9676882f295c7120c5714f2381c2042a790c43f089e179431e8f189e3f10fc08e85d31d060702073c0e701d2120278ec48101d2075278dc5c70bbe0eba78cc49309d13c5e0088f071b52014278ac3c31ba93c4e6e984a89e2307741034f0f87860f92786c4831c8336cc0ee8e409e1716d430044639d2e0d020c6c517001906160c28463031901fe05c803900fd3c262f18614808f011c04a4e73803a39ca783c3d11e0b12842404f0388960522780c2c107f6098a038c04500e13bfe21981e51dfb046c0e74efb83ea05bc0e74391872211442734ef983da36cc6e084ea9def36fc2734ef58f5a077c4954ef387820f82778c2d106360bd2774c2d11dd13bbe1c58e911ddb0ebc775c5e30c853ba618d8e9105ea3b9e2da863e9dcb13c42714ee386f20c1a770c48b09553b7e01f808c9dbb0c1c76dc47b07dd3b6617085649daf0b841834ec983ae3b2276aced105f53b4e23e83f49da316e430a4ecf89de138a766c35b075d2b7621d8adc9d9716cc2f583df08ca0bca1a3c38f068d3b260f481c49d8f0e2c19083ae9d8b17442fe84349d870e147254ec184b60fd275fc38506a13ac673582f49d5f13cc1084ea783ca0742747c3771d0d3a262a086149d0f02241a84e1184b2384273ec3cf00290d0e1c483429cd716e4734c6231c61395616985c91c3316d417a4e03891638c26fcc58f0b51261e1ba89869b97187417a84611c6136b61e783cd00292b661b38ad89b5717d42e94af1864e0bd2577c2e1069d2b261ae8ac895cb3a741034ae39c82129a56fc169039d2b76014802715a52b6e30e860095b3009401181df0192029a56bceab0b922b5630e8e3095a70f0c21a4acf89e6138a565c16303da0722564c2d306892b1e0e681fc958700a415f859e957f0dd41aa4abd851e0a4c1128dec956f14342ca4ab5803a0c441338e0300cd2abe0a982030a3a152c0f9463b853e006401843bb853e006415e43b58776137c1da463780320a8c018463587aa1202319c03d00d508be117822d0901180e30185c9067d18c6169833e8c5f059c0bf462d856e167a315c051008205fa314c3ab0589189e10c82608c3f0a8c01746179bfa03f2111c22304d5184e10c82628c1f162426a460d8b4e0b12305cdff07c9142e12b84471c320fba235c50708d508a626a8589040d089e1148227090106ae05e859e8347068c23981aa857b008c2854267857a099a1f1c48507c50f9624283e480ff009403f4031804600c2091c0270245020601280808107009404142638042098a143c029050d0986010826084cb00841324105803e0412033c01d00cd018e00e806280cb00740324061803a0182142c029050900be011802e8067008c01942f7890e0bda17dc48705f50be624382f885eb121c17a44a9890612a2256c48309590bce24382f28c1336b46d543e7890a0f9a1efc48507bd0f8624283e08c07187c30945f98c3e17e22e0c61f0b81158630f85608a53187c29445ed8c3e17b22f2c62f0c1d155e31785568a7718bc29d44fb8c2e13ea2cfc6271d6113de31384f68b17189c2cf45898b1616222b8c58b0ae1156e2c5855a8a9b162c2a645438b16150a296c58b0a59178e2f285e28b9b17942e645c38bca170a2dcc5e50b7115062f285408bfb183430145fb8c1a17ea2f7c60d0bdd15de31d85768beb18ec2fe457d8c7617d216fc57d05bd176e2be860a8bb315f42ed45ad8afa16b22bac5d90ae9175e30485d68a9318242a445738c5215ca2c7c6290b1d135631b84d48c2b18d426a460f8c5a13522e9c62b09a9174631984d48b5f18c426a446b8c2a11aa2bbc60f08d50dbe2e8836e8ae7174c1b742df8b5e0b7a0f1c57303c515d62bb81e289ff15d40f1400d89fe003227dc4fb0019) (ReplayFast.packedGroup 6 0x3e5e0e781d11fc602147cb50fb86c60d6c51050f98716394287bca09088a22da87ac36706ca1f72879c5c90b823872878c5c10b9143be54b8443116d43b61b3835b100d43ae56a90d09fcb0d9c7f250538712414a874c1eb1d21439e25083d3090143961c7838914a9438e8718a7106c22052871c35b06ce202a870c12703a9437e3e2835b0f8d074e0f281d2a1bb374c25350db86ca203a86cc4831e91435e092814aa13b10ec84e50d5a1aa1f841b28814a1ab0db41b389fa9c7f38fc103504d83d636cc8268619074638f2869d0d306ca0d9c3ed50d393e60db440650d18712172431f8343219f392c753c07b1d4d43360f58de2a197057c6f150c9943e0d7c4e950c7944e3ffc43d50c5899605bc24f848091e723cc1ad88f4a18721e41ad887aa18343041ad83610fcd430650d83670fc942fe70984ac9e2710ec7898f8c9ccf420c73390a8a17b110c2f250bb9f1a3da67b485f0a1730df404781d4a16f0b4c1688a4ca15f0dac857505fa0be129a85ac35d06d227a2859c35d06c629b2858c23d1e4942be1ae8363100142b62658ddca157046c0ea50a9889e124c27350a7847a3b2a852c0f11ba9428e24581dd1ea542860ee8614a13f0d741b4836313cd427621f885aa137046c569506fa0de17c284cc16f1df607d424f81b31fc6069284bc38b09cd42561b485d0a1270d8c3cf4e8d87821234746502b83a238c40f2902b0c3139f673e83f0a1230e2c6eb508f88fa3832846c5891d513bae1c58eea9e4b121c792508b83ca375a844c5bb0a5a01e2843c0c51d51401e1bb90069f4308c47d05085863a0c9c527508188764202841c3c9089e10c24ffc16f03ea0742456c8ad0886110443848ad915a11144ff5081887e10f4436507f859e0bd283ecdd1027d41ee83d907d0fa60d943f3507d86ce0db44e7507b86d20d8c1b587d8a0f31fc41b689d8a0ef0324114507583d6081a839cfdd20e3374c256506f8b720bea836c2e901160d42835c32b0d9141a61c58f08a0cf08ac1465065889e3c62831c53b0b0141866ff83e0a0bf186c2e38da4a0bb03240628760a0b7292c3ae890f1edf0e2c7b75059871e0cfa82bc495071e375a802d0050f91415606486d68bc30ebc2f084a6a0a70e2c5225051818a4132827c1e7202541360f59012a09715bc0e34ad388762b4a824c49703d613a2823c23305252bc630d85b315e1411617c90438b7217c2820c0e901b60fc281fc07d15914046808863ea07b095c7ba503b834e0116022808ea073186c2544f0b9e160bd281bc23705f140d603d81d09da33b4417c42bd80420af2819c38f1e7540c62278a8aa05f113c51c502d85a63e22814c2d320522b22815cdbf1d2140a671382f2a04f0e3c7b750259cd60bea811c32705f540862f084aca03f393471844378792113c21b501d87160eba775ce911dd63dc280dc33507654066212840ca02f095c1fa50158bfa1904274501395ca36ca808c61d1d31403e2f2900d8c363a62805c48b1ba9402630d84a6a00b031c38f4ec5890a3b127f2c0c901493ea606489c88e730c8439c4ec588763b127cfc18319793b161e18ec49f2b0cb47cf4ef9892e3be27adc4191f293d4610d8fa89e9f3d447a74ab5817e2ad2787c43b1e1d393e0ed8e4e8a03005c2804f4186ba3d02041c0bd01053cee1688f3a868f0b641a3434386b60d0a133c02104cd3bc61bc8f5a9d0f0acc7f24deb87063f02560c04500d52aee0f58e3a95730d8c7784ab389de37aa558c025099200a455d8e071572009c5598ea315622b0423a846d2009024626484cb0121377e2418dde82570a3c146801304623a1c095500781120d4423f81d4a00b100420a86ba8a0b14146de5003865e0eca198c3310985400619782e11dc53ffe20d80f108863bca7fec0d902193fee0b481d09deb3bd40eb81db0f813fde1ae8ff69e1f08f47874ff99ff22a5c2208a089ff310f421d8a009fef0dac1b487d69feb1db439a823d0e893fce2508ff18796102a1a5c04906953fbe3c0878b047a1e0a7f6c0db01f93fae17083509fd30ae415e4e4f86c2393a7f3c3d300293bde2458ef69fcb086c14b82849fc703840934df980360f6c122458f8546006415a82191bf2189c2ca85970b1e16ac1218329058937e61518019063e0c8c1218df905893f8618f8323064a28ba02cc219056a0a8c00c8637057a143c02c8fdf8b2e09827eec44107bd3e5624683c11f2a12a27edc4411ba93f661ae82d305e53f5e2738dc11c61140e28184ac9fab0ce41cb4fd3869a023a7e8c4471bb939a60f28fc88b87123c18985c31cd1140609c8030859314041644fcf823a369a7e6c50509593f2e2478e309f93393474c4fad81123eb279fc35d1e7d3bde2538ef70c31018e25385770c31001e2cc85970a4a146400380629f8f0f0c21d83e09f8b0f2c1f8441387820f7a207c41308de103a5f6c0b317d93f0e24584e69f83112c1584fbf83d2392a7dec21f05093eee1b984e29ee30d8c1d7405788863dc202ac05700aa13e26c5c49f03663dfa6c4c44909c5336616882f29743334c1868ba09997362466b8ccb07f633626c4cfbb1b120ff46c54fbb87fe10046d045dd9dee17727dcc1eb1c763ede1028fb58b12191271cce391c393b4e22480fb1da605fa7d9c3cb082138e62de85dc9c43388470e40bb817202ec71c4fb19c6e))) (q (q (ReplayFast.packedGroup 6 0x44ca8b4ce911c762422885c04f146144160bf804b21fb01ac06b81a8a1df0ca481445c183a6422c2e04ddb8712376a785cf0b22cd422e877843f087622ba2e0d16900f645940e985c120a626fc53b8a59092a3aac2e68643157613ac882891e8b8345a403d91650b8214bc4308891113a1bc4755835b01960c8c78d45dd8bba0eba2e0c48522d201ec8b285c12116013c8a9508b83ba17942e9863d0b8a387455d910b1d56371c4848461211643f2885c75d1496032c1918f089c3b0e241c58a4a8b83442c4d289af0e4a0b6475585c90b9a17043218e1d1d22441447048f386c623ca297c3890a5d45a60b491688e930e241c58748a2170e248855169a1c207540749169218a445a80ad01522cd45a68b290e10026003c02782eaa2cf0f0c2194f1d89963c748705165a2c611fc0448e0d1c0206c488b5091942212548485163873a3a3a8adc08902d2445a8a9c36306b6288a8a2c36306b6287289fc52d0bcd40de87d90368807040c201513b8b02155c09d51239356077444b509b9f3210c2840c2f920863e32814c283047a3f6481485b700f617f484d81d49e4b08f479248ada10222b2879c8f70e7e016c50850eb85b243aa850c4cb21c2075400790a0a1d70e1c8798eaaa17708bc13550a180260bac073508f847a42ea81bca31132e220481b8742a07b287443c89910e7640de2428ae09f7305a40da915a83a7074c04481691c1a38047dc9101224612e47fd820b09e93ee60e9812b82d202240ea839d06ee04ac1a94f919dd2224a7b6c43f214139f677489a69b87370c7184e67890e0d8c7b14ad7891e2b5a72ac35d05a640dc1fa49cb82be13546f1855b03ca272c09d4df381961b9a4e7c1e51397046c56f45bf8b023aa20e9c5bf14de16fc0278a2d03a6122c2df84ab0ecd16fe2df81d3009e273c6f98a2306c6272a6f9c447207a0e2456a902f1f8618fc30e874514720cb420e8f908b7f074c02785bf139f458c53f45bf809e273c0e985bf1397288c193848b0eba38c430d85b31e7a292a2dfc04f03a605a456a848b13ae1d14141832d21d5074e0e98a8f03a62a8453f804f071243ec51e877505a60ca472a9159213216fc4928e1d14c5074e0e98a6f03a6272c12b84471f722a0a4e5c1d31506013c4e78a23139613c40da821103ca3ba452549cb890e443444e875d15c226ba0e9c1d313962a4c2238257084e0fbc1e68e7c9397074c549804f145a0b4c213804f139e272c27881b5098237cc244849d063240c410882f503ca3db42d849cba27e013c4e7848713f226e445381dd02be174c6f185c503ca44ec8a041d3809e074c4e5910109e2290488084f12226111c81e838307122a7c3bc83291ccd272e02789cb1482272c5068779050640b42e485b51e81272e0e9804f084e42642788169036a13040bf8df30912383418c807b042207941ad838909d618f431f85c722b217041a182831395074e0e982572202111c27a8fb9884e423c1f783f7010a0f346f04ddb83ba0ca48a94ae183ba032c84684d483a7013c0e98a4103a60e241698487139222ec6ed8a0c83a7013c7dc9145133236bc44189d702be0a0c0e9828f15c13ee624382d31caa0ca41c487350e4a376c3784e5582d20d6c7dc807b1caa3ca27dccfb9222d458e56a8a3ca2c30e2c526515f9e4e12b28aed14b1e5144ee03d8ffaa24705a4223913b010a448c1f783f104a2378256ac38906c6122c1938ad50b9218fc7948e4b229701ec0f28ffa9ccf42a4733863d050216cc8a582a6a2b738340bf515985a63d7a8abc61b0c3217fc820cdbf1dfd39f6223904102d207540428de11cf945562e28340a2a7032c7844ddb83ba376a8a8c99d03ba221a76ac4871da9453e2e485b51fb1074e0e98a229397272c4728729229b0b641c38e1ca29708dc7ec51499fc606460c881cea22f07ec0e84fb982de127c8708013222d2bd61b489f88aa3057c7dc41218bca2bd2069c0d309f61544090514787960fca7acc48f1eb1273e84f89ce9c27384c7185145a28a111421e8880a28b275421f8864a2870b4c6e3514185a637224e7c9cf06ca0d6c4e649cf939e0d7c50d513ba27638341f84f0587963c12886d10d087a10fc4344f2985a63ca289fd13f087a10fc435513f93ee11144525123879e0f34891513d947a10fc4414fcd9f9a0bda89dc47d079e438289cc36306ba29c289bc15f040944d61b1835d13513c961688f24a267288c7558a16a0470d8c811502986ba40a2820d041224536766cb8c730752367288bc00f05d6445a890d121039d44c61ad8a24a25f07d4896c06b034544ae2418f52a25313741f741d38506074a893d12103a1449637983231125448e89080151ad702148704c5fa24635ac1d58c5ea2470e9c1d28c5a98bb31746b483a91add44860ba81770029447e1e780eaa23b124424788d6a237123c2488900a23308941465117899605d41e78480a1ef43dc21e843f10e53bfe1e4844f1dfe3c6288aca7f087e2272889caa1087e22ea888d111087a10fc43a511191721114505510f887e20da886c89b088a27b2885c38b13393ede7db84e8a11f0fbc84783f6a21310fc4535107871e3f0a882c1e521f9440e223903ca203111c85641d386b6174c2e285d10bfa0e241a18f8900f6119423084351bae046c0e950ff87160c8477b505985b2416287ec49f02de) (ReplayFast.packedGroup 6 0xc844e140c385aa1ddc095839903a60a1c0618f470b823d0419b916920a62f943498e3b0c7e18747888ddf15aa1cfa349c1e503062b7c7f18cd285ab05a4061828703a61a4c44b84cf06b63c3c16a8a4509160c84718861b0c3217fc6df8eff1d2229cc0f284a11f2d3c3e1b1828703a63d1c8a28a110112122c8154897809e225a4e1c32d0e99225e061828703a63d1c7878f15087e21f4445889705a2122c29789c29e2b120c7a48f152246077456a887c9e1f074c143808903a20794787843f10fa3ba44454693809e1a4a720c1eb08c51a4e061828703a63d1c34984d306c6265482688f68d27074c14380c31e8e1a4c21f887d15aa0b7444b469383a60a1c0618f4709063c3c78a8f41092238c47a98e410c32448c349887c9e8f42141908a109e8323dc56a890c9e2b265456a89aa9e1f030c14381d3011207440f28f411e1e3c5419082dd10f93d062418dcb21213c5614381d31e1e077419082dd13293c464868ddf0eb13c3e4d081dd1115030e02780c29cfb24843b790eb14b50a1e0b482869ccf0f447f34e3d85b2185482b85cd03ca40d41a04ad7a1ce0052143c04f050e2b5c5474ae18112074256bcad709160a1c570873910f60cac3744ddb864a1cf2570cad7050e2b842458e310c3616cc39d8f3f10f52b8656b85db09160a1c5704daf86ba0b4c6b5c38f13612b8639d88948bb7122c044837703a207540f2811b0bb52b5e2e082871525237e24a805b1576237c18a4a8188d20d024e1ce311363186c30c85c71b7e433c1a048f38b663cf239dc43b01e245d239cc3c30876270a34fc1ef0a291a76245901e8d0741c41f046719d223d1c31f45db9c62186c30c85ff1b7e2b4c7258281070a0d4a1c8cf7b0c310b561709162850f013c061828706c60c9c1c88ad505ba0b5453f455183ba15422bcc43b22dd13fe1908ad688b326c40ee889e85ab07fc1b1832705ba2b542458097037210ec20f8e6722de129c30d91790bfe3b2c16a82d715ba0904078867109fe03bc27d439186c60c9c16e8ad50722226c4d6844303ba107c733439186c60c9c16e848b0876426216ec48b011207440f28e310c3618642d98dbf05ea45f47254287818645cc09583910eee15e4510869d0d3e43ec3a188fb07120cb46ef861b0c32188c30e85c71b7e178c8688e4b1f860eb40f281ef03e20ae47fd8ead0a3e01ec2d085db06820b7414382971eb611622bcd1730186107c341832d0af11a0e1e19173091642943714579a2ee220a1c8c12b22e6074c81b812b22e6030c24581d311e60e441ad90c313221cec065832d1c62423431243918e7206048b9848b090606e420f84a71ec6186c30c86230bfe36fc2f18add207a0e241c88ef71c960ebc2298201016a07cc341857891e723cc196841f0dc6122c0788f1491e7122c479841f1b5e2b8a479c4d306b623cc82689908257022470f812a9387107c85240c3818617040e98a9a818717040618a928b9344ec10240c3818617243bbc1691ad644ba349c38906c636fc2e2915d1c7517262e0917f0d260d8c3bb807b1e5217242da8f410ef11dde7fd81e51dd21d541c48f410b6236fc71d89268d2717042768a828d2308f48378f0e89db02241bb80ae818745fc1b185c1230638f406188630de60ca406584ed113e0e241d785df0b663d02276c5c101123fec0f28f9081870d8c2e09183090a39f406189c71502376c3bb40c386c617048c18485018607747b685cd09da3ca403d8ffb03ca432a276c36315c21d7a061c36302d217048c186930d2226c43938389065243bc2768ffb15be01ec08d8f290b96171c2fe85df0186459a276c1690b8226c439390ef06520e24348869306c607944e1807b1e5217342e386430bbe13b4061c3af075a114c22880c30a29270e2e081690e4e0ca416983632306075470690e11e163f8c70080e91e22113c0ca85b7138617bc20680f1082e3d3273ec3630b8202247fd81e51dd239f48c08754a307110c21d88b89c7b45fc2e0915b1c7a227c431883907122aec31e85b31e821bca71ec5c122fe249c8ad8485139207ac71e4f119e821c9a71ec363092e38f40ee8f111bae032c1c4875e9c7b1c9c4d88f41071238f42d8518181963c42897cefb035e3f8c897517f8b8229028bec385059e3a3a8bdc0ed20853c2e0b481d502363c2a8bcc32706c6457a8bbc0f11ba7374c2565175883e45ba8b9c443087622028b8c11b027545be2538dd39ba63d3239cc32d0e7142862de86189e2307743078f10a1330d8c1938e310c3616cc55c82f505a645446e55043836e38022ebd0431e1d17062e081d30bae2a127dcc1e508c5175e2e08fb9151d146e28d85d70729416e0d884251be1409e2268f929f73416c8508399213213c42e081b51f7245a403d804f042207948b78a6f06ba283c47a90270e7945be5378a5308c7125416c838f08c613aa8b5c28320b135ae0078d6aa1fb0e3c4ee50a1809e416c2e090a122d6229a850c16903a6127c0d890a102fe021487e516b8b82416c4dc916b22db29bc1ae8a2ca2d7077421d84850ba636fc48c8a6f14a645961c78abaa2670774865505b81123ee48b245c18b8242640da8fb922d202241cc913320b5168e2d182849ddb3bb4275516980e201b4007914382ee4382899c5c1213206d47dc807b009e13c410881e5071245a431e85c72286)) (q (ReplayFast.packedGroup 6 0x106420251c386560dac8954ecd870e3b328e0c2b3058d3c261b38f088ce30c8433851bf85a20c748af51bd88f60d54119828ca113422417d507583be41d243dc87b0dd20c9c37151bb910a22a419486f290f70cb4195887a9ea73e5c7a945d5872a020429885d4a37325b40f68912a36f0dfc15851b59b520c1a8d9c5fb0c8146c60ed85e4a35f120c0ed836d201d46b60d7862e9c5f13247174f6389060db40ef8f62a35713bc19a84be8adf15bc1a05191863a464470151a988020ff469f4e23892e388c71d51a781ca04328d2c2b5061a189a5c0cc43187a0c445c04feb86e63faa8d1ccb70306349227ec4951c463a42082c4fd020946867da90eea33f0d942f2519d9a56100468f519b82c6061a6ffcdff1fb946661688f279e4e129a8cbc16303ce061a8cac05b1745464e17e8480a323186c2d98cd8a31f096476b518d84b23dd27f2c1df1fc9406e1bd901a8bb710ec2ed4f1186ee3c428b3c43b22cd43062798f8aa15f42bc8604f8d88763e32760c4471d81021e1bb80869daf0dcc76b4f1780263c5a02cc01d00b1015600e80549ce305d40e74aaf803a39c205dc0b101750aae05a8aae800f007400342a98556138415450bd890a42f28c5c4850bc946261af85aea30f123c19284a6a30b03b41f34ae595ca12a28c1c0c906ce0eba726ce4d095946061c48e3aa2ff0654240453380fe0c4429985231f4545861e6825307dd1bd60f486f482e705cc04a4a71a1ca45845384fe980323fa28a7c38913613c7e78f8a64a05b453c8164f0782ce3c1a8bec11d1d91449689288a8a2f3096c1585177823601ec0e25175a2ea28bc1b289d8a2eb0d8c1b489fa99bb3d3c66e8b41027232028b9c1e7038545be0f581e91051021e0439010a2d344dc271515d82fa35528aacceb16a604e4647513b8a1a187e00c861ea26f3964057512f844a005275aceb50069448e03581a8a217077489b50fb887e420a878c4831ec543be0eb81e9040d43ae0eb8e8aa1cf076474550cf85120a9a861c3772185432e6928d5309ca355a861c2e9010e42c61468354a14b012c6f050378942415c24048e3a06e238a851c5892133032c754509187e2423e1e683cf211b012c00a507182d605b400a505782e205cc00a4dc38916370a7ebc48b1fad414e23082f291c724ec0f688e2a04f0e148134ea183d2075c2758ea10389404e0f381d720251c9e38b8726a09b03ec0a64e5d83d2397281ecd2519e2080c62947498e921d5c1c7874a91ab24ac0f688d4a06f07ac0f488d0a06b158431f502b86fa3b3a020c041008612027a4c48b1e9140a61c1854ea04f0ddc1a7501f82c6383e0818e0e951b040c546501586be415a808c2e906a13d9e241831d1ecd3f0e8088fc293370df456747278e4e266a38bc717063a1c5c19587189edb03a47b680c306fa0c6427983bc9fcf122c7894f6d809e03a47f38f911ed93f9e0748f6d1f2e3f8e24587389edb3db47f180e89f233e4418e832b0ea1263e19287448e2f263c1928716957b2af46fa4fe38632030c7f189a794821de418f8a668e4f269c18f87269fc713bc7244f979f2e0c7419586e49f2f21dc19286e29f23285419287429edb03a418c816901860ed488b8089073d3d4e4428893063e1bca7a2c49b05b20a0c1af838f117243c419f4f1586fa0ef2758c11b1d613c4604483549d630a0421a45db878610c2074c04f01d10b761af846281d30b743bb85db01860b7427980e906fa132c271844d14ea122c7888a7f06ba0b4c7584f11891623ec51087431b6618642de8a1511730e3c45c45db82d2176a54cc2d31531176e2ed82dd0eee03a478889c3113a20dc7a286f09e23220c3bb88fd09221cea2edc5db01d13c2e02d8bba85bb05a416e4ee186ba0da44f649c78942103216ed08b01d20b744e34e1b94460d7c4eb49c7938e386c1ae8a7f1386227270dce1b113a3b843784e1b9c3612148514e1b938a270c4304a31870a0b4470d4a0b81da3d324e3ca3d1106270e245873a91730b6470d42dd81d229d445c85db05ba0da450448b98bb628f2074c16901d11a4e1c283b481d3030c78888ad1e2a03a422cc4f306fa409a074ca4101d228c422c8897090a1a4c81489c711711a4e43a89e5131a0774349445988b2270a074ca4101d222e45328a0b05a20da44e340e98112445c52081d51fc6046c87080e903a20794706817f032a3c741678f531e1640541b4849513c93d4e2278a9f141a10341b48417211d3c56061837d099611347674f119e2a3c447a98f6d14cd3dee8aa85d29edb0e3c3bb8a410ef23ce44934f5394ea2a0a79cc35d05a2126c02d8f388d270d743494f11a30612145208a7515060d744e488bb1e22299a7a6c1b702fd3d2624a849712153d1e0da82109e8314340194f259f6a13a2787c49d1e1d389e71383409e2b38f40614f1183ba1a4a71ec37d1c793c3e27783351ca538f6277833507792a661688a4a94eb022470f4a3194620d741af89d8946328941b489f0938f28fc4e38a0b03ba42c24e1ca4d1e4a27c244bc2d305b22862349c38f1c7917063b08325149d074e7cc8dc881870a1c06181d31509030e14385c103a6030c54c88970d260d8c8854897865a1daa349c04f03a6170414380c3153228c434981d30b820a1c0618a99146205a416e469395aa29d216ac3c90865030e02780c28257) (ReplayFast.packedGroup 6 0xd6c1c48f1b068135ae1938ae2990b3c041608e8096a3003c07e4b4783b644aa59dcdad07e508ce1198290948f079c0628ae48937126c20f831d2331286e11e8fdc941f137c158496f818a081c2c4836d09a917ce0628f9c8a9b12b403a852b0c45046620f80f10886057c1f085f30a9a0462422c1df03ae1ec239ec36b1c311cde7f0873706560cb4507473ba3fa47fa098cc8516a22cec0988b468e6f3f8452a8fe106522862394ca47071629aa29ace1d14dd10b61c48a8a82e705bc0b943c78e521cbc1938736850f2b040d341c983c21114015836d20f9048e22483f481ff0b646b5405f83aa073c03d8fb880bb013c914847114a6048c8b190e708e248a4529812322c6122418e82d11c0618646df85bd00ba38ec18a81ed0859017623892290246458c1c2805d03da25c202ec12306ee11c41a8807b069e294c18e8e030c321574914805d22c60a1c02f81c9078e03fc0c2842d80b61c321e3c40f04d2440c14641c9863a370c701861b0ad20b44241848902c642cc30881c9085a1d92143c96d21661d82091ca5300ba12842398287144e29a4842838f1c061a7409191b8850f017c8f58a53245211cc1438e030e760b441e38895071e0d7477c89b110890f1e91482870e76017c529846f078e427c223920704a242941f843c785a2380c241846f232208dc1f784391eb2030c0ec922f12c10a1e5299229063a1cea02fc4171d3211cc2388a5300ba017c8b184230247289c6d78a6880bf294c02e922912e242cc211876080bb122402e861b083e12a202ed229012e120c24485690b660a1c39e8a1b02c607b4529831d05a2380c796869d1b86184430c805f00ba0e3c1e183c70aba061c0ad896f20223a2c09185350101286e914873d143611c48b18970943736dc50d8a4321430d748ac4a1b9b6e380c9148a1b071e29ba50dc2d10c3216f42448473062a016c3ab870d06ba26c239ec489141e48b450d873d064a36f485088b8a45b283c238916321cf252c39e90b383da058c02d83251e590a1e2b4922908e20a1c39d91631456252c6edc11d02c607b40ec81c08e77283c50d8ddb0912380c30c85bd11721cf2143c5b3245a25bc85e828706b20c742b49229091211c4859873b21ce07b403d8ebf0d3942ce1ae8961202204748594287825e0a1a4b7c4d31c491cee39d896ea45f18642de848908e60e3c45c89b10e1948b60979229245a07641438958a45b04bc2b480c314a2256408e9010a45707ac885522989422462913c2d1047a0da4179513983ba42f2898c0f521ad28be89c9131145d489626f922389ba0a9a75ec44b1ec939b65bc809916151bd637a81eb03da1c1a66fc2b705360cf404085371cda145c2888285000a00ba646c33d1d7932166428cdf026a3232642c13902663212910c0d9242d0d261a4808e8a33165c309400b82aa1462003c2b5016601cc18680070012002a003c07301660c340034613856a184a90fc339073d4876149828d06ea0d4290dc1d10259379605b8de4a4330b042008262800f001c130456783ae159a10fc21f04c5379615b8de4a42f089c00a455582b2155290ac6cb0da20c9c36d51bb8dd645be222873098ff110437048dd86560cb451348db93660c9c4ca48c99192236c0f68932919307ac0f488c8919723740f581e9119524c68b7882b03da20ea43dc8d903da24c220cc3c10831055e43d91ba82a70e0c153414f829e31fc0a98c80829f053c0ab8c889e030864780406581660c3403251c1856a0eac1654e73852e4702005ce73000e002c13046f58dea1bda463c1e903d6231a909c0a11f093d9e2478f669c4b0b4418e82f49b4f36cc7128da69db7096476d8ef0a4231354907c58921dd426e141843d21360cfa906c44b1bb9482e239847d08153aee197856484cf0b641a040cd81320332041c2671d76020a904c47302fd481e22383eea40b10f41b685e4a4070044173808d157d437686e8f8ca1bf437c1b383611351449e8939121824a4482893c0150116449a876d0ed10220d845364f2583d23c94877520183c20d9c2f24593847a3e3216fc08913fd06f60de8340801b0b7c006458d8b261632572c49115c947fe514832d0e8147f6193832b0ec5100e24c8402a3f732ec5df81831a5147e66d391f78236051a8fac1d71bc5038e08480e302fd47ce0788fc6a3e3010400a51ef81da380220acecb2011066e240841501ca066c08451ed82d605fa8f5c44901f63f128f4c44907e1096e1bf825b060d3cae0f68491083a466c7958e98a337040c8cd51e7817202c405e8b8aa3cb0ea40674fbb89923eea70ac48f070e385275aceb5044a00d2808c1ed02c607027a1c2d91e85298622383f6947700fc80849359a3e0ffc656477394c21dcc18f8a3a91bb24d40f688dca3c704d414f8872992302d428f45679b4e079c2b34c87990e324467981111975321e64381170226329a643cc87022a31e28f0c48706d617928eed1dd23bf107420f8a94a3bb2a6c20d8a9ea3b705f410a51d98b5a0b2a8ebc339011d475610f82bb04c5474e0b181c29637009c0128b1aa3a31cdc4f2805b11e11b5640786d501961f2a8e7c4ef0779317662f8c5ca39b1e7c081880e81c3038408451cb845609aa8e4d1c90196032436651c98e32031c3e151c7a37a0d5488c83f2875b0b0c15c83aca38b007400f818a8833)))) (q (q (q (ReplayFast.packedGroup 6 0x398472f84a102ce01949108007007a010401f83cb01ae05f4097804d1be206fc14a8bb900c20e845c182cd161639b47a085a883432e0c5bc8bb716162ef473680b119bd01865fa8bba800f398472f84a104f6001c0b3826f00ca09e4030408380a602cc8f380bf17ed019623a840a80c3398472f84a107f206049108227006e010401f80430796035c0be804d1be206fc2258149245e06e403080651a720ae46a04065856a0b046a84061852a0184041830d04ca166429280651f462fba041cc53003a02cc6ab8cf116b6352c0aa80230a29018614a8083243a0e741d08d39058a16ac2918d3b189a02cc039806081072afc6fa839f03422fd404141a1834234f453883a9043f107c54241a197ea319a041cd8d1afe303c0418d94833f1f4c3f087d51fee3d620cec1eb03be08a2066c2b505720acc6be40b9937e107c4e4400985720b2a003c27904de02e40ce819f0012001c6cb8d81061a00fc6088b750132012c366400980e64572003c19f007e00dc05c819d016639840c0827904de01842918547000e361460583ab019a2dba003c0370166060403085270b3a00fc06c82b502160fe41328263061a00240038d9f02aa345a0cfc19d1cc2060405c827904de0364897819f0996132457d8af915ee025403982b502160fe40d0419f833e39820d0c1a10b3214940328aab18250686132821f061a3642003c0b3056a001c55780391825067e06c8ad1252906767308b2d033a2f347378bbe833b067c01e819d03422bcc9104b2d9cc20794596803d033a068475a9220965b05f45df4ad18942397a05cc26f18d231bc15a827918e62b4406c8e61188a06045968e5f0046128494a8037007a00fc5c68bf9061a02e463b81551d094a560bd9216a527085426e8e9b02914a462508ff3079608bc8f8528f818e1ef2946c9751f7e26fa5facdb51526299c18d8a4097db2a141c58a5896ff02cc5fa4b7796ee02c405c8b7e96ef2fb45bb50b9a1720ee2818d031151d263e18e898ea4ef49dc3ef836713f1398e2418e62a517108c7f94c838c4e2ade55b8636835700940d54b3799062cdc0998c8a9b8336cc6e09048a5134a249458c6e9747007400f8ba2a5170e946ce5289874e36728d4cd5d235232ea83cd07906d60da43f0528785c20ba40284515857214528bfd05722fd4a1612490ce9d133f941b38e88a0df0da411e906f143522c6184830b178921d643a8a03088a22c243ac443088221d2727c443088221ca71bc25b08f63b026e3ce37040d071608d81c4838715a42e381c308d2371a29ec0c7065a393c29e852900f14a0e1938f3ea503108c7e2527f83d249e293eca3d087a275a93dc3c908051ea61c487a8a4f3081c74ece9d1d3115be2b791d28f5301f41b087a89c7f07ac71f4eb39d6607a40f68796a0ef0d9c83b527786ca0db44095275819241d2939c1e723a549c606490eea4df03247845239a472380a936c91f08762492935c76d08761dd282ad055136e20440628764a4d31d9c39280c90db13ea65498fa9104d155616185549d7f01ec75f5267811a0d52189c2d9071e0c4a932c1ed1d21498e0f68e3a819b02c406650a78882429a7c1c4931f050cfe065833e80cb01cc0325203892a425a7dec28924053d0e1af8f428833123420c42c785720b1a7b6c3d71ed903a61eb80e885770aec7de4627856a189a930c44b1c5d406e277901a95df0dcc5774b1b80462c6a79cc31f1e713d662438f589173125445c469186d21a4285cc3712171433e1ba90ce9e530d74794522386f6488c1de4e93839a3a4a1a4c03f015a0d2292fc37b054f111c12b82a6a4bb09ec6f55055a0aa031c06587cca0ab4154391441586ca08f41938414a0430cb48108e50867f43bc74e915882a70cfc1408152a4b7079c92450ada15a030a92cc561030d495e1c59236a15b112c856525583ca38b2926c05b0a99466e1eb8428893312648cd4ecd80b6493204dceab01363b32929c48f064e0d8c71892518c3616cc7124f81884a3e02927c3331db149360f6816309f948de06492369ee3032c1948f70a497041c075524982c638b270cc4871c31491e2f583bf07bd4916279821487230e442534f7b86c201f47bd518f865e463a921c0c521dd429e1b490a68e7b121c39e500f8906403a920c44b1f2548fe1e084029e170c94785523d83be16ba282c36b0a0a389291dc0c51b7a48e674e90eea46f2aec7da9074a46b13241708616a4672a7c2278aa0a4630dd4223828904a20aba7c1c3c91f0502d605b80b51c9937460f0802b06da37440a0522f87a604b2916c4452401062e081805b031548a604490e0a41f03848ffc1fb15bd47f60d8862e88e705fc23984c283a70a0c0e984309c6f38dc0c351b982c618428ccc5f90805458e15a82c69dd70c6c77543a383d24364701869d0c4a0e8c9075159865a380a16ac44f05a93d1e18d92269c9707a474841fd873e02240fe4a8189e23d1a530c25714c11ea6725863d0ad2171c54081c28efb1ea43bf81d70ef91ea60ee81d90f51439e0f081df10b1427e0f081db109d42165878bcea103003c028507d8096399a7f0c2b106ea3ee614982a89f3b13cc7c94f33847a42020e0c4331e66070278dc16715af3c1c56b4f019b5a03ec0914e81807e023a631cb2d053e318a6dbc2e905ce378246bce5d11ad17761c485dc9b5f) (ReplayFast.packedGroup 6 0x2f561c583211fad2f4e4ba89bf14660324193923889ff25d452c84ff14ed2f460ef91e0979f00fc0284bcb86563c9a0e1c1db03da46041c4807d038618f23d4c1db0f512ef62648371159d2ee60f090bc8a37076485e445389220cac8598ef91b8248e405b82c308a612ac28d4bb780b6058c0f68bb71c592ece0f68dbf1d062ecc71d44fd80b613f25dbc55f1c4615a45d9c38523a601ec7f54b8d80fa0d847ae4b8789ea37725c2c4f304252dfe1b4900e96fb047414182d900fa412c1a244ff80fa13fa5acc4e102992d5e8f78dd296ab34fc5af8d591a9e2efc5888d34853f0a7c5ab829b052e2d525abcd2f05462d5a14fcb591a860a7c6984b7b83ce032c7d8924896f30d6c70a4b7588363bca5b7c1df018a08224b7c1df12dd10be9208f6c86df03b47e340bb82c649cc0f38f2d0176081c01c809d010210bc1b74b6d88963b9220ac369047a105422f84611ed23f725b5d0a720112c861958b20965b05840bf414b8896052a591c4911cc52c868538f6096330e148604b13a00e3a3c09281a096230c446414b0f820e271a121c21904852c2e192924c95f70b4470c4af981f611247b94ac3888e15ea55fc3851cd12ade2209188956b0b448dc4aaf8bd6461231dcdbf24c5166627281868417082c2714535863e3362299c33905150cee02d8b88801b0cec00645278a8e2f2a292c2371dad148e225814c882b110420a451788820f046ff4515a3462eea260c16915c1018e168806288c70de4801440986f20eca203c36123610eee2a38bc8872f0b846dd42cb83b2076c3c942c787161782160c82903c21e52132c42704b20ccc25f84dd09be3b720cdc46f08e20ccc70840d986d63892066c38f1e8501fe63a83ab1b35019e15180190432184c2c6824480cb2adc3094053804600a4591403380fa118a003c17d1cc2397c250818100ca00cc029800701b2019c13a84250846101c06b817b034e06fc066819b23e236a411882171e2e025c03f8083873e0ed203fc12f07f20e5c5fa807f02862abc6a58cf10106360c1328d74810702fc6ab82cb1a7501fe15481491d3606e40e6808305820b1c01483bb00fe36641658d7e877735dc6b982cb82aa1302163cd7b1b1e14cc606407f803a0a5c03f91d51b0e055428a407f8b2a165c29885ab00fe0b1c60a42c19a12341468a8d0d1a1e2ffc14b8c8c80cf01940198053000e102413f406581b2001c7308e5f04fa05ec0be827309420194019805315f2035c09780670742018416582c108160f4414683bb0a2e148c2898ced0c6e2d2a291c2b923b1145e15c81550012169c00e85230166145c62745239586167c0128c0287770074677815518a2350c69883bb16b1145e6258b2b157e3142160c0d9000e09f472f817d1cc21284033817b04e6019457c80d700c204bc1fc840b07a20a346a48d4123aa16542868d370c762d82033c0071cc2397c13e817d04e6128401983f903020b040338d4108160f4473380370a2e3f841464517873a352455a8d5a80cf03640038e611cbe09f40bd817d04e61284032803315f2035c160812f07f20604205847b07a2399c2918fe1051a00dc033839d06ae145c69e8521871e14d228bc3111a9a34cc132c6130b2a165c28685ab0c6e39cc5b840678a2e09942cc85970a4a16ac7d1806715f602cc5f88e7317e5145e69685210a2e144c29386371f462c82290c01d1a0e2db46bc8c6502aa0eee15f80b30775145e2d6851706720e6c04180670a42143431b8e7316d5145e2d685171d0e2dac15182c6858303647308e5f04fa05ec0be8273094201940198053034e2be406b84dd0286085416581d503f10996160826495f73e8c5bf806695f309f49484af798c631aa579c15f11752b46242848714692afe00c803185660a6c1628e9f00612abe013802300522d0a555c1ed12711f4e10c84c08e6f0c341858d0a8a2b35fc6048d87004a14522a3c54706220c2c6b145479aca0c346b744c180420b0473f42bd80223f4a0dfc4c90902068617482e7002900ce3198e611cbe128400380331e1e10946c581670362069c6f884c115da09cc0fc839d09ba137c7ba82b101ae04bc0a481cd081646f41e88e67208e0af401b81a1037d00ce0be8032819b136475181488067398472f84a107f2001c06c80cd059609f413a8423080e035c0978167034e00fc72c819b002a36a410b8f1705ce08c404b925d1d26052426e8b0b073e3e2c01942cb9cc2059c7308e5f0942069c1658523807e399a165caed1cc2397c25080d923e209a420540cd88120b2c7308e5f09420fe4003928b01ae04bc0b381a71cea0af410b83d11e0e3c5c20582e30462025c6f580af04fa0df4585803380662c3c84282a317b500ce019854717ba033429145478e6e0f1a291c50f0a26165c2d68263058a2f5c1d58b84857b398472f84a101b247c42038bd317c22ecc58c8b8d16fa2fa45ec8523003202c415c815505790b2e7308e5f0942001c20b8409081606fc1e88e670a46012c1654523852a2c3c1468bcf05462c42204ce611cbe128406c840904d2415c0d38e7523e10b2e20b8e611cbe1284003928b2416102c06b81a707a2148c165844b1fc1148e73081f5252506fe5898023037d0b2e5c180b90e6a03143ef41bf970e2f8c5d68bd516f62f440aa802101623212030c44b1bd9001e13d826f04f2)) (q (ReplayFast.packedGroup 6 0x34dc50b4e5986ea3f02717c919064e23f24e6c41f1035067e7fb819f06da0d844e64d7f86b61f623f2c7e50fda0da43ee47e586d60db44ea419f89a63fdc3f2819e965735fc5954e23883a2082626c25f189938660ed8b8c9c2b097c20f891e9bff242419287029bd31fa471287f69b0f031c1d84d7b9af61fbc1b38a2c9af70d8c1b58812990b123c248890298a3123c2488908989b10744914c4b923226e405d897097071b4c1b687309657275c1b687ee962331546288b2b189631345888b8298ef42d44e8835f1439313e6bd8c76920b26cc1b1899490bb37a442e4729891a2412216c42d0e512f6e5ed8c4f13e5318e40b81e11155217663187e8909332146c387c88f6f1edc3c681db10911ede0f081d90f6d1f2e42e878d03ba1f2a42ec1df03c221726fbc915064e23e26fac08b228531ae0b48efe91bb23746354be1881e419c5f04dc3a0e205fa5f0c34f08e22f8245ed253125920ae41581dd03ae20a2415c8bd03b220aa6becdc306ce0db447448f59afa23d41b3879a9bd30dac1b487da9bbb494c3e14dd19ba205fa6e9c32b0fcd1c364ac83250e1937465a8805087cb11941f24dc38f320d943cf4d9fa1ea20426cdc32f1db136661b690da920b123c24889049a1701346854a6b86be0d945354d979b2a1f7c1af88089b2b0db41b089ee9b2323bc1b687a49b1f094c0b58bf29b1b200c1af87da9b0f078442d49e986c227a249cc93903ae0774426493990c2076449c4d85888e38ba6c1c83703b2233a6c0c83703c21e926bfc36b06d21f7a5bec16316f935f61b590929af7075c0ee8846835b04746d34173958205cc0d64d7984a2481a6bbc04100a135d620e8a389ae710746984ced883a270260ac41d153a10f45034be982de3bfa57ac74506d2298439a4a298ece0d8c3a249d38eea10fc37849c793a627d41b48a2892f725ec516836513ad25ee1b18af484bf097c20b8c1512f60de476d832f1a5d25ee12f89c719da10e426e84470892107451c8a5f116a281c7b381dd03b227044bd81af17d133b64e3825f082e122c20e8a3914be284c718861b0b660364410909101f2012c67649c782ce097c20b84a11ae6136478289c7020e35d46db8ff304d237da6bac3cb082e451c11381bf1bed35ce12f84171f8a03e41e583ef0942440c0b381bf046e47ac2458d7313ae1d1450b888314461114192838f1b7a0b641af912b03b226c44a94d7389162a6469c8e6b1fb20bcc6b2c36913dd35460f2910a938f0f2c4e34d39863a34de19587529a1b3f1427084dd228e34341de4d2f89ba0ef260ac25f090634bc60a82591a7603ec245841d15162a7427f88b5087e38c430d9201009e208260acd2f04be305469b80fb083a2a2c45a8d39035e380c3b889c12146189269ccd2f083a2a2c60a84a514be0e2c19b839d1aa534de6978d371a7208dc20e8a392322297a6a4c4492099350e20e88b49a73097c20b8d2f14c2305469b83f307ee11ec23e846f079a0f3c22491ad211a014401f8f1d1a7134fe30485e49a77105c1f98c8d879a323269cd0f70efa436269bc41d14720d8c5454d31953a10fc45a4d2f84be105c697826f1fe534be12f83cb0942105c1f98d2d800e1032686c26d1fe1342e20b916107de11ec23a846f1c85341e20b91ea99df215c0f087c499db105c7c38dad07dd251e4a383211295337e13780071f65336636a80c501921d8a646c3cf17e532160ee81df0f15320e1b4912a94271d3c50983250e811d3e195831d0e9d31de42d81d91265274e1b1836513a531ce220843b140931ae3b083270e7d31a606381e11e11319e0f28ec2981311048cf477d8efa30240ed81e11075319600980fc98c70db44e84c4f86d2289a60ac41d0e75304e58c869c98230b841b98c0fa4ce00fc1aa41a98c6606a23f2c35f0fc9303626482e10901302e5608ffa850f05bc14381d09813077c3be496186ba0d8c4b04c0383be49ba5ffc1d912f5097e20f825e97df0e3c7df4bd382de07d481d89fe89ff13fc52983250ecd13fe19683210ea5097e252825f23b90d062228dd084bf2f4c52c825f09fe1db440d8bef14ee0d8416c838f1b7a186c2e3834100f601f44ff897497df13cc5f74bd384be296440d89bf0eda48ec4ba816f0a0a28cc6de8bd314ee2fe61b080fe97a7132c1708bd297e7013400a4bf182be3a9239ec2d10e792fbe1b884c90942059c8d692871e3612045a8803f1bd246f25f4c1f504212f8e1b883bc80670d840194be188f61032189c36b06ba200a12fc4a523ba296427f8be1091e128420b876d064a36f430c8dbf0b7a2f8c53b838f06261a74946825f03ca132c0b7840b03a211ec0428f1a97c7128420b816720fa2c3c0df4be189e606bc10a4bdd82de2f740e844ff89fe2a125eecac1035913fe27f8a59009e494c5194bdb86ca0d8c4e84bd783d2370a27fca8509fe206c8ef8bd7035e26fc3b680c9065a4564714862297af206c2658e0117ae26fc064876d065a314c5ed804d05fa3c6a5edc4a5066d2f667178a7697af12840b781f513fe3bec0d3803f01b6011473381be8a7b068478d44ff950a206c8ef853d09fe13249438bd3809a3c6a29ec81b12ea2f5c8458ff917a60d9c8ef91ad01ea1db419680c722b214f43118a770bc613241ba81a1075e3c6c1c28a3a97af206c4ba8367090646c430d91590ed9) (ReplayFast.packedGroup 6 0x76c3bd484b9096076c3c7485383ba075c36e483f907e214c0ec892a907f07740eb883e8d8b230c0ef81d70d893dee7bd8ab5064a3d7e36381e10dbd2ad642a81e10f85230e36381db0e0d21060638b0a907726dc3e6872313460e2c810482b9186129c30c855d0c3620ac3be84d30786013c420883b03b224ac7af892c9077120c43b8855156a20ea420c77d1186013c25386190aba186c41584d303ba075c43b88411ebf0b447af4f7b83ba077c36083250f093dd642981e10f813da67b487bf03c221427b4c1dd03be1e0242fcf6910be07843e64f6983ba077c3c748c3891e124488e81d7118524de7b4893703b61f327b9c95303ae26627b4c1df03ae1ee27b3ca1501fe28827b0c2491bd93d76028803f222d3d6606290749e8b08d423884109e2f1ccc1b686d69cd30a346084e318bda3bc2711d0f306d223ac4ef805b0e61312e1b3836106da312a177c48307863c4c17785769ae735cc47e4e1183d617ca702c8e10e06233c0f485f29bbf229c54789191bb625c26cfc91906c623f26bec7251332470c3e74d43937e28cc5e8881a9a730d843734d0786c2398a676c35b06ce200a489c8f706c6244a4a5c319077a2fd243bc853107e21dc92d86e2929325241ad894a989b45145134c1583da492257cca1500b61d0a4f6c9ed100e0d7c3ee49ed86c20db44f646fba1e2398c247849122360cb437d40b9809208dc12a80b91afa434c2488f13139b43d46cf836d13ed17b61258bf28a17012480740b9890616bc73185ed08be123c24883df120502760d6927303ce413c04e878524921b0202ecda90ac9012605c8ddf00920174224841701f60fdc11b8259189a35d4734849106563d0202ecddf1a0e01260248ddf0172134420b805d1a8607840ec8e23189a305473484911c0a05a406184f306fa013c2858f931aea27341958e310c3618642e385ff1b7e3bfc79a807b0112450453e405d84be377c88180490172105c676805d09e6013c245898f23b638c48a38d0d0c3608dc12684710ad20a347a088fd0e8a28f44eb8a171ae63d147888a2280bb33b412f8ddf1cd6012405c841701862be46da8d830922017407c9147046e3d0444181d912a501766da825f0172030c6c184911c62186c2b48ddf079634e40df805d1ae634ec0ec86f12166224269dd25312b934e612f8db50172030c6c184911c6218642de861b0b66134c69d8f59144533b612f8ddf1cd602e46c08e9319da38448408f171a7243846d9861b0b663d74045805099db02e46ef8e9304be36047358049082e129457c8db521023c5c6d990e10c360cdc2d98ced1ebb134c69dca9905e933b60458f87002a09a413f4af984b2463469d84dd23b501266ef825f082e12940db8af90172182412f84a51bbe105c49c816920863834852804b011236b40248ced03ba350a024cd79049a0124134828f04693d663a28a2d229a285a7a1c37d007e02ba7a0c4d3204939fe3f781df133138562528f970e4f07743934ddf9cfe377c6de86230a5639fc70a805b064a01da785c32f00d23c2a796c82303c222da78ec7df03c221ca78bc7ef03c2220a784c80d03c222823dacf090f6a07844234f0983b2076c3c54ef990fa07843f445c18b821ed40ef89329dbb41fc2404edb818624e2751c9a11c4a265274fcf3f1489313e0618c4e9d273a4c3dd81d90f213a4e0ed81e110993a3e36981e10dd53a1640681df136517060eb81db0f9104ae09585c09ce71fdc1b689de9cdb1cfc1b586d29c2309647788d3b1b7301346c6c2e31bc135961ae8d649ae728f44418ddb12a5087e529836513c502e605c804f043d342e3928f0b13492bd635e8add0d71298653082fa843f087c7398ddf1cfe0cac70a8db30c4614ac116c05b00ed087e116910315ea36d44bd821f2256097c6284af584be122c1169103082e087c8f58af5131e38c489586250b12342c1b488fd133248ac4414d0b91de21cc915898a95eb263c05c84f3082e097c116821f0916440c8ed91471a1a08dc1268471051a38c4895861b15ea16cc53089d7142e0d7c5118f1111fa42cc4a94a6185ee0da416889e2845b35d46268e6909220cac05c8417043e44ac1b489cd04ae481c53083cd214901260248de1045a36e24e6c41d140d02e605c89cd04b234ec07c8da91de2342c12f84171ae6314418c821f2255342e93b84471a1535ce70883cd17e5305620e8a9c939b02e410f848b139a1b643f78e230656440c595912a939b122c05c821f139a30548e18d74982b02e410f9103131e2cac86c49cd8172087c3a2836b1eb21d4a10fc417043e30546b980fb14c1087e88191eb21ed02e673f89cd0172087c73f8e6d082e120c6ef8dbd0c3648146c6841f1401377e20f8a58843f385410f832d1bbe188c20f85e317da394273ac7bb21661ff2714ced71db23044125828c97b30b641c78f7a87b3292c76c89e2817302e473a8e731cfe0cac70a8491083e0f646d984f30c36087c2d98ab914b10f666d984ab0c3616cc17d912b08723fe41ec8bd88173122c25280b9139a39cc714832b1cff107c3b64e2986d644ac718926b0c4603147144e75939a0dac739c41f146539be3d288230f221f3c7e787ba9cd7105c7354e6d883e2a5a735d20b04d241c26c6c32f04aa3b6413f8e07244527a66c6836d13d139a620e87709a6f389452c498f931e))) (q (q (ReplayFast.packedGroup 6 0x49b4027891f095a186c2ff85eb07861a0c7c680ed046e3ac447790a711f9003625281b7013a18ac00687250092124425386250b121b6437889d302be3aa478680a1169520ae06388588c5702740248491094e18942c4861b0ad200343158853108e012473780c5148e20aa429c8530c56003425281b7065e33c4785871e90a718ac04e804908a612940db885290573aa442646c58d662b64332462b813a0034304804909221f3c7f99009137235f425281b7065e01a4685400d813a003425281b7035b06b407d862a88a703147e241ad81f63b4c6c7817e813b027400680490922129c3128589094a06dc39281ad24561bc20d6c7250922129c30d8569089203ec70091f90e250276024809d035a003425281b70d8a108c229471f82be2242362c06919e62efc0af805b1121114e04e81ad00921244253861b0ad2003430c8dbf0bfe12940db86c5087e057c786845318d51b1644888b51f46016c0818013002204340368b9888a7016c0348ba4835b0274027800d00921244253861b0b6615a425281b7089203ec7698fa31c0247e411b825114c2254a04ec00d094a06dc0248fa3002212940db89a500da016c685827d177d00360248491094e18742418453001a06b404e926b0da61c7c736923c813b02740248491094e186c2d987c9132a0dac75141ad801a114c0d6876d120a02767ee881a801b114c0248491094e186c21d809d001a1c9405dc74517a21b62006c09d0092114c25281b701761244253861b0bd63f1c0768e01087636c45918b2d001902ee04e80490922129c30d85eb1f8e03b421d8453094a06dc4cc87cf1c020dac6d8900e813b012424884a70c3617ac7e380ed0876114c0d683a1094a06dc176809d0d8a124425386250b12186c2b484830db238040ef8f630e262c8c20380ba8d8b1244253861b0786187425281b709061b1204ec1ad00921244253861b0bd63e347e380ed0876114c30c855d0ad212940db882b1c0236c45918af101e2027422591f91c221eea04ec09d10992bc611b90011b2d20ae25281b71e162692229caf10eda013c578882b035a0e840248491094e186c2ff85b3094a2bd451986b71896314c229897498a7410c0b4804b1e7e29dc0448e0d01ba21da625ca0106d234da578c0490922129c30d85ff0bd63f1c7c6804f15e23fd40788ec10de12bc6024882b0922129c30d85eb1f8e03b425281b7009e410c0bf816108761244253861b0bfe003489589391d823e0a006c491094e186c2f58f8d09060f0c308821d1f8e006c2ff8add0c321574177895324b60032415c82b137d241638f84a5036e3c2c4d0482b80921244253861b0bd63f1c02780f1094e186c2f58f8d046e3f1c07683c3087617fc6d98eb110c115e61678ef0835b129402481b7035a15e4415892b10a7315c13e8c52905712940db8491094e186c2f5843b1f8e03b4700882b1b6235ec591482b894a06dc24884a70c3617ac7e380ed1c0210ec1768491094e18942c4861b0ad236c4591882b18961eea2bcc9bf094a01240db81ad0922129c30d85eb08763f1c0768e01137236c480487ce835b012448281ad24d6013c3b684a50922129c30d85ff0bd618647e3873901da3d3482181610af23b04371885305de2c8a2bcc4911f9d06b62528049009e241424884a70c3617ac57880c3035a3f1c0768f4d02c215e2578c049009e241424884a7204a188c2f18a33150a2bc40658f7105a6404c1c28a77162625d2812c4a500921244253861b0bfe17ac21d8fc71d8203b48218fcf92f643c47c1c1d71ee62dac4a14905809212440278f83211640944828fcea04b124439c88609f0726fc0278491094e186c2ff8ec11b6726645b5898a989f040c7c14847a10205a4387cbcf21c1062e0b1818a8be7077c2f941ad8092124425386250b12186c2b480c3189e1c3c0d68847213225b243bcdeb225e3af2415cdb30c4a162430c855d0922079c8cb8111040915e66d986190aba12442bc843b10562c8c17780f110ed40261b390f0a00f07a4832500580921dd47088822a00727541b28a2a9fe710fc4304fcf8092313c7314f9583ae077441e411f90a20764494400d9b6618642ae861b0ad21244241816321d6369c08f91b9238a00ec00641ad835a079c7ca88a08e1f1bac7e7870e9d8310ec7f94c6b899e297c6358ec09fef11248484f419da608dc7a0499d83ca26727f9c579078643747f8c0ed046e3ac24cec9530982288a3cac1df03ba1e0a383c1df03ae1e52362c04f0d8e17ac7e3843b1f1a03b411b8e010d8a1c1c2d791b906ce0b3c778871c90ab10fc90047c3a13a21543e189a1156a48045dc9205133e0d844c1832f1db226727f0cda9024a3eba760c8911f9e25726bfd0f7191b323476047d79afe1f5a7eec1df20a13f163e780cb10253c060268f00925724ac82e900513652dee0eb8b7a882b0c9c20a442f870610ba5bcc32116f13ece2798f14961f0f4c587419b884e066a799c011218535e626d9136879b0f346bc4053804a014a568c48315a1054e1ad815295e30d8c5784d6b88823cca523c1d7148d17761ad85dc8bab0d8c6b540bd817a17520e9c43d03a518b605b862c94270d7c84d477394261dca314c2b50c513ec605b91e49f4742946e14eb182963ac4814492b8f921b4c065880c91030784440484b909607840ec87b89187) (ReplayFast.packedGroup 6 0x22144ec8a25130a00ac03e8b0094cb2a441c58a649b8322ec0f088269b733ef400a4db3a466356a6d3c39d06a1368613480070821363e5198f3f14ed35f63f581e110fd350611e8a409a73137c26e8279056133c667886f09a17110c54d4d07a46629c46d04cf188861db2641cd1319a2044464f4b239b8603d4846403589b6132426c80351d6a2c8a165c2cb213e1ef2635c81d14f225dc70c892098a749dc7498ae2989b05e46d6848098973a047064a61835e035c5304c0b83c2403a5d2c9750eda247c8598a5896af0db45dc43fb87f60ff41ff8d4087f732c41fd8cbc9697353c69a82a316bd064e0c98c0a968f06d49048f7e965b13cc85c4b2385620a3a578c01100a12b9626782fb227929ae0bc8edc8dbb2d1c0f086dc837f05a40df4a6182ce291e25081a89487296c1c78a789417299c1c78a8293eb0c446a045219c3a14824cfc3d107a62fca4c2ca1900b623fa3aac75514aa031c3ff45218a42294a4c0c259084605f48a3493da27e01e2483ca2306c21fba434cd651c35214e53589eb06b627d2423c36506be0db4400480d901a0db41af8786901b1e041b088688fe71fcc1b6835f0f611fce49e83610f5515e62bc898506c21efa189c313143a0d843f447e7903601f453b47c385c2027411283548f670d841af87d88f5f2b4c8b3821b057e3e9a3d6c4cf210642a414090268e33123c1908ae28e2f400c1b4836313ed1c062f585b307be119417c442b9b8a10ac80846d387863c4c7f88fc68af30db41af87c4833f133c0cf4159989a45141ae8a6881a72b742ed8ad302b2034a2aaca6906c220320bad1831d7e3f92091c0fb1da605fc1269070820305d409280bb9d02075205ccf870245027617090b0801b003404e80b90e020c9448340b9813a1dd4006832b064a027424880491346285425486250b12013c7ac87fa813b00346ff8847013a003405c80bb009e04042aa45659c6e36e412d410189220124254861b0c3a0f6418c848304b23b5c2b2843f16460d64183804305c604046f08e368acb0c6476b804907b21b04373836113a62c8a2aac04f017602e404e8491001a012436f86c71ebe10fc18c82591dae341c38d43d983be077436040bb801a027405c804f1ef6012424884a90c3617ac18c80bb087e2c8c1ec855501da3f1c3b64555801a0c642b2847f094a3d321ecc4a90c3a186c2418b831e2608dc76b8101820248141b0872c82031b3c8c486c881771244254861b09061b04375920508761b845918ed91a7102e6006809d064a0cb405c80bb009204042aa84910952186c30e8319090609647718ed700860b8c0278f7b112210fc7318579240a0d841ec45798fe637848c48c8d0fa915562488319009222244ac81dd087e09640618e631dae1fd41b08a428177003419289a4817300341928a59094a02e424880490fcd02e6006804f0922012405d84a90c360cb4192809d001a0c64444812b0fea3dec21f913906c202e476b8a4281770034192809d0922012424184a90c36013c3e1409d892201242528555013a112407d87170952186c2b491f90af21c4a04ec09d0aaa214c0248717017649ac24880490952186c5e8874481771244254861b0da610ec05d47178aaa1c9204ec4a50f6615543b683c308761c5c2488049094a027238bc4a50f6615544298491001a012438b8319025610ec78982371dae1b340ef8e6306ce0d843ab46cd8da20c8436647178e3a0c8438c45558aaa03ec3d7800d0656214c2488049094a12a430d87170202410c24884a90c4a16247ac87ac8e2f129424187c10e2e48144c08257036e3b4a38bc0fb133d1556024800d0e2e040424884a90c4a16243d7832b10a63d6402484a50fd215543d647178f5e1c5c006499fa0863bd23d7c4a50f5e1ece07d8f011b1e3d323d7c49100921ecc25486250b123d643d747e788760f0c04ec09d1baa058450547af892201243d9800d02020c944298049094a1fdc3d78555887615523d9c9050f66003419284910092268421d809d02c60124252892d0aaa26823d9c00d065a0cac42987b313260cac19687e703be031402481eb15c91ece006832d064a214c18c8049133e040448284910f6612a430d848312b21fd4527920508760f0c6ea89dd01da112c86b805c8f67129426881df1d0a15543d9499f801a0cb4192899e920b09647804853809e211e4c7800c8e0f1294821457981f6410a2aac3c322f63752080c491095218642ae81d702c6079c0c4807315c90276254861b09060f0c7898611046e15e2006c00d124a00343ba800d0202155442f900501391556080800d013a1554024897d148e208a2aac10102d23d7425281b7001a040470080f51b5238c40248491094e188c295905500f104060248491094e18942c4800d013a04040f5910b116d0406006809d009e28f409784910202456c2558a7e8203012424884a70c3215746df897d232e369c80f8abb1b8204042aa42519ec2423204ec9c5001b027400684a5036e0124128883702be33cc13e8cf08c5738040d6cadf01da45c204ec4a5036e02740d6804904a2027400684a5036e49b431587a5123e0f0c34191ef1c0918ae26881df0e0e2d5c3d04251801a238204ec00d094a06dc02484ad0c3616cc04e804f1da63e8c11b82510c56133c17d927c8c57122c47e88ef1e82320a04ec049001a)) (q (ReplayFast.packedGroup 6 0x1c5223ec37106a1094e06c816d007a05ac23f8e3110ea0b2c12984850ede248452d8977176e328a129d0d50ba618542f1825308ba2ecc36d890b0e0a062c48d42538f7a1c544af897303170c8c87c40d982da00f406c88e282db05b40c58252833f3cac416418b831600f40b6847f02d638c42458e6b09521c2430c8dbf033e0b040ed81d90f1249943c2419f915a122c27f418b807a05b40b5810d02f210a4643416d807a003406cc47d02da05ac7c383f509ba010e0bc8214807b067c37d875f007a062c01e9111008600fc83c82cb00220364940842309c2451c8e3823705221d1c4c28d408e8f1fc43a340d9a0f20b2c00880d912522fd4676475f9f5e1bee026819e83171d7c43a8ad120f20b2c26a85070dba269c57d8ed50316296a36ec7471432305447f419f833e0142129cb2b115a3a4c4c790d8833f01b437d881d04a61b743af88750596238c0cf90d512211b6e36d88c70f4d24464938bb30ba6121454d48e383ee06dc47146dd8df6207451f8253091222b47a6819f0e1213fc26982c103b607640b181ed0f0a1e2436684fd0db913fe93b84fe8e1322b43848975083e314a0cfc4f3033d094e211825291c740944718cea84a7451c1298e68903b01b4822904b059621d422e875f91a21ef438a897712be213c4a2805b01e200ac582445d93e2117440e880b0f4e1ffc3f0848503da405222ecf4908ba12142e9855d0ebe242c5ec89108ebf058c0f68b8d0ebe062222ecc6b124229e4521845d03da01f42b7504ba08a3a4c4568d970916398c20f8ba4a08b1bec4c0817e8df7128c37d8a3f00a13ebe87b848b00922cac5bece931cc528fe2648a3e83871ffc4af81c312151bee7d79045115a214c8ee8e930df62df27d7c4a301b236b412c83f509b212040878da902523eba822c0511e9a410e279903f86f240ee19783bca02f113456740d981b22df271bc48b1b2e398a6c6c8a706c6220a1c8c48f0721214e869885301e2203212dc25b1b1a38da59ac447202d1b963729124852f0a8c14b8b34a05f449c1248fd6a04f077c83b502595e627222e4c1dd0b91407e0b48f409b7736ec8704dfd82d202ea31acdfd0c69404e50b805b11f9401e7ff8156891b43c42468e629ba748541968dd2a00b25c43dd90210e253cbe24881631e5d400e50384411529230e4b8894312ea10544a942c1858207644614965820625920c5c18b143127c64f8880b06be1f824f8c36d06c227c27f8c42323d51c362f68ed68e131c243864fdd92e2076c4094c5198a21cd43a28b6b0ed9247648587a71eee1c1248bc049123a23ec48b841511d93b760868ffd23d91b36366832d1db93eee22089d68a2f08f428b4fa7888223ba7c1c10323291c2619683210e113b7619287f49cfb472c13f4d17912600ac4f24ceda2223b725bec2cb16f93356804912b06ca1e02651ce7d14f225dc03e881c8dcb328c19683210dc9328e374832511111b7636e86c08e53335465181111a2d067e2268fba831708f44f240d9833e269c0248729094e186c30c85b30b8e15740c580d91e7e28f41a2c28313ad062e0c587450eba1c4c81f86d883171ca406c818b1e7e285a0c5c2d91f060d1403e87a50316208206cca4b14460364404493b94a20c943b2455599da1552429d0d510a6434a3e8cfa70fa2076c49d4fd78896433c8934fcf954210ec54d4a4d8f260d9c454475f949a016c3af4f6585123d92157cfa1055d265624389949da325c44dc91731231182e242860a9a8342dc7684aad9a82283251fce691f423042512cff7018526162438747090e289451f898513b20a0c5564b7d954228344938a671176209c6cb8a8316fa25fa7d3c1df03ae1ef273eca871cfa29e2494c04306e224a27bac1e90af13d6622187809d3f389474f4df784f60c1a4f5c0cb1eb12216864835d06d227aa22fc45f11092f5e30c8dbf12b20dac41187bb200e20824accec117ae254a483c90706d60d7440448799eea0dac1b08878928f251c18e832712b1123624684911bed3e566d484809f070bd44a94f7f92860da44a94f758f060d743c3496d86c625b27afc97106c6254a7aed15322d9029606280a49eb303143c444ff89fe44aa7a2c861088626fa463cbb70ffd0e361d6838d1fad21ee463887a9cdf1104221886a9c0b1104221885090c7381473788629e833a048704e6f9c0a39ba78fc255236d22fe1b488be9e1b07a40f588ce9e170da45004f01847a411450d48539d1a214a77ac071222d0d261a491169a1725dc3b789212492296a672ce0b23fd269e4c789a6981f342c45d4929851a303a45fc8bf03da07ac49448bf917e07a44694b6388861e420d0c1a106a104d66728c93026a2d8a76eca4115f6299a769cec106c640c2760d02f14793afe238846f04693ad64e481d712fd39b67368a9a9d632da46b682a31ac139761e88f44823f3e5408f492d892e13a492c863e91af235c0f68e5d12593a161e083e29cdf077c3c949d193a2110422188649cdb110450649d190fa11144e848d591aa07a40f588c09c3b257c78f88929c37137c26147958f2a3dd2662cd7119fe04546624e11888645ba702c1e103ba1f426ffcda91c61370e0398bb493070f6c03348e791ce07ac4c14b0189de130a548c73508821db24f3c36713cd2216242906087b30f647af472199b21c823f8c7f112aa) (ReplayFast.packedGroup 6 0x22bc0f0881a821b01541bc80d9094a03ce027803d089a3e7202ac0d9094a477474c861b0bd61a7406c84a500aa2374803873a80ab122c34e8e990c3617ac079805514723ffc441405580aa025c74c861b03fe03644568413048208ec4bd8e990c36429c08681b90b660bd4246846505ae375407880ef0cd619a427b81e2821b17ac08689c710de146c49f410d9ffe067c41e40f381b228cc06c869d17b6122c02a8e990c3616cc17a84690e5603640b48a951d3218642ae861b0b66247c081818703ca2b846c740559d32186c06c84a520f64204086806f00aa374c46e8bb902ad015683d8e990c46178c31085fb0c3617ac06c821d04a6274424684131afa0f048638fff1d1a0e347f786e3105e219433680f301de031c20182390a9a115c02a4253a0f63a6431185e30c32157431085fb0c3616cc06c82f5214e0bec232846904a63754078886b1fde1b84416859910dd094e83d80d90e1e39bc221825307ba3fbc437840302062cbc5c780c708ae106402c83b0843b087451389d10fd23be4804421da0f63a6430d85b305ea46fc17d846508d20874150848d1e123a3c6318e990c46178c1c686190aba18842fd861b09061f3c90086610cbe1e84201810308ae10140c3826109ca167464885e08f9f3a6430c855d0c4217ec3c5859910690a8674c86230bc618642ae86210bf61c3c15087db13fa23ac4f985998206100c2cc902085431114150878b1b0e228234ec69d06323ecc18c84a5007a09de0b48bcf04ed1a763e7837d09e62e1492281e50d3a3d0c05783851e9605e40e68b2c8f9f0364252803d2102132c3dbcaf109460f561ea91f085930554164476f81b222b2209c4131eb6271a395c4a523ba22b45ed90d91186076445744138bd63b2c20983e701e221fa387d1bb1c2231fa384c4c905c240da383cdad18191c161b9869381161f0a2d2c445201d011677d89ff1e4601120d1cc111dae08947344045808a068a0b8c171249504b60fa812c89c323f45bf88ee88fb096438443f383da460217bcf23028d09de0e881e50d263f22075c449029903666a4804381b2423c07583f30846012406c804f0086423c07583f508721374270844705ee05a474c861b0c3217fc6df827706561dc477f877485ef030c17b90c1070a39340f28b8485ef38040b484a51e9a12b430d86190b6617fc6df827705ee0da41f8ca091dfe281a17bcf3f099643c45358e25032a3eb48a8427781863b047e18385077103ae02180d901d6030c025842322063e1c58787072182343488c84711e220e7a075c0d90086423c027804901d62cd418c8277235a030c87b82f706560c7474c861b0e0a120c70a85e485ef0c6476086931f8509de06c87071f66030a075c23701b2010c700908f0996012459a80eb095a186c2d9824d04ee0bec79f82f706d20b3c168917f1f5a276a13bc0d901860df402484ad0c3236fc847804f1d82122c273838507720ed426e827707e103ae06c8043211e2cd411b804f0092122c38384a70c3616cc06190c1070a446407582fb05ee0b3c788886881d73b047e1404380861c2412b847d0b4a0c74195823701d6059c02180492502136478282cf1d32186c2d982f90e0b0da439545a584ae03640758049009e11f474c86250b121c3c8d6883f201e3e5c4cc8bf11efd11f612b847c89ff220c5f8895288fb08dc06c80eb02ce013c0218049235a12b430d85b315ca11f47e682cf1e0a1364940447d895a18942c4883f21e226647bf8bf1110503ae021847d0e11010e06c804f0092010c8d68475131e03aa23ad08f166903ae25686250b1213fc075836913163dfc0cccbf110e503ae87b893921e1010e06c804f211e263c07583f509ba0664021800c8333129425180d901d6003402783f502fe122c02484a70c3616cc2b48d7309b229ac1b1847481d70364027898f01b2012c6d680eb09b209ec1f840eb846e036423e8167009246b431784ad0c3616cc02784ff05ee0b3c0258dad0902066407544ff92b22662075cf87025203aa23ec0d9009e263c06c800d091608dc0278049094e186c2b485b31ae6408c23ac4ff09e63d2a06cc475079611f4250870501b24a0223ac70508fa059c36e847483233c8c0c844758e0a263c382847d235a012423a84ad0efa403c5eb899906d61f3a23ac04908fa46b438287b70ede12b430d85b3094a2cd423a913d1e7e169488a47b78e0a263c23e91ad0e0a095c3b7c77d16561d7e87b90d88e8f2cac87b900e8b4b10e487b83751bda1692387c9d3065644f2384c423228d1c1623e91ad0c12012464682591afe403c71b82e11de249da37dceff10bd1b6e7ba87f288fb11f40b486db0dbb420438746db88fa38040b484cb094a01240268dad04b226041fa84dd09c2128c8c98c0d0db607941de85211f911b6e7408ffa88fb1294024803d191a00348818b3508ea2b0c23e82c11c5e23d486c910f124911f624584a90c4217ec23e84ff0dba3cac36d46dd8f6e34c46e546db989e25f227fc48b0952186c2b48dde88fb3b046e2895288bb0cac5b542538882110c416416d8712408206cc4d91aed00f60b680d904a600f41658ad110ea41e430a85b909fe058423f82cb15a221d483c86150b7213542b885071e92117436e891d03da3a2c6eb81891a1601ec1c291d108fa2fd49138e1c89ff1ef44aa895f1eee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126e21680cf04be2cac807445d8a3610b40b3844104be11742a2884709163a6426482e10c3617fc4e68f13009a0a7456b90831b311176216851b02ce13dc1af836d04be153424d823708b915361b6844105c2117c11b8ef083470cbc0d1451b8a3610b22a2c4f70859146e59584f78882138612f900e89373f9c4f6445f9eb6097c7f3825f103e3a64250861b248e303222ec32f1dae202222bc36d014110b601e800c8833106c91f41a186ee0682209c8470fad0e8e1b987c2813b0dcc04e417187a605c2196c35b0f65099607d8ff68337066c132431d83be3a2218bc31f0e790c561b58bca84ef075c1d1425384f6337a0f1c1ff19b106ee1c2928881e70da46b5406389060c74031403d81e6107c079803d0375067e4fb925313c100f601e804f01b23a6430d85eb235a067c7c68ff503c6164c47789432166278a0f1c95311fa404c0f68f2e833f013c129403d809e03648d6803d03c63a6430c85bd0c3616cc2f584a504a621a44d383150b26067a129c48b147a282422e8774837703640798ff9235a094c18b8277009a06ea16dc93b06420cb43a841bb9d32186c2ff848324ee0b6c80782e106e63f749338281078e2b4c0dd838b0ffa46c44ae41bb9f9206ec802440381fe294218bc03d02d203cc18b804d0996094c06c8ff91d32188c2f186191b7e186c2ff85eb235a0e4c7c68eff046e0f747338403017604041f98f94880700f40b480f3062e01348d682531d32186c2f580d91ff217fc30c8dbf0c46178c1c98eff07ba399c7c68237181a05141f9c11b024a2b4c5f9828104d23afa1eeca5f12462a2c3b8884110410e4e54788230eea062c531425389e6094c81f8392878f24943ba897d2166298a1c9c0d904ef3fe474c861b0bd6120c5958277072646bc4be859312a50e4e41185930fdd094e01e8253062f3a64311852b0c3646b424580d9165616cc25289a718a20c545b5901300ed0c564eb8e2513c50b6e74c86191b7e186c2419277201e3f7415091b10f4a0fcc40442a192d20e248024297891625a44a984ab0e2509de3ef91b11285067e62888fd144622e450b40f3809246b40cf80f3009e036440d8a850eda2fb481040f3833e03645ed8e990c3616cc079419f81b2280401e80d9019e067c0278253103646bc4ba42539bfe08b60928144833f00f406c819f174a3a6430d85b301b23ecc18c8d8f03c705a45898abf15c1067e06c8e990c3616cc42e80f39a6e28ca067c0d91ff1028622f8e6280ab0da411e905316d500f68d6804900aa033c0cf804f009a01b4252803d01e6122c2418e990c36078c22180a124021b3411686c90faa1e64078838b00b637542328390845b0d9474c861b0906110c90085eb01e2015c3fe838b0ce2384c0f282a3052e3fec7e98b38814308b439788e913ba1f64078805b16162ee40508b04845b17ac5ab86d10fea1e7c02d80f100ae2c141518b9283c73a6431185e3094a013c01e822d03c612943728e990c46178c30c85bd03720fe40ff844106ca33541c682530d821dec3c2857500b60e2c2cd8315062e0b6c13142539d32188c2f182399122062c378422d894a1b9474c86230a5620cc374822d111103ce24580d90952186c31185e301e608e412987310fb6062c4ef4253890648b440d4239a1a627cc78485a481e703cc450419f819e067c11c825312f63a6430d823909160a8422180f11baa119c2f580570a363a6430c85bd0aba36d406c82771fe90a8683d8bb90fdd094e24580f11d32186c2f580570e7208f438b82530916110c6ea846522bd094e252832b078d08e644184a502ae122c5b5886b105a0d8c11c41e38dc21e040c58866833f036451980cf01b22f6c74c861b0b66036469b40f38dd61e2c0c5888a819f036425280cf06f203ca067c48b0ede067c0f180f11baa119c12980cf07260a843a288fd1efe42cc50b42a183720a821c9c19f1d32186c067848b0ede03c46ea84670a360a864c787451d3218642de855d04ef23f450b88b9133a38b2067c48b1d32186c3b7819f01e237542338465094a00f40678bb906da275a067ce990c3215741d081ff0d9619643cd865b04ee0c643f1805b1c5a2c2c1c881ef03e2033c1c9854484a7067c0f1848b1d32186c3b780f11baa119c2f5805709e608f412982a11e960bc42698e990c32157406c8c5109c235944f1925509810a8674c861b091603c46ea84650b663ecc18c82f484a73a6430d85eb00ae08f4245876f01e237542328b2b0b662ee483582f483c73a643b786190b7a03640f188f70e7e094c7d98319142222e48598a1d129a13040f28c1284a73be442e900e83c71dbc06c81e304a60da4398832b13be388c1688b190721094e74c861b0b661dbc0f180d9201e07647d9831904a646fc4ad425386fa3a7c10ec089015d078e74c861b0b66036442e900f03c237a20cfce990c3616cc0cf888303c620b4370832b043a219c85980e9107908e624d8866843b1b843c08f7710cd078e2458f9716d5067e06c887d10da0da48df888a821b08f41f3405581b212948ee810d00aa122c06c84a51d32186c2f5804f007a05a4456819f03c61ce47ff80f11baa0efc23284a3181a214c2168bb91362201a0f1c04f1d32188c2f186191b7e186c2ff81e311461e34376818b1119078e0b48eff114a1bbc3c7818b111d067e45690d3201e) (ReplayFast.packedGroup 6 0xf5c7fc89170d06119402a8af9142a28ac1c5839080ab01540cf418d89e6476a0b6c4a500c605b410d804f17ea086c027818c843713cc6bc8dcc831b0cdc92e80ef1aa905b60318383094a05b4279804f085e252c24584a70c3617ac0c691f3078d06360b6806321820e14279842f1f92062641b81ed109905b6031804f00c6030c1eb908b1d32186c2b4848b1ae6377c2ea8d8324a6298c4488f6b12b903be0be852281a713741094063801a107c03140bb86f640ea031c18909163a6430d86190bfe36fc11c839308763c4c11b8063009a034c07784cb02d2396477f80bb02020f745f98da907e6399c1178fa1046903be0c4823909160e4c789823700c6034c74c861b0bd63f1c00d80ed087617fc24280ef02da0b0429091b1200905b622582ed052a0ce48fb87ae81df1e9473a86d881a713cc6e78ef080c7062411c83931d32186c2f58fc709163c4c00d82370bfe2b7422583c3087604bc2d9829500c6034c26581691cb215ec05d90af1b6a046c2198ad308a2086c0778a230e8a05b451640ef85ea3cfc16b86af050a03bc0c640d39d32186c2f58fc709163c4c00d85ff15ba10ec31185e3052a121414b8d7b0bca46c47ee867f12a60a8419380ef04760ce41c680d31e4d0a5e5de890723620a5a031c18904720e4c2458f13046e3a6430d844b078616cc3d287ef00c61eec2658e590af62024941881280c71fbc245816300c61ff2069c2d709f6168c069439384723a6431185e303120e4c1f883c702d2117c12a8e5921da100c248838901fe40843a8445f88be1182201c40314d911862458461093628840b6874289373a6431185e315aa12463ad818b149111865368a2b09561d9222fc375205e07947e48385147601421f8c44b09160dec2798dcd1b9e2ef47ce88cd1d7629fc03e8711095625421c9c2391d3218642de8dbf03121e8c1c9881107e2095436b87fb24ca19c48a687b903ca3f5c40343f1872620443f692530ff50e4e225837b1f3a1ee436b90b30ff508e61c983f108be3a6431185e30472229a22fce990c360fc41c983d72116121422f840706c23a64426816901fe224222fc1891d32186c44e8d9b0de216cc441845d9eee2242216c58b0c190fc624587391d32186c1eb908b072612149008a8f07263a6430d8bb906c20f5c84581e123c2062451e8d9b14fd0e4e3c88fe310450b1e4ab818b0e150b06160835b06c2204a160ca6f06ce20220f7c1ef06b60d843c441ef912a0d9c3c34189883e030407682c709a23a341eb82c10312122c74c8dd50c3611941e185eb0d2e27dc47683e713c219c45ea838b064207bc0f887d30b850b1e1eb80c101da062416383d70582062474c86230bc61f7c4fc8a910316278a18ac2371d090b1e93b80a08583107c060818901da122c74c8fdb0c460f0c2f183928313107c00680c1058203d46ff8189018203b47fc848b1baa11941e189d50fba0c5439942c181820b041bc80ed115a3a6430d85eb07ce08dc7788477202d0b060c48f1d018203b44568b2b01410626006841f0582124422080c101da3f6c25484670786186c2f583e7046e08f416380a107e203d46ff86190aba12443f681db12a205a47b38bbd0286073c0f28af903110fc642581691c1a3a0480082f991021fb2163c7e5200227b2160c441018203b46c880a1058203d4220848b1d323f6c30d83c30bd60f9c6ff823d11f50b0622682c1177a05a4625423f82d23832060c0d901822804067c23f007a036406080cf09a6170426581690916003402484a90c3618642d985ff1b7e0be40ef87f7103237a407f8eff009a200c163881685f3012424584a90c3236fc30d85ff0b6600340b484cb134226f475180ff1dfe01344d589bb058f4a1c78d423f81b20304163803d047e0032163c36d103508fe12f80cf201d030611f80c1007a262c0ef87de847f00f421680c107e21184026816708ba126c26582ed03be134c268825f09163a6430d86190bfe36fc22f82c71e263bfc11f87fd01fe0be4400851b101d0b1e366848b0ff6204482a82c688bf059c1978dff0202149422f449b8996077c0ee816709a613441ec885f0f0a36f407f861b0c321e1c2ff8dbf05c23bfc78d87ca88c3030423083f1807a10b412f80c1093620ec0b383f105da1174265804d09a613442458e991e26186c30c823f0bfe36fc77f89a501fe0be44da89a90a370b8456b449b88ba0304216816707e2097c01e832f06f237fc24d81251a5e051a24dc4d307b2217c7bd8ab5230e0f0c07f90730a4a33ba22ec0c1007a36c21f8c0c1085a097c01e845d07e111860ef842d04be00f4230845d88ba39fa230c7ed16421b5a22ec23d01e6118478943f1932e2c8439142f98c3236fc30d85ff06420e2c07f8e91217e3d440f28efd15a5068e11e82f881830304067842d04be49dc80740c18936030402684cb019e10b40b3845d04be3a6480781a307e212847338f1b181a04046d443f18c3236fc30d85ff07e1068e12f8e990c3236fc30d85ff0bd6122c0d184a11cce30344f687391019068e0d188711dfe21ba0d1d1f31ffe2812060c0cf093610b422e825f007a403c06083610a36068c36d872d018a49e228dc1a30af1030674c86250b1218646df83a105da1efc32b87dd0caa1eac36481e924fe3a9475b80c102aa114475687d517de15ca27bc4830c1d)) (q (ReplayFast.packedGroup 6 0x19c032805916d235b4758813504c6326c1ed850104e6144c6b385ad22c501660338115022e0fdc0168065082205f45998c9307a631ec1518273032e325402c91631e4616ac1fc85188823325c0038cc287ef09e40338065026a0fdc08b811507a50fde13d827900ce019464d811107b5098e088826287b71b6c66443d38de631ea09ac17d00c9019e03386330821019e13c827d04e6019c0038cfd169a33dc6818cf919520ad41ff867f0c26031c89d859480cf322467e827304fa09e4032802d1a062d3467b8cf9002e0f6c151821900ce09141fc83ff0b2232a428781971e4604d431b41cb89ba283a0a8c197167d00b6032801f036e084c26e84df02fa01a40168c8919fa2d34208827904fa0ac41fb8cf71a0600f41ed82a3140500b6032801f02fa06dc1e9804f042613740a6806909be00b413c827d04e60ac401e88bb026a03840e5815102222cca0e5c1391936325c64a8c9318f60ffc5568066805b019400f817d036e0f4c0278213012e13740a6806909e607fc0e58b67005a04e428881570a9235a47d8839d1add0f4e032801f036e084c26e817d029a01a427983d303962d9c20881390806018c06c878b018e2282208ccff00e62e9a1e9c065003e06dc10984dd02fa053403484f304f209f41398d390182100c09a80e102a20f4c64481131a050f4e1e9811516d10f4e09c8263822a326a0a8cc7b167e04e465441359e9e3d5c02c4065826a348c5a982791a3a0a8c13e82731a52347c15a821922c616ac2cb859104c637e41fc89351cbe323a00fc065003e04d63198150803f0194691801f22aa2d4c64782791a3a18dc151850f0b2209f41398d291a3e08646fc401f80ca001c09a841715660e746918ceb16a632b46938023003d05466e18d24826b019409a815104ea09ec6928b531a4634742c78d1e82a3131424f86d6826b09f4694406582fa019200fc01f02a23792032c1b100c901de08b8cfc80cb1bb4034807700ca105c13c9147097612741fc8f0f04e6482c377841107a6399c01f921b028a016409a82130ca91bbe20b8f0f228e0fe4070814500b22a0409a86558caa0f6c08b8cf6826b3d3c09a8ce919ce260c5a046ed80ca1bb437786f39932072c039819717211bbe08b8cff00e62e9c0d8806e8ddb01940d886ed0395019603b842500ee0fe45b48c9b1a0604e40888cc90db601941398d668db735c436b8073032e2f32032cb6904f235b40328d6080ef01dc25e81b102fa1b6a376c113022e32a236dc10f029e1b6c64486e1822632a236dc115022e31ea0a7ccc9193604446814077836201da041cc97192a2ccc649858f193101de034810f00ee12d40a7407781061b6c027803500ee12fa36dc10f00d212e40a7c6d7198a01cc5cd8115174d020e0a78335029e13bc1de837101051b560d88076829f2a042294059992e320464a8b331722324c0a78f4f00b1072e0e58c9883c71b540f180c713691b5e6b8807300d22f32229cfc5018e114c4dc46d19872045461446cb884247a2357c8a10192216a34ec25f01410c86190905e8d2f0d8c901868391e618f2152c4872129050624284450bd6155c2f28057054a0502202c41b0782101233fc2a31bce184a0e5c07300d22e42023c1cb008d03ce0798d1487ab0f5433f86de81e71cdc5d88309175501de25e84b9084e10940da841702f205f407980768cff057c37846699106057c4cc452d8a5a2eac5d68b090b1e2ea2079c10f222e2f3c0448f15073242b407987490ea619a42dd466b8dfa07ac38e46698ece0c6c3a240f3873203cc2a385210b77328468a811119a5151e191831f145914b6039866a87ab057c392407787aa01a425e84b9084e10940da841703ee09d413d8f15073a01dc37a866880ef07dc2a388cb1192235c46a887b07820c6c55c906f0b6e16ec2f7852d1ffe01e403b89310196016c90688d28a8f31745298547178a2f245868bc70b1e2f0a293c8b10a4d03ce52c8a6313c6285c54c80f28cd731045948c3b0b1e30f21ead08115e212d4213842507a919a662e87668cbf1c7c4d245c982be17221a4c3490769196e07081448cb3127c580465590b63914450460d84fa37da2f0c39914e236ca2ebc25f1d6d06960038aed034917560af88ae88c3059c24f8433009a118431745c1824a05c22d2c3331c8d168e2138d8a825b04b410643cf88920f3c07b83f48b3b0e2471a8f3e8b331f9c4ba459389920dd45b64331893e0cc22c6c44704ae37b22c5c3c9142515d61e48f3082a708dc0a945739ca2209a2a6cff3138915168ee8429204a48cc68d453d890a3022292c1f5008b01142508bd28a372a4c1b18a408a2f37ac75e8237050240b2198c4ef066110ce0b38433085e03d431744fb957238cc0c5449b93720d8c4cc443382ce117c219449196a2118672f912288bf059c8824433a10210be08581a8834f18cc0d344139f420a42096c149029a036c096440391521bcc063879287e3092481443dd889e04821e3cac106590e4e2eb81a2872312141b48516865b0dcc196438d85b236ba150c84705410cb61708da685af05bc07f42a188260cb44f3416da26a05b214bc58d04850a16264853c84730494738421b9cfa153a0cfc05500190636027806282db26441ad899280ab107c0b6803d031a018c02784a517ea05b401e80ed095a186c2f58fc70b66) (ReplayFast.packedGroup 6 0x123c25386230bc6186c2e3813316f2369404d8735053240220f8c3190ea6123c14b82b70eda012425386230bc61874326864f0906013c06c80fb0db21bc41c58ef71c9a0d9c0f08243217e0eb40f8869e856f0c643a9848f052e0adc253861b0bfe171c2f582b305da063415d8efb13fe1dd408d807b1f1a3f1c755801b01da1d743d782df019f0a5406742bb86321d4c2478297056e129c31185e3065e013c36c851106ce407215bc25f03190ace0278713052e0c6436c81db05661db4031825f24d64022159c7130db2076c14b83670ea6123c18c804915c6036407d89d2852f0cbc3b3428b809e030213cc37b248109be2278c4f23664122136c82510160a0c3f04261823a10ca121c36d088a16ba112c00f1be906ee1fd91a8836703c449041ab86f20cbc72d8ace82b30af4145413980923c4a099c48f00920c841408e16825b040c0004105a4321004082859a82533b7400040bf884e2d1a058c1e90bad02660d9849f235a059c0f385a3092102060ee815f03d63eda03fd109151d01ae508874d0652293a01cc1bb00fe367201bcaa1141a162c541403194fe0e24547402f91aa0ca437a40098da23182002c62700320a8c14b400380b61e5a000c003196e000465a8b3d184e0eac0028caf0546002404b809917f605647408cb306720acc2168e8680132cf465a8005195e0a8c0018cb7184e0eac30f85130b5a0b32002c00504de32c2002cb3d184e000c65b8001196a00bc6578005052a0a6c65982251f4a0a2c19c8bfb013202c40048081006e00e40358b98801314dc2d691c0800b32d415a8c27000632dc00086290b5616a42cb85a10a1a00240028261061a04b2004cb3d0012309a017cc27167a32d415180190c5216ac2d485970b2214348d28243005e2e6417680971bdd000e000827319622cf413c8003195d002690f8008800732d41518c27196a0ad41ce839f07420ce416285a90a62168428680090576000c659834d02b218cc5fd8b770101002601782bb06c5000665a8cb900020ea46134001997200046588b3d197a329c0118021196a0adc0aa80090b4e167c0d580bf025100060008ca702aa32f2000cb3d196a32e415b802300022e6400e80bf0b3e147c2d385d9058a0a54151829b195e32cc7048339072a0c2c1368cb68003309c0118cb519720adc20e862d0002329c1da8cb3006204bc09c813318f2382c65243b5a39609cc13a83b500d232ec6f8825f0d69107665a85a7058a0a8c1378cae86c732cc0acc09701322fec01f8fd2825b18cc5cc412997f62b045cc40bda2b6010e7d68b1303ca0e1405e403b86c6056401d812d023a010c0af85668087367c7ae815906c604b401d815f1af625ec09780c30992010c08e812909ea3f4428d8fe30a9104a60d8812919b50d8e021849a838316245f8416d991205f4675404392f60704021816d094235ec01d812f035e117a0e0d103008505b60b680550086440c2a44043808600ec0b684cf0a9203c47468db513862a72021cd7b1eba3b4c223816d007604bc0e08a8b083a3f0c1c2808700863d946f041c19da605b41b18d7521fe285a0b6c51b12f60d647ae84c91dca111c0da841102b204b47c08edd06b23d742648ee5088e01a401d84cf09a604742a48d9f0786058c7698bc11f3e07020accd7b007604bc0618f5e825b28f41b18a8e807700ec6c6897b02b206bc225812c82b311e401d8d8d1a9205b4517805502b111e60b6803b08f2015428d44799af625ec6c68d4902da134c2b589130092122c46e84a70c3615a423c8a7512da253223cd01102363c0a0b6c16d1b19079e0da8f8082db25ec01d85931eb900ee4bd803b1b1a112c6bd81e70076363426684790b1e05b2266c44b1af6132c5c344798076363426684790b1f13242258b871af5133601d8d8d09a635ec26681c59d3207a430d85691c3e01ec0e28f028ad728d41b18a86899b35ec02491750896079e51784c9170d02f612f8fc8807736347ae8d490a9216546bd897b0b1e456c24d8f5f00760d8c5148b7b142d00ee2ca849b1af625ec2c7915b1ebe079c0b1804b0672025c26784cd09a628b424b8a8f078600ec2f4856b082e106c5458f03093a399c74d840c807736fc741857709d213ac768803b05a2114405e45959af625ec6cf858f8096132424f91fd02ce06c407a921716460a24814456b87c203b4291454994660d8c542447992c225220d2c47908da06c40d291fc8a4f378406c45199bc20a24912451188a649a20f1c1e30e41091670f803f048a3c0a280c1631bb607b42b585611c59131673291ac893307d40d7820c886707a42e4438d86460e32208c1b1093e3e042d2843287ef356c4fa8bc087b70fd426c84808777149c1dd43d386ba49447e5428b869a0a2a131cdad240d01160fa81af00890916092887684330b641c78602832f125c0c390351c7505461038fb51e3104d68d08e4a810703ec06c406783da1262032c16f03222f7202cc5d5137d00b60af889c803f03dc00a401780b20fdc032827d04ea005c0be8082802f019c088805904ea09f41fb8067005a019400f821902a204d40cb82a3002d065e6618d69032e01cc5e341359abe32fc03981971785005e00b85010a2604d42d686291abd05460a88b66843333046b1819700e62f1209ac50f0b22165c10c8613048a0fe48cd405987ee))) (q (q (ReplayFast.packedGroup 6 0x414166816702820d0440b8bf914e50d060828141059a035c0b38341087620841e2c1df0a160d8453e434194f62fe440f41418896129424c926109ea10a406f8a95153a0b3430d85eb01ae097c21d8fc701da208417b872917a20cbc51c4105952a059c24c825f01ae0b340a080ed0c3617ac06f81048283030402780bd110a03fc8df8a1e820b31cc7e383e7140a08f47b18a37009e207a06bc499138102860a0805504be060424580a1088604bc1eb8341235a06bc0b380ed01ae03f47468dd5148e000406886cd0ff2203c23283c517aa0e2c08285c282830504050812f07ae0d0403182cd0c3618942c480ab0d9a1054222913908ae270c87644579db2026c84c8812888b270c3e644158f7e1f6484c86c88683013c0a0c341014204bc0a081dd03b2111420a8971117a20fa222c7c71bba1f0220ac12f018505060a0819e8683015409783d7235a06bc07680d71fda3bec0b3825f0076110c24582cd201e3754746861b03b211942d9894705ea291c4a7414184be00ec221900e814303c404b806304be0784221812f07ae02841a0836702ce05040d780d72016018c74683c3148e2a221a0c06304be078422180a106ce46b474c861b0c4a17ac2c48fc7019e26da0a0c1e10886018c12f80a11d1a319474c83670076110c30d86250bd616241f083bf019e437c38489b4819f13f475440ab819e03b405580630882097c1a0814103c2115a0a0c341019e03b4055806304be10543e381dd02be0b340a0861a882b033c07684411d1a018c12f816706ca105434e87950efa07743e5848b059a12847ed923508ca453c3e24341819e03b4055806304be12942208e8d06821e243c6848b059a0d9420a84a11cc6188c3ca85e3246a146c29786e5075d0d060318441019e03b41b6869d21ce077c16686230bc61b7c0c58ab481570a54252884921a602ac3c5885b0d5e016414a84830412160445685e48157111414a90d31092033c07684830c2a13542f285410b12186c2cf802b0682166c055815f11b64362055c849018248d424484a904be164c055459f8f9248ac16687a08b37120c1a081c9023637f40af89ab136624cc3d482cd1191165e6ae8bbf16be33cc62b8d351696353c00e80b302aa3fa22cac1b718ae164e7d480631255163e54581031231023e04780148b1708e4061456b9f9e3524889448f9126015444543a38ee2106c3b6408f811e0372192c0e1028d0b6e13584251bf50b5e50d8465034504ae0da812a84b7110448f41bd864223ba095c4f10429040621d8a5881bf037c02484a5131e04040de825b0256013c04186cd0dca10fc605425b84b6263c16b80d90746013c04180f902f63d04749425b8632263c16b80df0092403c12c8ee305ca020c12d90f685af04043b6832514b106f64c782db063204042ca82591dc60b9417185268203037c08081bd05ae0c9453142d787ae0124935900e837b04041d1856b05b6067c4c780df009213442c58325091e0b6474a84a91f9206f416b87108b17162c4d181df009e1fea2c5c19f063246b402784910ff603d40f0888e82030f0c21d819f131e0e8c18c80490b16122c6ea80ed009e46b430480c11b62040402e458b8876037c28543a3931e0c642c78ed7074600fc06f80490496096400a858b0256013c06080f502fa422c80792451091162e18c8ed7046e162c2c783191f223b5c12c85930b2b295c192876a8b27012474c861b0bd6013c76b824b074600fc00a8259046e012406080f5211646122c7c98f06323b6206fc0df131d162e24581388ad72924192875a81bf013c06f856b064a1b641b083250eb915ae06f87fd06c2292a06fc31901be0c94247898f1dae3b6411b82591e2e04e45c140df8632037c2b3c7fd06d6285a06fc4c905c23b5c76c8e29046e092c12c80c10e0a005472180df091239cc267806302721c247ad8a5c8a9326fc4d288e11382106c7c1415b991632ac0898c82800747240638002820b056c082453781f605fa28fc8a702be26e219dc3230675146e28d851e8a47148c29b8c25022e30c229bc1130a63044462245239832305c08a8c228a3f1b0436f80c90dd1146e4f5882b0efd144e24289948a1b20d402a883889fb077422185572426462a266c49d1ca5126e213826489230de423cc5ed2369117e2208369047a1c02219c47924d6117c21985eb00921bc43b683c307be3f1c07685230182013c7fa447988be10cc04186f088bf122c02490388867120c42a86d9090610fc21981d90bca0e84027803a8867120c42a812f07421c4c06186d8885b03d40a6442181f647f2130c43f04c1107621d850a880306c423043fb819604d21e8d103051d020624b8080876b3ff432d41a386d2068a1d6c181033d0e561ae863086c70f2c365434d87a236820c8c47f1b75063e0c78190814b077c052432186d23c02186c4fd08d2237a181c43b0da50b7e2fe9040859b097c74c42bd893e06c422f42bb922a07ac4da42b7951a246a159c43d1e6d06f674c861b0b8e06f480741cb84aa072c05d424383c2090a096cedd02590a6621091ea852f15742f441f183d227220d9cd170ffd05d64af871500b62342099c1b31071026e04d83330ef1026e18c82970ea6123c15982b70eda0124253861b0c4614ec2f181f10e06013c36c809b0eba1b6418c82fd060605d424c87248137) (ReplayFast.packedGroup 6 0x187c63482c481230964778804f21c636b44828399012237848388c8d08fa0a44888923307b6364c57e848904da04840f088ba812309647788399009e438c482801301462a7c0488493191a444491985e115fa05e47a082cb0241028e12c826907a208d2048c2591de205f42f04053809e2414029801305c638c47d490251589014e4828de108fa40949198ae6808f06bc17084c91302128c0268c4c80533e641594027989e17dc2fd85ff0c823bfa012d07920024352011c43f05a9007e012801f004607fc00680470d79009635e801f004607fc00680250c0218741664025803e008c0ff800d004e1aec01280290d720b3430d85690b8e035c265816f1e0a014c00f82e905ce149a013c029004e10da011c023003e193c6de86a680471a3c30d85ff00462bd2029c6b1068e1a9a011c61b0b8e187400f8023010603640b480ed01f2014c35880910d6619dc00f84830d7a030c42a8664812319dc265801f0906009c561869b039248a4332405382d2007c0128029159243443508dff0d65008e340801f0c36014c2ab8023004e020c8d680ed0cee076409f843f0d79014e00f80830ad21a0404880530ccd0246012802703b2071c0b1867a80a700940138aca808f0b3456d8adc803f04ec3478047003e02440ef80250046191c06280530cce41d42c0853b0145014e048801f008e191c06281df0d7e009401181b100a619cc19886590cda0c64337836b05a20bd471580a680a7007c023864701222b642a185e7031619ba023c09103be0094011802702be014c023813d099e029c2a085871d51014e04880c50c9d011e2ac85851d51007e023801f004a00a402986a9020a14e42e283470d4504160238053003e0244354836102761a240ef80250046029c062864a80a71afc2778091003e0094014802700a6181c30285710b9a04140a0817706c20d1c0e681df1d8a1ae20e6c13b0d0905de00f813b004a00a401386870d56077c7648ec50cfa0d641b692410d29050600f86b108921afc27780530c0a17343038571027600940148ac90d420de47c980d6820b009401486ad068e1a92029caf50d7a1afc0148027086e0412023c01f008e04ec012802900a6194c32e83430282172c32885fd0d7e011c210866115ba198a029c01f02760094014805303be1a1c1a185cb0bfa1a3435f813b0052009c56e84370d16041614c86ba80a70d9c00f813b004a00a401180530d0e0d0c2e78543014e031c324405386ce007c35f80250052009c56c80c90a7215042e285870686014c21086ab1d8a1ab2029c053040d02460238664803f1af400f813b0122035e01280270d023b2434740918052009c2b685fd15ba10dc35d86bf05321ae200fc177003e1af406b869b0d7e041402380910052009c33286b303be0db41b88ec51b121ae2082c4ef0d65035e02380d7039a1994014802703be2b6429f85430bfa04120e6c43d0d3505de09d868e803f04ec347801f0d7e04ec012802302ee022c1199116803f1afc1ba80470122112c76781cd0076007c12790ce839b011c01480270cca1af400f81df1d8a48c435c401f8d7e011c01480270cca1acc35e86c503be0d9c29f8ec50bfa1ae421b801f0411011e35f813b1c7a011a0a0c1eb004a00a41a18e972301014e0f58678808f011c0618052820b10d422d84d4812b127480c4053804a009c029868f0d023a8424a86a680a71acc1c586a6808f011c011802900a602540fc8b64812b00a4023802316e6073410e4047812a2c6c0118027154a014c082814103ee011c781849f082505060e68140812b014c08281f9012a07340128023164a08c4593423383622c720e6c1050731014e02981cd1c3d08c62728b1e839b014c11881cd1e0508c611c808510ee014a0a0c023004e2d245a284e51681014e08280290046009c0a08b4300a607345b2802300520e6c5b9821d89ca2dc20a0c10504660a4411890c5020a1acc0a0869a820b0ddc10e802500461a3c08281f9163e07a4340420986c61aea082c1050d6505061b2868f004a1ac433d8e410d4d0416012802701121a3c3408ec903d2041204ace7b012902460488ab0827704ac35f41058ae2191474886a681af0d9c1b286568087010c54f840100862a7c8fe849f0362059c07c842e8087010c45a80d7059a18942c48d5101ae0774021824301b203b408282cd0c36155c0b381cf0982046c52f8a7d01fe057c267813a820b0b34410804301ae04140af88b4820b18942c4849900861f2c06b8209018a1dc2021c48b04be010c0a080c101da0d04254861b0bd63f1c041810514b90d060418a948283020c54a8a9d0876020c082804301ae1fe40a083c48087013c02182cd14fa28e430d874f2141090e16686250b12187430d825f01ae0d041e98a75082a090a1e9c3d301ae223416686250b1211143b49087102d111616686250b12186c06787f886830f4c44680d7059a059c1a08a9507a6186c0ee90bd06ba0d8451c804f0ff1105606f84148487120c45589fd2216090c0f284c1102d10562f580e9018203b47e3844487a7041416686250b12186c06b83d3152a1054222c8b3019e207a20ac48b0e7222d21e9c1051eda2a521a0c6250b12186c2ab889914e6057c0ee910b01e2110c0f28efd0275041616684a50932041405e804f0ee629f402786191b7e0f4c7609106820b)) (q (ReplayFast.packedGroup 6 0x33e00d89ef009e117c51140bf817e2a0c02a82cd0c3617ac12f91ad01da3f1c53f40bf94ee033c54180491d32186c2ff8569017e227453f811d1bb6008c487817f14f9033e54180491d3218642de8a77017e122c00d80cf12d21ddc027875d01be292c860890f1462288a067c0bf0036030c4b440bf81062a0a051cf471dce499202ec0fb211e012c22481691c023fc405c8125223e063c0824047847a0f940d14045883629f200dc01b008e3c3c0f380451012243c4d78a6f24ae292a023c0450036011c0da80a2808f26bc022804714fa243c20d805c814729f4096890e808b006c0228401003606c402284111e1e14441cc852118a9011e53b8045808a2414023405d84de29fa023c04501f6006c2138421168e20245118a4b121e26bc136875c8037006c541404580362a0c023819b008a440c2c691150076288c5258a7f14fa1484243849507b901160cd8047101244345118a4b062e1d7200dc01b008e011488a850a808b011453b80d901f20b046ff8906808b133c02e801b0916018c166861b008a028439c81cb03dd01766cb805d008e142a02ed10d003702fc05182cd0c4a162400d896900ba2024921875c814702fc02384e106b2028c04184a5019e365c483832f04aa04e2067c0bf008e138406782cd0c3617ac12f8107018203b47e389ec820f02fc02384e106b2028c083890683df011c40391e11441041e250832f0922267c12a81071d72153a067c0bf0146020c2528047019e13841ac89e9062609541978491060e153c09c899f020e11c475c41398852086a067c0831006006c4b180bf059a18942c481491356490c3ac40bf8106018c53b40a38106006c0518063121a258c53481ed0ce22912051c2cd0c4a162431185e3003602fc0ff80cf014643bc1638970819f1ec4400833f0d9d02fe023805d0582138202ec149135d01160f7880d039621e200dc0bf00c60b3431285890c3617fc2f5804504be05a4245804700ba37f408d80cf02723f1c20e8ad300360a743d78f4105da4202067c89b100e033c4d6405d817e018c16686191b7e186c2ff805d008629fc0c8c43b17d1017605f8063059a186c2f5825f008e064453f8fc7083a03b46cb89070b820cbc02e419194fe02fc02382c1083902fe53b81690106012474c86191b7e186c2ff8047222a202453f850b1dfe36548818a7c813305fc0214047808e026453b4047808e02fc54140479012077c0f080470372018c16a8e010a4a06444d642d580c620240ef81af135d02fe404812b03be26ba023c099108a02fc0ed892f05aa25ac208804703ce259446242d5817e076c04c8963108a24bc16a8063235a06444b340bf908a02643e28803017e202c031841f059a46b430d80ed0bd63f1c40340bf8132104402381e70f3a040c40240998132211416c808301f60b9c0ed87c5017e202a173c92f017e25aa16cc2d50f0e076c42142d583b207843d8409981320b6440481df150605a429b81b5135d026616c82e705aa20240f081df113e215c04c8047020620c2173c2e703c2077c44f81e710ad0b9e3c3880b03ba079c3e242d982d2036404180f91e810b5644c81e110090646166861b0bd601240768fc70322258c40181df008a26aa0c8c16709a20b3430c8dbf0c3617fc04180f91086132c77f81911e0a010a0a4d1ad01ea0b540d7843905b20a1429284c502910b668d680f505aa005407d84991ff23ef420881af087247742148aeb0af60e642908d5885ab46b407d803f13fe3fe42628f0285933d643ed40ab81563da2162c0db01810ad62278a96855f0ca428b42ab83ae4842014c0291e510a4693a90631fc909b60628f771f3641d2129c0df01d1054e169838902a63f62127c11b0ae9085e10b884c848f1bac21f876a84870e546d18a16847301fc193913c84670d842f24227844e0aba118c3eb1aa907ce21391aa838f071c0f941d38792074a10ec0f70b81085e21f897c8413120c2f241c78a96071a01ac1f90069081e2239178803f007c164400b803e002a0e6c01f09f1072600f82aa838f007c28e40418c5e0f2c21181c707de1364250928b04d201020e3c4a104a618ba020c0411bc105fe1e580d90846128469641778a420e646384143871612541ad838d22963bb20a0c4a1081504f67d4813b8a360284495412181ea1702082cffd0649038e73080e281af215c6f988948147028c06380c51351028e38d80c90ead014e6118531186100b601689ae808f06d40f38128806f050c7f640258672282c19c839f00fa1de460281db06c2025c5fb80c7004a06bc01b875512360b640f6856e806f13cc23140258ef203144e44019809a006416782e105c60bf46f0856508fa48cc54f8a0b006d006612c8ef1003229c400c838504b23bc4027890506e60d3c1e38025051208ac023817d00a6463426e82151f5202468128c3680a748cc5b083f70365011e12c8373009a028a012c37300320e141a7828104b23bc4026804f120a37848388c8d08fa4444532817f004a2a7c91983c9008e10c443180531b55006602682591de2013c482809100323784838847d02fe48cc0238fa9204a311a00cc259009a02441b980190147183459d401984b23bc43bc890507ae05f41ce82171dae0c641b982ed069e2ba469982890456444469e8b5d0032091c2c8850f0b56353445d82b50546) (ReplayFast.packedGroup 6 0xc2c18890cb04e2347a040c8bf11a9018e1eb908a80af04ec03180ab0232011419780c101da015c72782cd0c3617ac12f848307ce08dc76b82330035015e08c804507ae015c22082c880af120c055806304be0b3430e861b0bd604640228057018203b402183e7023e02040f487aa80af1dfc70287bf023e015a0aec2cd0382189209dc06304be010c05583d7014221644b8813b24fd010e0cf825f07ae02ac021908b201d010e02180c3007601140cf82cd0c3617ac12f80c106de2732021c2530232057402282e100c6132c1eb80c101da185c25082cd0c3617ac12f8043062a3bc20aec1191bfe37f402282c4823f08dc8c490010035046608c8063059a18942c4811f02ba0dac3c8415d93321e0c0c786e2823f018c16686250b12097c05583d702ba05dc08f8999031f19a45b7417780c6097c5b1900e82bb33c4807411f859a186c2d9845c8233018c166861b015642f403182cd0c3616cc2f5825f0ace47cc4118a3d1eee1dd2074c35d09c102ae49c819f02ce02ac1eb80e907b2374408f81190f95047e268819f059a186c0b386191b7e17fc37d4119833e097c166861b09a602ac3ca832b099616cc2508a6b237e0efc4d28119112103a605584a501d21c9c7a940ab87ae011408f804f0155047e245804509a20cbc20f811f09523b5c027861b046e2abc060411f808a0f5c02780c11fda37f43be4081846e107c1eb811f010222b40ae81771d3a050a0bbc9991de2403c02782e10af1057608f80a110d6214441e827724f20e9c7e44081823e107c1eb88ad131602040a1850305e213da0a1c08104090436220810c827b0c9c1d7413986fa02bc8608b85248a06bc0fe413583ba303c4e540f78646050a067c4f3065e2f8a066c0491f8502d607b8d49146629640b781b9008a3fe450081350942063c54d8049059a037c30d85c7016a0de419780cf019a006a067cc0d1dae1a4c73340b594b22a141b28719150a0b3431185e314b21adc0c0867117aa3b1c0ae80cf08a202d40e34135808a100454a8ff902de2a6c8ab82cc813711240b7809a81ef2a5c4828a3c813703dc09282f7223d024626585530b1621da03cc0cb0ef1014e01d8045808a493c09a404580f2014c0cf8045174a159464680f917e609f41e640538396013c0484045809e072c022801b00f23c7c2238091033e122c06f80490aaa014c25340919e3e112c2238439008a438c5388779153612146e0809b0632024204dc5e50bbe04e2048cf1f088e2a6c242804514e20954871844b0872006c1bf8307059e37046ec82810551014e0b480ff14b1011603c8053008a0032029c0532206013c0bb8ed9065e01e404d81b7027a024204dced901360cbc0299103009e2a6c242817721160c6403c8dc1038a2a4c0f78367104d07be85e8a6703cf177c0c58826838b123c2018a4d20d222a2022c053220605dc8458ed9065e013c04d831900f201240cf84ad0c46178c0e284d3008a206a0e2c04921162a14804881a808b0114807818b1e1106d69478970835b3b7c196405380a606b41448429009a149c00c41ad86fe0a9c214405384aa396412a804d04c6013c03c8ed9065e47742ca84c905c2128c8d392351a723c7c1968213158e014c098850d08060eb455341a598422fac19e8c1c831f2414199905b080101e603c817788963c7a09cc573152501e60bb81390396493c17084c902ce323402791ad009a04f456b842923ba151403c8c5682ef04e412a81cb249e0b84264816702fa01341e38ad702ee3fb421491dd19c6165a0bbd2311bc104e609a81cb04aa0dfc10382a90526004c632812704aa0aa4149839b0c660dfc171860d208e381c103814123ba04c42cb80791a0d04d612a8f8f05c63ee205dc167035e291a03cc4a5035e037c78f84dd088e112c05d80791db2013c09e817680f33c7c22584dd0176111c0d780df059a188c295809b00f2013c09d412d86ea006a06bc8fb0f36215441740bf81fe006a040c15f10e5011602a8a58805b351428a903d1a962d6c14d88d2803702fc00d812b135d006e0168a77017e07fc0408f0f0036013c02281eb092e00ec14c812d01ae2252096c5210aa10116022890e810301144878a7d025a2274040844f14fd04b605f812d0936006a096c02d14ed011605f849f005a006c53b875d093607cc00d8a6f0196030c09a402d94fe006c05f8045093e059c01691fd034a013c0d8812d144627bc07681b107ae1a4418c905b08c100b6016890f003602fc1eb82bc825b0e0c225822716450116487802d825a077402281ff005a06b409c84850036063c86641ad808a227424280bf008a006c027813903d615448998385203600ea096c89d008b006c0f5804513de04b4537804f0eba288c0658eeb1495011614a80450036063e0278868808b006c0278045144608f453f875d1f1a17c42dc85351495011600d81eb082e011402780bf093a46ac5378a2314963a447738f4681af0e8437388870a5e035c1918eec8273110c44e4135949604d44b4412d88962af2067c4d30402407205fca83025a020c53b8139150602fc00682cd0c36012406741399506122c05f812d001a0b3430d85ff0bd6012400d830314fd04b688a8a83017e003416686250b12186c2ab85eb009226bc53f889d03ba00b48f9910b17e229dc0f28969035a0362083c1d70389)))) (q (q (q (ReplayFast.packedGroup 6 0x3a6430c8dbf0c3617fc2b4848b00a643dc02a800d02ce05fc91489391cc63dfc02c8385034236dc03d87ad138245f445a4059a1523efc4e040558062036402490c1070a3f240f2817d1d5d00f6018805321ee03641b8803d0992012474c86191b7e186c2ff8bbd07d20fb41f588231656403c74980f91b6e05a40df822521c23bfc29388211e0e09a475f8e6102b22f82029c58d006100f602280310106013c01882e104b23bc406c804902fa43dc93b900f102618243fe867103ca0832018c03d00b2014c02a804501823194018808d013900c60188049008a22b44f4900e811b012406f805300b2011402a80c116a2023c1c2808d1d0248d42448fed094e2b7c30c81e50a11023e02a8059011e2bbc740408f80a6015402c804501823194146403d80b2014c02a8031094a1ed442480450932030401e8e81019e3c247f68adf03ca19c424781e10fed0166029805500620164050908b011d02863da84991091023e06f804921e200c4047836b1465023e018881a80b3015402980311466012401880df190a129c30d85b310360124018836b011e07848078247087e0162047c88b1eee1baa02ccf7714ad014e0188a9700aa016402980311036023c00680b50eda141452c408f8062206c26580491d32186c2d98553018203d46ff8a330eda00c47bb8a5880a7015402c8053006225d47fc80490062206c8d78a0080a7012474c861b0062112c022808f177a014c06f80a103d2206c6a185f324d5028601889be811f171c018801b0626023c00d838f0b32099a047c03109061fdc4ad8101080d016602a808f0062012474c86230bc6016440d408786ce389202cc03114b2062c219405580aa04e402480311d32186c2d98a97150a013c219803b14663cf452c405783da247a02ac03100aa0164006816721160b3431285890c3236fc30d85ff0aae00c44df8a97115e3a940ee910b00a6079477f862b0982074454a9149094205ca02ac0310092021c22589bf020e014c02a8056810f3fe40188049010e013c05e8053137e00c40eb900f1e1628ca047c0311509021e043804f006231dc00d800d059a059c07f803114b1021e7fc800d059a18740188483009e31dc2d7803100a6075c4df4053806225d201ec23f0079010e1938e030c3616cc9414031810e067c12f82cd0c3617ac01880ab018203b47e3861d00860284170801b05ca0b8c0298483011e24dc55b4087810e067a055c04f00850286021818d00a61104021803107ae129412f82cd0c3617ac0438167009e03040768ef307ce08dc77880a10156001c52340ab83c610a462b40a18086013c018817d0181021e021804f00a6110412f82cd0c3617ac018803d01da3f1c779825f0932020440f91af12f1020600380ba80a700c450480531d32186c2f5804300623f1c076828a80a7097c0cf4043833e00c412f83d71ff20b3430d85eb01020284029804307c203b406083df010e16cc7fa832b1e7e006c27689428087021c01883d71ff20b3430d8043078625044c4816f17a21f7405580bd003603fc4f040ab89da3b82050c081059a187401883d709063fe40298087141202842d781d71315028612f82cd0c3617ac7c6823b04823f1c245861900620bbc06a816513160b3431285890c3236fc7df90ef1d4a02c416180b702aa1a640e64087859a186c2d985eb04be0b5a029c03101020b3430d85eb04be014c8d680ed021a2822040c03113ae00c41668087010205bc276801b10d203fc50b408181420b3430d85eb04be3dcc04091ac8143021c0188fbb059a186c2ff85eb0c3a097c2418ab70bca006c7998a3d1f1a3f1c14e80ed15a6176c08d8ec102e20a12043c0310182097c166861b0bd602060768fc7147900c6021804500622bc402ac2491bd500c60cf8043059a186c2f5825f089600c47e380ed029900c60cf804500860b3430c8dbf0102420401880550036122c3ba84ab147901561ba8015224e319c8364031808601140cf82cd0102188c2f1844b029a021c6f6803b1f820dd402a9055147a2a3c018813c80ab006c01d84a500860b3430d814900aa13846e981db128d021e02180ed059a18942c4861b0b6617ac12f823707c60f9c06f8465099e052417987ed0e8625449218996810303bc5914057a262423202ac5b31e7e28f2029c2cd0c3617ac12f80571f8d010e029804300aa0b3430d85eb04be015c7e388b680af03b48d640538142010c02a82cd0c3236fc1eb91ad00a62d440f28ec309e64304231805080a713cc0d7820e8087067c166861b0bd6014c20f8057008605748f9897c80c73fac00d405780a6067c166861b0bd6107c8f989c480a7010c05583d70906015c1d0819f059a186c312853d0b12014c08c80450076422c2f2405380ae0e8420f80ab07ae3d1408f8053201d015e4308057114e0204055813b03d2107c74c86250b1208140228883033e3adc0aa927f1f920b0c05b83850c32186c2f5848b00c63e2c80780e909ba006c9428087002a034445b8f8d05de08ec12081650cea073209dc0431099047e055819f0142216416688510a7a186a040c0570102013c16686250b12186c20f811f1332117c4c5411f883e010c08f845f09fd047e0cc8942823320f40f481428103107c027900d00c602ac24185e5008607dc0258081094a06dc6758d291f920e14036865f176a) (ReplayFast.packedGroup 6 0x25e04b81f11f3a05a436e81c18032113206cc09d00560362055c1c101790286050802b0155086e01f91d6843302d46d28100842f0c8c1c581eb06190856491841b123d084e1ad835f019d083e19c82ea841b0ce414740938672024a00dc351003508261a9801a840f0d5400d420186ae006a0ffc2890035022e045801a8113022400d41fd86ee006a0f9c373003507c61b8801a83df132400d41e9892a0862023c441008d026e10e809a8033066c00c406580ca0a1a00fc2b9003d079e1ae859c83c70da41c941cd977a006a0dacbd10b0206d20e5c3170331071e0e58045038d072e068836d0181071e041836b018107165d0831106122e7a079c1f7038a21ec46b838701e5071667d8bfd067a34020e1cc45170230941ff8a5e804b009406680871d9a02320e0c3c302360aca0dfc13719e906d65b78198836708a409ac0c5033100360068134835b003454d4079801a01e20d5c00d0369068600681e6833f00340e14025801a009200cc00d003106660068778831f00342b5418d801a07c2099c00d026505fe00682b682f700340d94175801a05d20bbc00d153d05ce006840282e300345794165801a1f420aec00d10c505660068aac82af003475a4155801a39b20a9c00d1b81052600682ca828700343aa413d801a409209dc00d10e904de0069232823f003444b4119801a444a086c00d21c9041e0068fce8203003453340ff801a242a07cc00d12bd03be0068a5481d300344e440df801a276206cc00d11e1035e00689e481ab00344c640d1801a2832067c00d13f5033600688148183003441340bf801a1e4a05ec00d154102ee00688a8816b003454940b1801a246a055c00d12890286006884e813f00344bf409d801a20e204cc00d0f79023e0068892811b00343ff4087801a1e9a041c00d148101fe89f807480cf003411b823d153603ec1e7908f017101660068f6d22022a6a02bc00d124d015600688ba80a70b8400d4049899605bc24040438982006a01ec05712e900c60d78040801b010c0278031001a12640248043007a06b2024c48b008600f402c8053008a0122029c03109320032018c0310106010c02780310086011406c8053091600f4252805500ce0126150804921ee2df2033c4c9182203e40bd8bf309463e8202ac0530062010c2528055044a128c0b4870680ab00c406c80f9203d014e0218031231a137400689810429010e0188083007a010c029805501863cb202ac05500a700c4029803d01be440c01d875e808700f402180c30062014c881809900923a6430d85b300ce078444188a7010e2242033c8130fde494c3fe4043808600f401d804900aa403c74c861b0ad210fc426842b221d015601e805512e234ec4a9405583b2012474c86191b7e010c01e8d83114e49944484053808600f401d804900a6015402c8d31091a2ffc45a405580a6010c01e80310106012474c86210c3217ec2ae8055116e01fc033883680ab012402a897d1e56249202ace990c4217ec01d843f00aa123203fcc4f105101566278d8280a700c40418053008600f4018804901863a6430d805500fe3cb4061816909a201246c08027011a2a2a03fc03b0906179403f808d8996036456a82570036261c112851880ab012474c861b018600ec87b820900923a6431085fb1e5a360462788b503c22082029c043007a00ec0248483145a3a6430d86210bf6016406180d71d8244f42f28d7d24f60be2021c03d094a0b3430d85c70b6600ec00680310092120c04181af00821264262804300a6179402a83371aae338476091bf16b604dc4484055894a055c0ec894680a7020c21c90f700fe08e489e81531f463d9400d4043801a00c424c80d901f2020c01e82cd0c3616cc01d84831d26179487b8239227a3cfc17a801b059e0dd46dc803f1b4d003601e8031001a10e422380550092403c01d804f24ed00360298031007a010c1ac8083001a43dc2708055806200f40418edb0062020c304404386b2020c00682cd0c36120c022838306ea006c69f807f008644f2029c0310106003416686250b12186c252803d0906014c02a8045007613d47c9877d0bca01fc2a6821724e22fc43c8405580a600c4041803d094a003427a90f709c63e4c264877d0542138201ac4cb0069014e006803101b203e4041803d0186001c84681f9002205f4896403d8092122c02a8059007a023c02990f71b2e023204cc0490e8d023e01e805900aa00c48c7848b0092163459590f7011b1824731403d8062036402c8099011e2ef41f58055007a122c04680490b1a43dc731817d16be027c5e78c06813300c406c804903560cbc06f817d0461023e00d848b0062015402c808d0092163487b8e6301b203e474c861b0b8e3a4c0b490e100f63cb404781e110e64504441408f8fbe45043f7408d81b203e4279808d1656365c197870c811b01146c2890680b3020c01840558062020c01880491d32036407c804f00aa22dc51e805321ee28241b4900f03b225f40b48a63245202fa02ac031009e012474c861b0bfe015400d805924be440c140808d071e297c87d8890811b012474c861b0b8e03341ca8ec080b3006c02780491d32186c2e385b321ee21a4807805901be43041c28f3f068a090a02cc03100923a6430c8dbf0c3617fc006893902ce3bfc04c40558062013c06c80f90092)) (q (ReplayFast.packedGroup 6 0x1f60ff83f080c335e4105817d0135008e011803b0106121c0c786150b7201840cc402380460036023858d033202f4279808302020b440068139089609e40e380c1039a027c79e807d071e389a006c101008e0894006805714c246b2006c0550332020c0238501013e003404b9033018103767f88230810b45ac05e4079835a00c40d185b1090e040424a80bd03c60f0c0768577235a019402b8163013d00c61688100804703440418023035a063c243836902b218542dc81990a6a0402011c0bd031e020c24380d106d217442fe84d50ae2011c06e8055004601e40608041013e376c01880568047015405e8177010a008a06ec0bd031e11247f880fb02ee04dc12781468047008c08e809e80f3020c0c781cb0201011e0c78047038e020c07480c1090e01e402f80dd013d01e60c780470106030407481710369011e04180e9031e010404f804701a201e402a80df01da03c423a81ac81bf098405e40478082027c0c6815701d2121c1b491f502e203ac24383690c2a16e415285ef008e037a075c48706d218542dc82a50bde045c16b80df9a9206b206ec1350555035e9218198814313542ad85e50b0203c45f88f851396028206acecd0201034e76f807481730e14031409b81a6053203ac28d040d0196075805f035a019403a9043016901d602f91ad1e9207cc05e8029038e01d40a2811b024a459c2f686050bfa46d42f186410632026c1d7838b0201026e1d09097028501d602f8169009a07cc02980bd033246b401484cb0182015c09b80c71cce12040a281250bda46d41f983190c0214a403a805b020101960d6805f235a01bc05e81990052071c57881450236019404d860115a60a040608083018e0ca406a80b901a10356225812d055902e611e9088813706b40cc81c70b6a020c19482fb046e0564225812d0561019608d802900be02f40d68199038e132c05a855304ba026c0328082813706643008ad300ae03447bc810080cb16d4030cf3d0201017e0328107017a06b42428029038e030407481df0ba2174c2f285af0bfa36fc2da809b032205dc014812100be37fc08080b50342066202fc029018212140e3805f016a02e411b806102b102e604189a705f5026e03281070052071c0d6848501d203040ef805703d606ca032c1690a6e06dc0148ff1033205dc09b806503ca030407481df018a0542032c0fb1fe2026c7fd803f017211bc032401b8112006a042c177017a046409b8f21139e15d202fc169204e3a9c18e405d82d2475c706405981b2021a025c00f23ae0372024ceff0179010602e804101123cd2020c00d0052017c3bb813d008200640b480591ff6012c87081951b5a004c107804880b3003400c811f02d202146d6807b00ba017c02c84cb01aa3c142508423028208bc10740d5817a05dc09b81d301a1017e00680190052030c02f8199012e43041c2808300ae3ce4080405f82d200a46728f4c808301040df405d8122013c041835d090e132c01480c31336063c02f85d31b7e0174074805722ca040202fc4cb0052030c4cd805f039d01760b7805d03a207944ff804f010602440e780d503ba06641ae89a5071e125434184ea81ab063c0278083090e02441ae816f00ba07440f2802913fe03a409e8de280bb0244027808306ba121c00681cf01aa0174126849907ea03b407481dd031e272a06ac0851b5a003202ec08502de02440278083001a02f40c78de11caa4a042db85b105be05da006c05d01aa016400640d5801a132c4cd804501d200a404881cf01060d7406b405f83ba03a2006c091035a00a40e78443090a116400680d503ba03c44e5835d009e037a006c02908b2017c1af81ad090a073c014800d1349017e05e828306be06b41e1848503d241640b085cb0bfa0acc08d805e83ab014c10391191dc5016626e802900b1073e014805481af06b4568800d81e2003202ec0c3005301740f280d7011201ec014823b02020b74068405d809e035c044807b005201740d68169039e02f408d83c3023e08ec07786050b9a372406840ef8566034206bc02906fa02ba014c029012307f410e402980ba06b405e8245042600a405a80d10506024402b816f03aa046c56980ab8c0a173410c409181a20a0c02e81ad07861214048846902c23e240e885cd03ca190c8c04029805202d2048c0d1050607a40804029812201ec122835b017a015c014863d0b8e3aac07780d6805301740d683c302d2460406881e5039e046c0278029010502461c4805d035a02440fa85cb0b8e17f42ef80ab009e06640748f71010502ae0558efa83eb02441ad807b01de02f2048c08501a242b427a81f5012103be141834320b203ba0a5c21b03a901e66a481ad090a112c074809f02ae052c05a8b8700f207bc877810706b6183a0a5c09f031a055c11c8e83029603d422582508297052c8bb8e1e8477112c02591311ec2005211cc57f089603a404f90ef00f210b412880b48467362c8ee84a1235a0d345914231844a11240a680fb044b08c421491dd044a154c09b8afe8463034482181ad0852477409c9081046207bc09b8d5d035e1eda118c1770782020c1698320844b04dc8ee8429035a05dc11283c100aa015c2be8ffe844b06bc6ae4097812e07c4060821d811202ba04bc499012e01140cc821d070a020c0808f3b00ad08760f884f30771) (ReplayFast.packedGroup 6 0x2f0200fc06f001a132c0f28ffb007e380456f80db002a05a40028047095e137c90b91b5006e089c00f80e1003a0a7c01688e511ce0c6c474404783ca001400f8adf01c23fec0dc8071008e47ec5d18cf31aba351c15f81c918ad011e00681e51ff601c46f88adf01c20854013c001022a3df200fc00d1c022b7c06d8ffb007e00540b484cb1f4244bc11584af04fd001600681e515be380406d80371ff600fc00a84c71f2600140568af0803b00342778027003a079419a8ab3084e130c236801f1ff62b7c01f80db1bfe005401b902b15e1007e006801f004e3c3c7fe801d0082232c00081031546238200ec01d008304ac006401d803e07ec00e403181122f3a014c00d066a05a400f84ef06920ef200ec01d003f003427783351c9100760068069176a007467583a115662d4c624827b0166348c6958d1d0546007a013c00d09de0cd42394025a39e0032009c2650185004600684df000a12fc2388381004a0de409581f31faa127c24e837f06b201a40cd88ad0022043c2888c4518860e8c0098bec800b003426f8005098611c4012800d09be0014261849f03e60de47ea838103360dfc0348473009a319407e804b012600440068fd5025609d429980f280230034095802707a9001600684df000a39240344005801a04ac0088275000a0f54006837903e63f541c0837f09be04ac7248179009a07ec8eb81d1041a03ca008c30505fe0042002c2ff04ea0e04182837903e60bb40128fd5004e14b46848d051a1e2d3c5d780051a29009e006812b0cbe00340958511001a04ac28f8323070e31c2012c3050021004e242841b08a61524410819d12450046006830703e6137c7718fab0022130c263800d093e3f54097806904ea00340958511162100460be8b59060d00360068019001a013c0128013004e004402f80c1013e00440b28155035a12140e384d50b12035a013c01101d10096009801100aa03a4008813b02ba071c0d680c1090a0282009c045001900161888004802300440d7800d0032004c8ee8429026e3572009c081235900460068019035a011400881770946015c0208013046200940aa8429099605a4087802700ca04347ea90bb1995009e0b4817701da00a46df85f50091004e00680110946010400c805d004e319400984cb1c1a0e5c31a40298bd22dd2013c05d00ae00440098067001a01040228019027601b40bb81ad017a00a4029810d1faa01d402c841b004d00a600684a3099602f400c8045027605dc7a481ad0052079456f80e7024d00a622784e90c7a17ac20d80271ffe0272009c011001a0064112800d002201040a48019008a04ec7a481ad090a066401480130062011a02ec00d002201040bb8199003211fc0b4816b1c6200a400980fd02f204a45988103026500960cc800d008a00640d6848502aa00a40e3802500c2018c03d809f03b646c42e985df1d063a2c02e4061833200a40e38385013e076c8d885d30bbe18ec02ec0ff031602c2012c00d00da06640868fd5012600940ba81ab1715015e026800c8083013c0064031818e071c00685d30c2a36fc2a085e3014e062c03d80f9033e03fc05c9262805300c40664013801a011402b817b033201840158323019d004603c800d003206b40228199002201340368013008200a40868fd500ba01d40bd805701e22e5c02d805880af02fc372805680eb06b40cc8b17167204cc078805b011d00a60098041002200340228019009a01b40d6815500f20664014807500fa023c04e817300b62c0a03ec1c702d212140f085d10c2a15642a080a901e201ec855813e80eb01040604029801a01e4008804d00da004c020802906320304030c00d008a05ec0e38019035a066402b802b1772033c2ef818a80af00340cc804502f6036402d80bb02e601fc0c54029801a00640d6805303e6071c05e83c3008a05542428199060e08dc125807500f600a40bd805701b2016c03086e502e62e22030c0f103c2182a02bc0bf010e0334078805b06462e540be8bba8053071c0cc802900ae021c04680cd00b60c8c58a405783c23d52014c199011e0274372805b1629004e00680450032055403c81ad090a004c0cc4011801a011400c815500f206b424281990022004e02780b5006204040e381a12362027a008c199002600340228da9005207cc0328061002201b40be839d0332040402b8f6f0169018600a808b00e900a60cc8013001a00a40b48da9003206b405e83c3008a01342f68bf30296399c134823502360a0405580ee802700340b580f5009e0184006800f009e004c022807d0126009404f407d83e6014c0694079801a01140278379065e019c03c8edf03a901e60068067008a00640aa804f035a121402b80c11c32027a033c00d06f2013c0228f9d038200346ff816901ea0186092814b00c9011e0bb80bb12e202c40bf81ed02c6061c14b8ffe8063021c0468ecd0131008e79e838b1c41003604180610182066400680b509f60402006c08300c2011c011815309a6003406e803101a206b40d180790b621714042810080c3011c01184d30106063c020809f03b2015409c80b500c2034403e8b23024600440d68067012e46b40768bf505f616dc2f783e7082e08ca04bc09f00ae028c080407d808e010404f8139016a06640d780d500ad01861c1844b03320abc03e80611645))) (q (q (ReplayFast.packedGroup 6 0x158c28385fb0c8a101422783f9008e298c23b8abb071e014c000404795760e1403280570302298c874838f008e07bc4b891a700e60712010c4930c22157c707400b83d6115424984690206383c0cb8dc70ac6158405b85fb0b061014102802104420c3c7ef800a80f70e2487e4001815e0002039c19300010196046800080b3022c000405780ca000202ac057000101460bc8000800b0744002807b071901261688e391ee1011e1c2838f03e2023c1db404180ba07ac48c403d812e000200ec01d0fd500be008826b04460b8c1834015805e00f4000801b02fa013c02a801f00b2014400a80a7008e01cc36181eb00f900f6024800102fa006c05680a301c201440a28189007a03c459b4029808200a2006c095001902ee0208aaa8173133400640038082000a05ac0410a2502ce020866a816301041ea40af8daa0032056c041241d02ae020887a8153010446b40a780823aca052c0410de9028e02081f881433c3c006409f8082445a04ecaa90019026e19a800c813312fc006409789720032047c4ef0019023625a800c811712cc0064089893e0032043c0411369021602089a4810701044cc4081808207da03fc041136501f602086c680f30104392407780821c7203ac041138901c602089c080db10940064067884e0032032c4bd0019017e02088d880bb01044dc405789760032024c00d033600ba01fc0e5021500de0208510806b00743cd402f809200bc01b83a10076015c01a893d076100d60068041006e00bc02b803f000200d40be801b0196031c4cc81e700623acc0fe80af00b203840878109028a127421280e512620d2c0988b3711ae045c1c58d1080b300040be805c806300c47fd4057808200040be801b00ae1bd4031805c805f01040008179006e006c1d08059005e3bd40318ffb179e02241c48fd517be333c6368d1100e6012a028c00d000205f464b801b00a100be020801b005d0126020801b0092017c03081fb00af019464b8cc300ae044c6b640658082003400d800100c607dc6b48c97097a01dc6b640638082006c907406182fa000202fc00102fa010400681e5003601740708adf10f63c3c087405d80ae017463e8c9f022a322a02ec05d19a2045c0ad405d822604446894057801a000425e8c9d199a044468740498082006c024805700b21bd4014866a80b30034000817d003600dc64b805199fa045c0888d6d00a2330a02bc00102fa006c0398055801a307c6208117022231bc6158051884a043a025c0410036060c10186f6809300dc00d800102fa011c020800d00d22f1c5c98bad10f60444787810f1739011e020800102fa006c907806f173a2e4c0888bac807f005c62d40378082006c0fd402d801a07cc029830704960b6a015c3330019005600d8015001a0104013833300d226940158511005a26e2015c0410e4a010401389a500b601040138069006e00fc02289c1020600ac02383b503ee2aac5cd402b8082262c43080f100562c147fe8b06808f003427783330022066c0228f931bfe113407a822c807f0034020819b137d00de00683331e1e01044dc8041134a1444016c33b0e49009e02088e0802b00340cd8027005a0054242891e802b00dc00a80c50e0500de006819b008a00da00ac1df008a00541b688ee802b00340cd82290556079448f8919119e00546ff8adf024a20da016c00d004e077c0cd8045066603241b3802d006e242483483230e0500de12d8fa711d500b62428acd0dfe0c8c4814027804e00340ef819b005a38fc55d80c50c7e17e43b3800d1e1e1dc43b68e79083100b6006838503d60ccc008819b008a00dc1c7803f090a00b43a589dd088225ba016c00d066600b201fc00d149e13bc1d94037801a01041c2833303360114031807b006e00fc8698761125602948319074807f07ac24289f9088225bc3b34037801a00b62778408804f48dc1c2838900c601ec148401d8082266450b801b003a28b492b88fc803b006c47e8745001a010450b8335133213bc0ef80c51c7e0e141c781f10765006e00681b10001005685e85be802707f400d400581120742000c0050c5e0002002c007001a00040b3849f0351000600680150026000401380050ee200740348bb4803b0034000802714be0014191805b1a4a0ccc77488f880270004013801d151500060068005084a038c0098000804f00741ce800d07f200dc01391cb02560014016807103f630046908d27067a080410484711c3500b60168037000a007c6928bb50616349a01bc3f9021e09cc13e81ba805b00741ce801d004e09cc529802d006e354c1d58d4c806f0e9c1d48d4a805b31641fc810f00020ff413a8c56804f0fe40878001000a467400fc00d002b04ac0fd40139a5204546754005801a079400284f10421001600681e5000a127c0b381a6800b001446b86f5002607ac5554013800a007443d88e107f6233a002c00d03ca00742658ffb15be38040b4803f01c2036c00a80051dea0ccc0288089015a3f5400980fd006e04bc8b484b1096e08bc90b8fa11cba007c10a8b54803f009c8fd4013801a109c0094005801a38040f28adf01b63fec01f80051f0e109c6d69129098d001600681e51ff600fc7008adf01b603840b484cb003a001426f8047084a12bc90b91b5003e00040818183057600b4760806f0a2a0c6c52f402d80d2) (ReplayFast.packedGroup 5 0x4662003c01b00de002400d800f00c603840528081000e051466e86f0801f002400d801f0022003c6a480b102da1b84681400f8022006c004801f00c2003c008801b0012007c050840f073a09cc3b38c5f198900460018009002a0184291801b003e01440528031013e00a410d8fd5016628941d483ab0b760044139840f0745004668c8cd717ce012c63a400f8746053a002c16f0009002e0018083063e0212004c00b00220024031801b00c2148c01480cb0081002600880630036007c00b80088017000c00d80270106021402d831f0026002c04d8081001e01bc5e440138006020c168803b00460172008c01b0102003c00b8061183630e408b8c60801f3c34009400b8006020c042801b0142018c039831f004e026c72b80708007002c0158011005a0c1c12580450032000c0078f9317e64484226400b8056003c00580990112007a016c00f001611c40158098801709ec02b8011060e011400c8003001e01847c980631fc21132001c01b00160e841ce802b0016020462e800300160e2c05440038016020401680a50102002c0158069005a02a4191800318e100b60158c5c80072f94065804f0005002e005802f0155002e0168085001e006404e804514be00bc4b88a4f120227740eb84850882125c005821f0c7100b6017839d001e0274015806912e202041dd802d021e013c1c78033239a331a017c00f207d004e05d8026801f00f402a800f04fe023c1ce84d700b2004c028804d0602399c24040138036135c02c8301009e01a4007808f007e00dc01e808f00aa004c017858f022a00e2017c08f00aa30cc6168c2b185e0e948184013838630f2007c055005e09a4022801b09ae00f404780590026267c032800f02d612040298fd50a660c04027806100ea03840318093006e069403d8117187630fc59491e3186901ee7ea8c7515ee01ea03ac0370a45019626f805508f1004e134801b007a016426e899f17e603d40a380e108190036010806500c6248c013891f0e060284006848524da246423d89090716032c191839d01ee300c00987a480cb008449180270e06233c050891907f62422023c01b123d0086005844f00362492005c00b089e01d2005c00b03ba07ac227815f040a040c2c18561030a1dd402d8a628017113c005810303ae077c1fc8775104625f4531805b009e018c0398217147a40c418f809b173d002e22788b70042106c242800b03d6113c1fc80470872112c3ba8a0912de0e44411804f1d81011e08181eb03020fe4082801f1991008615a844f1a9222da005c067056a040c0f5844f00160614531805b1ced002e24283c1001600840b181030926)) (q (ReplayFast.packedGroup 4 0x4e04d8014801b003404d8013002b0df40124013803a003404d802506f6004c3b8400d800a2a2a000c00109b60092002c015001e001c036801b000a005c52f8697071601c4024800c802f001c20b801b000a008434b80850012242200ac00700da1dc40178078800b003c0138019000a008c20d801e800b00a4065800514be006c014802109263c9400a802b01220e24273863f0bf2106400b402b805200e40014015805200e400a40058052032c00d83a100561254019800507f6085c7778021002a000c0f285dd0085006603680068027121c00d800f124607ac4108a07200625ba002c033005600a400e802d01960fec10b8eef002600640f28004806b003c023401f803600a40118009003d00be0038417003600d2005c319002200b4005802f063e00ec3b1402f801e002c00d8319002200bc52f80391201002e0058076807b02ac4b8816308d6492201dc00f00361d8437e80398836002201bc057000d00d600487028007000c01a40338006151a008c011017100c600180b4805f000c035402d800628b2015c0030075000600180008053000c041401d80060072013c0031465008e0018740803f000c37c4019800623e200bc00311f9005600188c08027000c4a74011807a001a007c067000d0026010810303d64124496863f08ce) (ReplayFast.packedGroup 2 0x38037000200dc007800900060034002801b00be01dc042805b05a201a4005849700fe004404383c1020600f40318b9e801b000c0078030801300a4001c019000a0034001801b000e105c00489188007003400d809b000e105c009802506f607c4004800305a6006c00384170012000c01a83c10379))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27924 : (runProg 6 (evenMask 217) (s27924,get4 s27924 0) p27924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76) u84 84)
  have u100 := (R (R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76) u84 84)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u36 := (R u100 Z1818 100)
  have u119 := (R (R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5029,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1609,(R (R Z5740 u56 56) u120 120),Z1609,Z1609⟩,⟨Z2632,(R Z7353 u28 28),Z2632,Z2632⟩,Z3805⟩,⟨⟨Z621,(R Z5273 u117 117),Z621,Z621⟩,⟨Z1871,(R Z5833 u117 117),Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u122 122),Z7503,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u20 Z919 20),(R Z5474 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u74 Z2171 74),(R Z6901 u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3328,(R Z7702 u88 88),Z3328,Z3328⟩,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨Z1341,Z5598,Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R (R Z7191 u80 80) u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3615,(R Z7825 u104 104),Z3615,Z3615⟩,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5048 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z1674 1),(R Z5764 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2694,(R Z7408 u80 80),Z2694,Z2694⟩,Z3862⟩,⟨⟨Z667,Z5292,Z667,Z667⟩,⟨Z1936,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1936,Z1936⟩,⟨(R u121 Z3059 121),Z7561,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4579 u56 56) u120 120)⟩,⟨⟨Z1044,Z5497,Z1044,Z1044⟩,⟨Z2248,(R Z6925 u70 70),Z2248,Z2248⟩,⟨Z3424,(R Z7735 u28 28),Z3424,Z3424⟩,(R Z4833 u76 76)⟩,⟨⟨Z1387,(R Z5619 u107 107),Z1387,Z1387⟩,⟨Z2454,Z7224,Z2454,Z2454⟩,⟨Z3663,(R Z7852 u119 119),Z3663,Z3663⟩,Z4960⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5226 u107 107),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1732,(R (R Z5786 u56 56) u120 120),Z1732,Z1732⟩,⟨(R u62 Z2789 62),(R (R (R Z7439 u80 80) u88 88) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3884⟩,⟨⟨Z764,Z5421,Z764,Z764⟩,⟨(R u7 Z1996 7),(R Z6292 u119 119),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u122 122),Z7598,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4734 u76 76)⟩,⟨⟨Z1102,(R Z5538 u117 117),Z1102,Z1102⟩,⟨(R Z2318 u61 61),(R Z6973 u70 70),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3456,(R (R Z7753 u28 28) u119 119),Z3456,Z3456⟩,(R Z4863 u76 76)⟩,⟨⟨(R Z1469 u61 61),(R (R Z5644 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z7256 u28 28) u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719,Z4981⟩⟩,⟨⟨⟨Z514,(R (R Z5244 u56 56) u120 120),Z514,Z514⟩,⟨(R Z1787 u36 36),(R Z5809 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2940 57),(R Z7459 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4099⟩,⟨⟨(R u65 Z849 65),(R (R Z5440 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),(R Z6509 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),(R Z7648 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4773 u76 76)⟩,⟨⟨Z1235,Z5559,Z1235,Z1235⟩,⟨(R u62 Z2358 62),(R (R (R Z7000 u28 28) u70 70) u119 119),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3575,Z7774,Z3575,Z3575⟩,(R Z4883 u76 76)⟩,⟨⟨(R u62 Z1520 62),(R (R Z5721 u107 107) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2582,(R Z7285 u104 104),Z2582,Z2582⟩,Z3760,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5033 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2655,Z7379,Z2655,Z2655⟩,Z3823⟩,⟨⟨Z635,(R Z5278 u107 107),Z635,Z635⟩,⟨Z1902,(R Z5843 u117 117),Z1902,Z1902⟩,⟨Z3018,(R Z7513 u88 88),Z3018,Z3018⟩,Z4443⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z5478 u56 56) u107 107) u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2194,(R (R Z6906 u70 70) u88 88),Z2194,Z2194⟩,⟨Z3341,(R Z7714 u88 88),Z3341,Z3341⟩,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R Z1364 u28 28),(R Z5604 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2404 63),(R Z7198 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3619,Z7830,Z3619,Z3619⟩,Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5208,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1695 65),Z5769,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7414 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3868⟩,⟨⟨(R Z677 u10 10),Z5296,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6068 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7579 u88 88),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4623⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5510,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2255,(R (R (R Z6935 u70 70) u80 80) u88 88),Z2255,Z2255⟩,⟨Z3434,(R Z7739 u28 28),Z3434,Z3434⟩,(R Z4849 u76 76)⟩,⟨⟨Z1391,Z5625,Z1391,Z1391⟩,⟨Z2463,(R Z7240 u88 88),Z2463,Z2463⟩,Z3690,Z4966⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5230,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1739 100),(R (R Z5792 u107 107) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2816 126),(R (R Z7444 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3999 u76 76)⟩,⟨⟨Z774,Z5425,Z774,Z774⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6316 u80 80),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7603,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4740 u76 76)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),Z5543,(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨Z2325,(R (R Z6981 u70 70) u119 119),Z2325,Z2325⟩,⟨Z3472,(R (R Z7758 u28 28) u119 119),Z3472,Z3472⟩,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R Z1473 u61 61),(R (R Z5650 u56 56) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2518 57),Z7261,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737,Z4985⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5260,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u100 Z1794 100),Z5817,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2947 57),(R Z7472 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4209⟩,⟨⟨(R u65 Z856 65),Z5457,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2128 121),(R Z6557 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7655 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4777 u76 76)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5563 u56 56) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u62 Z2365 62),(R Z7007 u70 70),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3591,(R Z7787 u104 104),Z3591,Z3591⟩,(R Z4889 u76 76)⟩,⟨⟨(R u63 Z1557 63),Z5726,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2593,(R Z7292 u119 119),Z2593,Z2593⟩,Z3775,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5038 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5755 u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2663,(R Z7390 u104 104),Z2663,Z2663⟩,Z3835⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5848 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3022 57),(R Z7529 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4461⟩,⟨⟨(R u20 Z971 20),Z5486,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2207,(R Z6911 u70 70),Z2207,Z2207⟩,⟨Z3376,(R (R Z7724 u88 88) u104 104),Z3376,Z3376⟩,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z1372,Z5609,Z1372,Z1372⟩,⟨(R u63 Z2415 63),Z7206,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3635,Z7838,Z3635,Z3635⟩,(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5214,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u65 Z1703 65),(R Z5775 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2740 u61 61),(R Z7421 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3876⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1976 u70 70) u104 104),Z6244,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z3103,(R Z7590 u28 28),Z3103,Z3103⟩,(R (R Z4639 u56 56) u120 120)⟩,⟨⟨Z1077,Z5514,Z1077,Z1077⟩,⟨Z2280,(R (R Z6949 u28 28) u70 70),Z2280,Z2280⟩,⟨Z3443,(R (R Z7743 u28 28) u104 104),Z3443,Z3443⟩,(R Z4853 u76 76)⟩,⟨⟨(R u90 Z1424 90),Z5630,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2480 u64 64),(R Z7245 u88 88),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3707,Z4971⟩⟩,⟨⟨⟨(R (R u74 (R Z488 u66 66) 74) u76 76),Z5236,(R (R u74 (R Z488 u66 66) 74) u76 76),(R (R u74 (R Z488 u66 66) 74) u76 76)⟩,⟨Z1744,(R (R Z5798 u107 107) u117 117),Z1744,Z1744⟩,⟨(R u63 Z2839 63),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4063⟩,⟨⟨Z811,Z5429,Z811,Z811⟩,⟨(R u57 Z2086 57),(R Z6344 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3192 62),(R Z7625 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4744 u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z5547 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2344,(R (R Z6990 u70 70) u88 88),Z2344,Z2344⟩,⟨Z3521,(R (R (R Z7762 u28 28) u104 104) u119 119),Z3521,Z3521⟩,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R Z1496 u94 94),Z5711,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2547 121),(R Z7267 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3742,Z4989⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5264 u117 117),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u100 Z1852 100),Z5821,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2956 121),(R Z7483 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4221⟩,⟨⟨(R u20 Z877 20),Z5462,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2147,(R Z6584 u104 104),Z2147,Z2147⟩,⟨(R u126 Z3303 126),(R (R Z7693 u28 28) u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R Z4781 u56 56) u76 76) u120 120)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5569 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z7024 u70 70),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3596,Z7792,Z3596,Z3596⟩,(R (R (R Z4895 u56 56) u76 76) u120 120)⟩,⟨⟨(R u63 Z1572 63),Z5730,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2608 u122 122),(R Z7299 u80 80),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3782,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5043 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z1663 1),(R Z5759 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R (R Z7400 u80 80) u88 88),Z2668,Z2668⟩,Z3858⟩,⟨⟨Z654,Z5287,Z654,Z654⟩,⟨Z1927,(R Z5858 u117 117),Z1927,Z1927⟩,⟨(R u57 Z3033 57),Z7535,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4541 u56 56) u120 120)⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z5491 u56 56) u120 120),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z2242,(R Z6915 u70 70),Z2242,Z2242⟩,⟨Z3385,(R Z7730 u88 88),Z3385,Z3385⟩,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z1376,(R (R Z5614 u56 56) u120 120),Z1376,Z1376⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7217 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3647,(R (R Z7845 u104 104) u119 119),Z3647,Z3647⟩,Z4955⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5220,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1718,(R (R Z5780 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2772,(R (R Z7435 u80 80) u88 88),Z2772,Z2772⟩,Z3880⟩,⟨⟨(R u7 Z716 7),(R Z5308 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1987 7),Z6268,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3115,(R Z7594 u28 28),Z3115,Z3115⟩,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z1088,(R (R Z5518 u56 56) u120 120),Z1088,Z1088⟩,⟨Z2295,(R Z6956 u70 70),Z2295,Z2295⟩,⟨Z3451,(R (R Z7749 u28 28) u104 104),Z3451,Z3451⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z1447,(R (R Z5635 u56 56) u120 120),Z1447,Z1447⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z7252 u28 28) u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3713,(R Z4975 u117 117)⟩⟩,⟨⟨⟨Z500,Z5240,Z500,Z500⟩,⟨(R u100 Z1752 100),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2848 u56 56),(R (R (R Z7452 u28 28) u80 80) u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4081⟩,⟨⟨(R u65 Z840 65),Z5436,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2095 57),Z6460,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),(R Z7631 u119 119),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4748 u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z1145 7),(R Z5552 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2348,(R (R (R Z6996 u28 28) u70 70) u104 104),Z2348,Z2348⟩,⟨Z3531,(R Z7766 u28 28),Z3531,Z3531⟩,(R Z4877 u76 76)⟩,⟨⟨(R u62 Z1509 62),Z5715,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2572,Z7276,Z2572,Z2572⟩,Z3756,Z5005⟩⟩,⟨⟨⟨(R (R (R Z572 u4 4) u10 10) u28 28),Z5269,(R (R (R Z572 u4 4) u10 10) u28 28),(R (R (R Z572 u4 4) u10 10) u28 28)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z5826,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u121 Z2960 121),(R Z7491 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4339⟩,⟨⟨(R u90 Z899 90),Z5468,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2161 u10 10),(R Z6684 u104 104),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3319,(R Z7698 u88 88),Z3319,Z3319⟩,(R Z4803 u76 76)⟩,⟨⟨(R u90 (R u74 Z1317 74) 90),(R Z5577 u117 117),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u126 Z2386 126),(R Z7178 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3610,(R Z7818 u104 104),Z3610,Z3610⟩,(R (R (R Z4901 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5735 u56 56) u120 120),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2613,(R Z7305 u80 80),Z2613,Z2613⟩,Z3787,(R Z5024 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5030,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1614,Z5741,Z1614,Z1614⟩,⟨Z2635,(R Z7356 u28 28),Z2635,Z2635⟩,Z3806⟩,⟨⟨Z625,(R (R Z5274 u56 56) u120 120),Z625,Z625⟩,⟨Z1879,(R (R Z5835 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7507 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4429⟩,⟨⟨(R u20 Z926 20),(R Z5475 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u74 Z2175 74),(R (R Z6902 u70 70) u80 80),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3333,(R Z7703 u88 88),Z3333,Z3333⟩,(R (R (R Z4810 u56 56) u76 76) u120 120)⟩,⟨⟨Z1358,(R Z5599 u107 107),Z1358,Z1358⟩,⟨(R u126 Z2394 126),(R (R Z7192 u28 28) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3616,Z7827,Z3616,Z3616⟩,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1689 65),(R (R Z5765 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u100 Z2695 100),(R Z7409 u80 80),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3863⟩,⟨⟨(R Z673 u10 10),Z5293,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1937,(R (R Z6044 u70 70) u80 80),Z1937,Z1937⟩,⟨(R (R Z3069 u107 107) u127 127),Z7562,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4595 u107 107)⟩,⟨⟨Z1046,(R (R Z5500 u56 56) u120 120),Z1046,Z1046⟩,⟨Z2249,(R Z6926 u70 70),Z2249,Z2249⟩,⟨Z3425,(R (R Z7736 u28 28) u104 104),Z3425,Z3425⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z1388,(R (R Z5621 u107 107) u117 117),Z1388,Z1388⟩,⟨Z2458,Z7225,Z2458,Z2458⟩,Z3665,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z5227,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1734 u36 36),(R Z5789 u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u62 Z2790 62),(R (R Z7441 u80 80) u88 88),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3885⟩,⟨⟨Z765,(R Z5422 u107 107),Z765,Z765⟩,⟨(R u7 Z1997 7),(R Z6304 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u122 122),(R Z7600 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4736 u76 76)⟩,⟨⟨Z1109,(R (R Z5539 u56 56) u120 120),Z1109,Z1109⟩,⟨(R Z2319 u61 61),(R Z6976 u70 70),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3458,(R (R Z7754 u28 28) u104 104),Z3458,Z3458⟩,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R Z1470 u61 61),Z5645,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 Z2512 57),Z7257,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722,(R Z4982 u107 107)⟩⟩,⟨⟨⟨Z515,Z5245,Z515,Z515⟩,⟨(R Z1788 u36 36),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2941 57),(R Z7466 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z851 65),Z5441,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),(R Z6512 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7650 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,(R Z4774 u76 76)⟩,⟨⟨(R u57 Z1248 57),Z5560,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2360 62),(R Z7001 u70 70),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3577,Z7778,Z3577,Z3577⟩,(R Z4884 u76 76)⟩,⟨⟨(R Z1521 u26 26),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2584,(R (R Z7286 u104 104) u119 119),Z2584,Z2584⟩,Z3762,(R Z5012 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5034,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1639,(R Z5748 u117 117),Z1639,Z1639⟩,⟨(R Z2660 u119 119),Z7381,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3825⟩,⟨⟨Z644,(R Z5279 u107 107),Z644,Z644⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5844 u56 56) u120 120),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7517 u88 88) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4447⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5479 u107 107),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2196,(R (R Z6907 u28 28) u70 70),Z2196,Z2196⟩,⟨Z3372,(R Z7715 u88 88),Z3372,Z3372⟩,(R Z4818 u76 76)⟩,⟨⟨(R Z1365 u28 28),(R (R Z5605 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2407 63),(R Z7199 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3620,(R Z7831 u119 119),Z3620,Z3620⟩,Z4931⟩⟩,⟨⟨⟨Z267,Z5209,Z267,Z267⟩,⟨(R u65 Z1698 65),(R Z5770 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2723,(R (R Z7418 u80 80) u104 104),Z2723,Z2723⟩,Z3873⟩,⟨⟨(R Z678 u10 10),Z5298,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6092 u70 70),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7583 u88 88) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4627⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5511,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2258,(R (R (R Z6936 u28 28) u70 70) u80 80),Z2258,Z2258⟩,⟨Z3437,(R (R Z7740 u28 28) u119 119),Z3437,Z3437⟩,(R (R Z4850 u76 76) u107 107)⟩,⟨⟨Z1392,Z5626,Z1392,Z1392⟩,⟨Z2472,(R Z7241 u88 88),Z2472,Z2472⟩,Z3691,Z4968⟩⟩,⟨⟨⟨(R u90 (R u74 Z472 74) 90),(R Z5231 u117 117),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u100 Z1740 100),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 Z2818 126),(R (R Z7445 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4023 u76 76)⟩,⟨⟨Z777,Z5426,Z777,Z777⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R Z6328 u80 80),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7615,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4741 u76 76)⟩,⟨⟨(R (R Z1127 u70 70) u94 94),Z5544,(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2334,(R (R (R Z6982 u28 28) u70 70) u88 88),Z2334,Z2334⟩,⟨Z3505,(R (R Z7759 u28 28) u104 104),Z3505,Z3505⟩,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z1485,(R Z5708 u107 107),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z7262,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738,Z4986⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z5261,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5818,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7477 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4211⟩,⟨⟨Z859,Z5458,Z859,Z859⟩,⟨(R Z2131 u107 107),(R Z6564 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7688 u28 28) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4778 u76 76)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5564,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2367 62),(R Z7016 u70 70),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3593,(R Z7788 u104 104),Z3593,Z3593⟩,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R u63 Z1560 63),Z5727,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2599,(R Z7293 u80 80),Z2599,Z2599⟩,Z3776,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5039 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z5756 u107 107),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R Z2664 u119 119),Z7393,(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3837⟩,⟨⟨(R Z650 u69 69),(R Z5283 u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5850 u56 56) u120 120),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7531,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4463⟩,⟨⟨(R u20 Z974 20),Z5488,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2210,(R (R Z6912 u70 70) u104 104),Z2210,Z2210⟩,⟨Z3380,(R (R Z7725 u88 88) u104 104),Z3380,Z3380⟩,(R (R (R Z4823 u56 56) u76 76) u120 120)⟩,⟨⟨Z1373,Z5610,Z1373,Z1373⟩,⟨(R u63 Z2418 63),(R Z7210 u104 104),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3642,(R Z7841 u119 119),Z3642,Z3642⟩,Z4935⟩⟩,⟨⟨⟨(R Z271 u8 8),Z5215,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u65 Z1704 65),(R (R Z5776 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2741 u61 61),(R (R Z7422 u80 80) u119 119),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3877⟩,⟨⟨(R u7 Z710 7),(R Z5303 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1981 7),Z6248,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3104,(R Z7591 u28 28),Z3104,Z3104⟩,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z1079,Z5515,Z1079,Z1079⟩,⟨(R u100 Z2282 100),(R Z6950 u70 70),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3445,(R Z7745 u28 28),Z3445,Z3445⟩,(R (R Z4855 u76 76) u117 117)⟩,⟨⟨Z1427,Z5632,Z1427,Z1427⟩,⟨(R Z2501 u104 104),(R Z7246 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3708,Z4972⟩⟩,⟨⟨⟨Z493,Z5237,Z493,Z493⟩,⟨Z1746,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1746,Z1746⟩,⟨(R u63 Z2840 63),(R (R Z7449 u28 28) u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4071⟩,⟨⟨(R u1 Z817 1),Z5432,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2089 57),Z6368,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3193 62),Z7627,(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2345,(R (R Z6992 u28 28) u70 70),Z2345,Z2345⟩,⟨Z3522,(R Z7763 u28 28),Z3522,Z3522⟩,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120)⟩,⟨⟨(R Z1497 u94 94),Z5712,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2548 121),Z7270,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3743,Z5002⟩⟩,⟨⟨⟨Z553,(R (R Z5265 u56 56) u120 120),Z553,Z553⟩,⟨(R u100 (R u68 Z1853 68) 100),Z5823,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u121 Z2957 121),(R Z7484 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4227⟩,⟨⟨(R u20 Z880 20),Z5465,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z2157,Z6596,Z2157,Z2157⟩,⟨(R u126 Z3306 126),(R (R Z7695 u28 28) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4782 u76 76)⟩,⟨⟨(R u121 Z1277 121),Z5570,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),(R (R Z7026 u70 70) u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3598,Z7799,Z3598,Z3598⟩,(R Z4896 u76 76)⟩,⟨⟨Z1574,Z5732,Z1574,Z1574⟩,⟨(R Z2610 u122 122),(R Z7301 u80 80),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3783,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5044 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z1666 1),Z5761,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2670 20),(R Z7402 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3859⟩,⟨⟨Z655,(R Z5288 u117 117),Z655,Z655⟩,⟨Z1928,(R (R Z5860 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u57 Z3034 57),Z7537,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4543 u56 56) u120 120)⟩,⟨⟨Z1023,Z5492,Z1023,Z1023⟩,⟨Z2243,(R Z6920 u70 70),Z2243,Z2243⟩,⟨Z3386,(R (R Z7732 u88 88) u119 119),Z3386,Z3386⟩,(R Z4830 u76 76)⟩,⟨⟨Z1378,Z5615,Z1378,Z1378⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z7218,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3649,(R Z7846 u104 104),Z3649,Z3649⟩,Z4956⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5222,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1720,Z5781,Z1720,Z1720⟩,⟨(R u62 Z2777 62),(R (R Z7436 u80 80) u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3881⟩,⟨⟨(R u7 Z719 7),(R (R Z5310 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1990 7),Z6272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3116,(R Z7595 u28 28),Z3116,Z3116⟩,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z1098,Z5519,Z1098,Z1098⟩,⟨Z2302,(R Z6957 u70 70),Z2302,Z2302⟩,⟨Z3452,(R Z7750 u28 28),Z3452,Z3452⟩,(R Z4860 u76 76)⟩,⟨⟨Z1449,Z5638,Z1449,Z1449⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7253 u28 28),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3715,(R (R Z4976 u56 56) u120 120)⟩⟩,⟨⟨⟨Z503,Z5241,Z503,Z503⟩,⟨Z1755,(R Z5805 u107 107),Z1755,Z1755⟩,⟨(R u57 Z2935 57),(R (R Z7456 u80 80) u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4083⟩,⟨⟨(R u65 Z843 65),Z5437,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2097 57),Z6472,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3198 126),(R (R Z7633 u28 28) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u7 Z1148 7),(R Z5553 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2351 62),(R (R Z6997 u28 28) u70 70),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3534,(R (R Z7767 u28 28) u119 119),Z3534,Z3534⟩,(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R u62 Z1510 62),(R Z5717 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2576,(R Z7278 u104 104),Z2576,Z2576⟩,Z3757,Z5006⟩⟩,⟨⟨⟨Z599,Z5270,Z599,Z599⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z5828 u117 117),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u121 Z2961 121),Z7492,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4359 u56 56) u120 120)⟩,⟨⟨(R u90 Z908 90),(R Z5469 u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2162 u10 10),Z6696,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3321,(R Z7699 u88 88),Z3321,Z3321⟩,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5578 u56 56) u120 120),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u126 Z2388 126),(R Z7183 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3611,Z7819,Z3611,Z3611⟩,Z4922⟩,⟨⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5736,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2619,(R Z7322 u28 28),Z2619,Z2619⟩,Z3789,(R (R Z5025 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5031,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5743 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2637,(R Z7359 u28 28),Z2637,Z2637⟩,Z3808⟩,⟨⟨Z631,Z5275,Z631,Z631⟩,⟨Z1893,(R (R Z5840 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7510,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4435 u107 107)⟩,⟨⟨Z943,(R Z5476 u107 107),Z943,Z943⟩,⟨(R u74 Z2180 74),(R Z6903 u70 70),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3337,(R Z7708 u88 88),Z3337,Z3337⟩,(R Z4811 u76 76)⟩,⟨⟨(R Z1362 u28 28),Z5600,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R Z7195 u80 80),Z2401,Z2401⟩,⟨Z3617,Z7828,Z3617,Z3617⟩,(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1692 65),Z5766,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u100 Z2700 100),(R (R Z7412 u80 80) u88 88),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3864⟩,⟨⟨(R Z675 u10 10),(R Z5294 u117 117),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1942,(R Z6056 u70 70),Z1942,Z1942⟩,⟨Z3071,(R Z7568 u28 28),Z3071,Z3071⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z1054,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1054,Z1054⟩,⟨Z2252,(R Z6929 u70 70),Z2252,Z2252⟩,⟨Z3427,(R Z7737 u28 28),Z3427,Z3427⟩,(R (R (R Z4835 u56 56) u76 76) u120 120)⟩,⟨⟨Z1389,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1389,Z1389⟩,⟨Z2459,(R (R Z7238 u28 28) u88 88),Z2459,Z2459⟩,Z3670,(R (R Z4963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5228,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1735 u36 36),(R Z5790 u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 Z2792 62),(R (R Z7442 u80 80) u88 88),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3886⟩,⟨⟨Z770,Z5423,Z770,Z770⟩,⟨(R (R Z2052 u8 8) u36 36),(R (R Z6305 u80 80) u88 88),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z3121 u122 122),Z7601,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4737 u76 76)⟩,⟨⟨(R (R (R Z1123 u70 70) u88 88) u94 94),Z5540,(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R (R Z1123 u70 70) u88 88) u94 94)⟩,⟨(R Z2320 u61 61),(R Z6979 u70 70),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3469,(R Z7755 u28 28),Z3469,Z3469⟩,(R (R (R Z4865 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1471 u61 61),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u57 Z2515 57),Z7258,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3733,Z4983⟩⟩,⟨⟨⟨Z518,Z5258,Z518,Z518⟩,⟨(R Z1790 u36 36),(R (R Z5812 u107 107) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2945 57),(R (R Z7469 u80 80) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),Z5454,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),(R Z6524 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3231 63),Z7652,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u57 Z1254 57),Z5561,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2362 62),(R Z7003 u70 70),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3579,Z7779,Z3579,Z3579⟩,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨Z1553,(R Z5723 u107 107),Z1553,Z1553⟩,⟨Z2585,Z7287,Z2585,Z2585⟩,Z3763,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R Z5750 u56 56) u120 120),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R Z2661 u119 119),Z7384,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3830⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5280 u107 107),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5845,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),(R Z7520 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4455 u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5482,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2198,(R Z6908 u70 70),Z2198,Z2198⟩,⟨Z3373,(R Z7719 u88 88),Z3373,Z3373⟩,(R Z4819 u76 76)⟩,⟨⟨(R Z1366 u28 28),Z5606,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 Z2409 63),(R Z7200 u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3632,(R Z7833 u104 104),Z3632,Z3632⟩,Z4932⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5211,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u65 Z1700 65),(R (R Z5771 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2732,(R Z7419 u80 80),Z2732,Z2732⟩,Z3874⟩,⟨⟨(R u74 Z685 74),(R Z5299 u117 117),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R Z1974 u70 70) u104 104),Z6209,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7588 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4635 u117 117)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5512 u107 107),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2261,(R (R Z6944 u70 70) u80 80),Z2261,Z2261⟩,⟨Z3439,(R Z7741 u28 28),Z3439,Z3439⟩,(R Z4851 u76 76)⟩,⟨⟨Z1393,(R Z5628 u117 117),Z1393,Z1393⟩,⟨(R Z2475 u64 64),(R (R Z7243 u88 88) u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3696,Z4969⟩⟩,⟨⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z5232 u56 56) u120 120),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u100 Z1741 100),(R Z5794 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7446 u28 28) u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R (R Z4037 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z780 u8 8),(R Z5427 u117 117),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z6333 u80 80),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R u62 Z3189 62),(R Z7623 u104 104),(R u62 Z3189 62),(R u62 Z3189 62)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u94 94),Z5545,(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R (R Z1128 u70 70) u88 88) u94 94)⟩,⟨Z2336,(R (R Z6983 u70 70) u88 88),Z2336,Z2336⟩,⟨Z3515,(R (R Z7760 u28 28) u104 104),Z3515,Z3515⟩,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1487,Z5709,Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z7263,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5262,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u100 Z1846 100),(R Z5819 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2954 121),(R (R Z7480 u80 80) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4215⟩,⟨⟨Z864,(R Z5460 u117 117),Z864,Z864⟩,⟨Z2136,(R (R Z6568 u28 28) u119 119),Z2136,Z2136⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7689 u28 28) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R Z4779 u76 76)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z5566,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2368 62),(R (R Z7017 u70 70) u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3594,(R Z7789 u104 104),Z3594,Z3594⟩,(R (R (R Z4891 u56 56) u76 76) u120 120)⟩,⟨⟨(R u63 Z1566 63),(R Z5728 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2605,(R Z7294 u80 80),Z2605,Z2605⟩,Z3778,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z5040,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R Z5757 u107 107) u117 117),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R Z2665 u119 119),(R Z7394 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3841⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5285,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1924,(R (R Z5854 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7532,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4523⟩,⟨⟨(R u20 Z977 20),Z5489,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2212,(R Z6913 u70 70),Z2212,Z2212⟩,⟨Z3382,(R Z7727 u88 88),Z3382,Z3382⟩,(R Z4824 u76 76)⟩,⟨⟨Z1374,Z5611,Z1374,Z1374⟩,⟨Z2423,Z7211,Z2423,Z2423⟩,⟨Z3644,(R Z7843 u104 104),Z3644,Z3644⟩,Z4952⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z5216,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1706,Z5777,Z1706,Z1706⟩,⟨(R Z2744 u61 61),(R (R Z7423 u80 80) u88 88),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3878⟩,⟨⟨(R u7 Z713 7),(R (R Z5304 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1984 7),(R Z6252 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3106,(R (R Z7592 u28 28) u104 104),Z3106,Z3106⟩,Z4665⟩,⟨⟨Z1082,Z5516,Z1082,Z1082⟩,⟨(R u100 Z2285 100),(R Z6953 u70 70),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3446,(R Z7746 u28 28),Z3446,Z3446⟩,(R (R (R Z4856 u56 56) u76 76) u120 120)⟩,⟨⟨(R u90 Z1433 90),Z5633,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7248 u28 28),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3710,Z4973⟩⟩,⟨⟨⟨Z496,(R Z5238 u107 107),Z496,Z496⟩,⟨(R u100 Z1749 100),(R Z5800 u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u63 Z2842 63),(R (R Z7450 u28 28) u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4077⟩,⟨⟨(R u1 Z819 1),Z5433,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u57 Z2091 57),Z6416,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7628,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u7 Z1139 7),Z5549,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2346,(R (R Z6993 u28 28) u70 70),Z2346,Z2346⟩,⟨Z3525,(R Z7764 u28 28),Z3525,Z3525⟩,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R Z1498 u94 94),(R Z5713 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2556 u117 117),(R Z7273 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3752,(R Z5003 u107 107)⟩⟩,⟨⟨⟨(R (R Z569 u10 10) u28 28),Z5266,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z5824 u117 117),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u121 Z2958 121),(R Z7486 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4241 u56 56) u120 120)⟩,⟨⟨(R u90 Z895 90),Z5466,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z2159 u10 10),(R Z6600 u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R (R Z7696 u28 28) u88 88) u119 119),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4799 u76 76)⟩,⟨⟨(R u121 Z1279 121),(R (R Z5574 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2382 126),(R (R Z7029 u70 70) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3601,Z7812,Z3601,Z3601⟩,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120)⟩,⟨⟨Z1580,Z5733,Z1580,Z1580⟩,⟨(R Z2611 u122 122),(R (R Z7302 u80 80) u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3784,(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1668 1),Z5762,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u20 Z2675 20),(R Z7405 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3860⟩,⟨⟨Z656,(R (R Z5289 u56 56) u120 120),Z656,Z656⟩,⟨Z1929,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1929,Z1929⟩,⟨(R u121 Z3046 121),(R Z7557 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4573 u117 117)⟩,⟨⟨Z1032,(R Z5495 u117 117),Z1032,Z1032⟩,⟨Z2245,(R (R Z6922 u28 28) u70 70),Z2245,Z2245⟩,⟨Z3388,(R Z7733 u28 28),Z3388,Z3388⟩,(R Z4831 u76 76)⟩,⟨⟨Z1381,(R Z5617 u107 107),Z1381,Z1381⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z7222 u104 104),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3651,Z7849,Z3651,Z3651⟩,Z4958⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z5224,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1729,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1729,Z1729⟩,⟨(R u62 Z2780 62),(R (R Z7437 u80 80) u88 88),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3882⟩,⟨⟨(R u7 Z720 7),Z5418,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1992 7),(R Z6276 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,(R (R Z7596 u28 28) u119 119),Z3117,Z3117⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨Z1100,Z5534,Z1100,Z1100⟩,⟨Z2310,(R (R Z6961 u28 28) u70 70),Z2310,Z2310⟩,⟨Z3454,(R Z7751 u28 28),Z3454,Z3454⟩,(R Z4861 u76 76)⟩,⟨⟨Z1450,(R Z5639 u117 117),Z1450,Z1450⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z7254 u28 28),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3716,Z4977⟩⟩,⟨⟨⟨Z509,Z5242,Z509,Z509⟩,⟨(R Z1763 u66 66),(R (R Z5807 u107 107) u117 117),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u57 Z2936 57),(R Z7457 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4091⟩,⟨⟨(R u65 Z845 65),Z5438,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2100 57),Z6484,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3201 126),(R Z7634 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4770 u76 76)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2354 62),(R (R Z6998 u28 28) u70 70),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3572,(R (R Z7768 u28 28) u119 119),Z3572,Z3572⟩,(R (R (R Z4880 u56 56) u76 76) u120 120)⟩,⟨⟨(R u62 Z1515 62),(R Z5718 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2579,(R Z7283 u104 104),Z2579,Z2579⟩,Z3758,(R Z5008 u117 117)⟩⟩,⟨⟨⟨Z609,Z5271,Z609,Z609⟩,⟨(R u100 (R u68 Z1864 68) 100),(R (R Z5829 u56 56) u120 120),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u121 Z2962 121),(R Z7496 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4391⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5470 u56 56) u120 120),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u74 Z2166 74),(R Z6705 u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3326,(R (R Z7700 u88 88) u104 104),Z3326,Z3326⟩,(R Z4806 u76 76)⟩,⟨⟨(R u90 (R u74 Z1328 74) 90),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u126 Z2390 126),Z7186,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,(R Z7822 u119 119),Z3613,Z3613⟩,Z4923⟩,⟨⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5738,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2620,(R Z7344 u88 88),Z2620,Z2620⟩,Z3801,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5032 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5744 u56 56) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2643,(R Z7360 u28 28),Z2643,Z2643⟩,Z3809⟩,⟨⟨Z632,(R Z5277 u107 107),Z632,Z632⟩,⟨Z1894,Z5841,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7512 u28 28) u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4439⟩,⟨⟨Z958,(R (R Z5477 u107 107) u117 117),Z958,Z958⟩,⟨(R Z2183 u122 122),(R Z6904 u70 70),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3339,(R (R Z7713 u88 88) u104 104),Z3339,Z3339⟩,(R Z4813 u76 76)⟩,⟨⟨(R Z1363 u28 28),Z5601,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R (R Z7197 u80 80) u104 104),Z2402,Z2402⟩,⟨Z3618,(R Z7829 u119 119),Z3618,Z3618⟩,Z4929⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5054 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1694 65),Z5768,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u100 Z2706 100),(R (R Z7413 u28 28) u80 80),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3866⟩,⟨⟨Z676,(R (R Z5295 u56 56) u120 120),Z676,Z676⟩,⟨(R Z1971 u104 104),(R (R Z6060 u70 70) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3092 u64 64),(R (R Z7578 u28 28) u88 88),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5506 u56 56) u120 120),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2254,(R (R Z6931 u70 70) u119 119),Z2254,Z2254⟩,⟨Z3430,(R Z7738 u28 28),Z3430,Z3430⟩,(R Z4836 u76 76)⟩,⟨⟨Z1390,(R Z5623 u107 107),Z1390,Z1390⟩,⟨Z2461,(R Z7239 u88 88),Z2461,Z2461⟩,Z3689,Z4964⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5229,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1736 u36 36),(R Z5791 u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2815 126),(R (R (R Z7443 u80 80) u88 88) u119 119),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3983 u76 76)⟩,⟨⟨Z771,Z5424,Z771,Z771⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R Z6308 u80 80) u88 88),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R Z3123 u122 122),Z7602,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4738 u76 76)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z5542 u107 107),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2321 u61 61),(R Z6980 u70 70),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3471,(R Z7757 u28 28),Z3471,Z3471⟩,(R Z4866 u76 76)⟩,⟨⟨(R Z1472 u61 61),(R Z5648 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2516 57),(R Z7260 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3735,Z4984⟩⟩,⟨⟨⟨Z519,(R Z5259 u107 107),Z519,Z519⟩,⟨Z1791,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1791,Z1791⟩,⟨(R u57 Z2946 57),(R Z7470 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4195⟩,⟨⟨(R u65 Z854 65),(R Z5455 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2126 121),(R (R Z6529 u88 88) u119 119),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7653,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4776 u76 76)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z5562 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2364 62),(R Z7005 u70 70),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3589,Z7780,Z3589,Z3589⟩,(R (R (R Z4886 u56 56) u76 76) u120 120)⟩,⟨⟨Z1554,Z5725,Z1554,Z1554⟩,⟨Z2586,Z7290,Z2586,Z2586⟩,Z3764,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5037,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5754 u107 107),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2662 u119 119),(R Z7388 u104 104),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3833⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5281 u107 107) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3021 57),(R Z7522 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5485 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2200,(R Z6909 u70 70),Z2200,Z2200⟩,⟨Z3375,(R (R Z7723 u88 88) u104 104),Z3375,Z3375⟩,(R Z4820 u76 76)⟩,⟨⟨Z1369,(R Z5608 u107 107),Z1369,Z1369⟩,⟨(R u63 Z2413 63),Z7202,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3633,Z7837,Z3633,Z3633⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5212,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z7420 u80 80),Z2735,Z2735⟩,Z3875⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),(R (R Z5300 u56 56) u120 120),(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,⟨(R Z1975 u70 70),(R Z6236 u80 80),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z3102,(R Z7589 u28 28),Z3102,Z3102⟩,(R (R Z4637 u56 56) u120 120)⟩,⟨⟨Z1076,Z5513,Z1076,Z1076⟩,⟨(R u100 Z2279 100),(R Z6946 u70 70),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3441,(R Z7742 u28 28),Z3441,Z3441⟩,(R Z4852 u76 76)⟩,⟨⟨(R u90 Z1421 90),(R (R Z5629 u56 56) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2477 u64 64),(R Z7244 u88 88),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3706,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R u90 (R u74 Z485 74) 90),Z5233,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1743,(R Z5796 u107 107),Z1743,Z1743⟩,⟨(R u63 Z2836 63),(R (R Z7447 u28 28) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z782 u8 8),(R (R Z5428 u56 56) u120 120),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z2083,(R Z6340 u80 80),Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z7624 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4743 u76 76)⟩,⟨⟨(R u7 Z1132 7),Z5546,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2342,(R (R Z6988 u70 70) u88 88),Z2342,Z2342⟩,⟨Z3519,(R (R Z7761 u28 28) u104 104),Z3519,Z3519⟩,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R Z1495 u94 94),Z5710,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2542 121),Z7266,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741,(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z5263,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R (R Z5820 u56 56) u120 120),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u121 Z2955 121),(R (R Z7481 u80 80) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u20 Z868 20),(R (R Z5461 u56 56) u120 120),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z2141,Z6580,Z2141,Z2141⟩,⟨(R u126 Z3302 126),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R u121 Z1274 121),(R Z5568 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2370,(R Z7020 u70 70),Z2370,Z2370⟩,⟨Z3595,Z7791,Z3595,Z3595⟩,(R Z4892 u76 76)⟩,⟨⟨(R u63 Z1571 63),(R (R Z5729 u56 56) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2607 u122 122),(R (R Z7297 u28 28) u80 80),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3780,(R (R Z5018 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1659,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1659,Z1659⟩,⟨Z2666,(R Z7398 u80 80),Z2666,Z2666⟩,Z3854⟩,⟨⟨Z652,Z5286,Z652,Z652⟩,⟨Z1925,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1925,Z1925⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7534 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u20 Z983 20),(R Z5490 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2214,(R Z6914 u70 70),Z2214,Z2214⟩,⟨Z3384,(R Z7728 u88 88),Z3384,Z3384⟩,(R Z4828 u76 76)⟩,⟨⟨Z1375,(R Z5613 u117 117),Z1375,Z1375⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z7212,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3645,(R Z7844 u104 104),Z3645,Z3645⟩,Z4953⟩⟩,⟨⟨⟨Z387,(R (R Z5219 u56 56) u120 120),Z387,Z387⟩,⟨Z1712,(R Z5779 u117 117),Z1712,Z1712⟩,⟨(R Z2745 u61 61),(R (R (R Z7434 u28 28) u80 80) u88 88),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3879⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1986 7),Z6260,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3114,(R Z7593 u28 28),Z3114,Z3114⟩,(R (R Z4681 u56 56) u120 120)⟩,⟨⟨Z1084,(R Z5517 u117 117),Z1084,Z1084⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6954 u70 70) u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3449,(R (R Z7747 u28 28) u119 119),Z3449,Z3449⟩,(R Z4857 u76 76)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z5634 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2503 u80 80),(R Z7251 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3712,Z4974⟩⟩,⟨⟨⟨Z499,Z5239,Z499,Z499⟩,⟨(R u100 Z1750 100),(R (R Z5803 u107 107) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u63 Z2843 63),(R (R Z7451 u28 28) u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4079⟩,⟨⟨(R u1 Z823 1),(R Z5434 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2093 57),(R Z6452 u88 88),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3195 126),Z7630,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z5551 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2347,(R (R Z6995 u28 28) u70 70),Z2347,Z2347⟩,⟨Z3528,(R (R Z7765 u28 28) u119 119),Z3528,Z3528⟩,(R Z4876 u76 76)⟩,⟨⟨(R u62 Z1504 62),(R (R Z5714 u56 56) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2560,Z7274,Z2560,Z2560⟩,Z3754,Z5004⟩⟩,⟨⟨⟨(R (R (R Z570 u4 4) u10 10) u28 28),(R Z5268 u107 107),(R (R (R Z570 u4 4) u10 10) u28 28),(R (R (R Z570 u4 4) u10 10) u28 28)⟩,⟨(R u100 Z1858 100),(R (R Z5825 u56 56) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2959 121),(R (R Z7488 u80 80) u119 119),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z897,Z5467,Z897,Z897⟩,⟨(R Z2160 u10 10),Z6648,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3317,(R Z7697 u88 88),Z3317,Z3317⟩,(R Z4800 u76 76)⟩,⟨⟨(R u121 Z1280 121),Z5575,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2384 126),Z7175,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3603,(R Z7814 u119 119),Z3603,Z3603⟩,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R (R Z1602 u79 79) u127 127),(R Z5734 u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2612 u122 122),(R Z7304 u80 80),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3786,(R Z5023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1672 1),Z5763,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2681 20),(R (R Z7406 u80 80) u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3861⟩,⟨⟨Z660,Z5290,Z660,Z660⟩,⟨Z1931,(R (R Z5866 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z7559 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4575 u117 117)⟩,⟨⟨Z1041,(R (R Z5496 u56 56) u120 120),Z1041,Z1041⟩,⟨Z2246,(R Z6923 u70 70),Z2246,Z2246⟩,⟨Z3390,(R Z7734 u28 28),Z3390,Z3390⟩,(R Z4832 u76 76)⟩,⟨⟨Z1384,(R Z5618 u107 107),Z1384,Z1384⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z7223,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3661,(R Z7851 u119 119),Z3661,Z3661⟩,Z4959⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z5225,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1731,(R Z5784 u117 117),Z1731,Z1731⟩,⟨(R u62 Z2781 62),(R (R Z7438 u80 80) u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3883⟩,⟨⟨(R u7 Z723 7),Z5420,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1993 7),Z6284,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3118 u122 122),Z7597,(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨Z1101,Z5537,Z1101,Z1101⟩,⟨(R Z2316 u61 61),(R Z6962 u70 70),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3455,(R Z7752 u28 28),Z3455,Z3455⟩,(R Z4862 u76 76)⟩,⟨⟨Z1461,(R (R Z5640 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2507,(R Z7255 u28 28),Z2507,Z2507⟩,Z3718,Z4980⟩⟩,⟨⟨⟨Z512,(R Z5243 u117 117),Z512,Z512⟩,⟨Z1765,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z7458 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4097⟩,⟨⟨(R u65 Z847 65),(R Z5439 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2105,(R Z6500 u88 88),Z2105,Z2105⟩,⟨(R u126 Z3202 126),(R Z7641 u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4771 u76 76)⟩,⟨⟨(R u20 Z1193 20),(R Z5557 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2356 62),(R (R Z6999 u28 28) u70 70),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3574,Z7772,Z3574,Z3574⟩,(R Z4881 u76 76)⟩,⟨⟨(R u62 Z1516 62),(R Z5719 u107 107),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2581,(R Z7284 u104 104),Z2581,Z2581⟩,Z3759,(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨Z620,Z5272,Z620,Z620⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u121 Z2963 121),(R Z7501 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4409 u56 56) u120 120)⟩,⟨⟨Z917,Z5471,Z917,Z917⟩,⟨(R u74 Z2169 74),(R Z6712 u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3327,(R Z7701 u88 88),Z3327,Z3327⟩,(R Z4807 u76 76)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5584 u56 56) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),(R Z7189 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3614,(R Z7823 u104 104),Z3614,Z3614⟩,Z4924⟩,⟨⟨Z1606,(R Z5739 u117 117),Z1606,Z1606⟩,⟨Z2623,(R Z7349 u88 88),Z2623,Z2623⟩,Z3803,(R Z5027 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27924 ok27924)
