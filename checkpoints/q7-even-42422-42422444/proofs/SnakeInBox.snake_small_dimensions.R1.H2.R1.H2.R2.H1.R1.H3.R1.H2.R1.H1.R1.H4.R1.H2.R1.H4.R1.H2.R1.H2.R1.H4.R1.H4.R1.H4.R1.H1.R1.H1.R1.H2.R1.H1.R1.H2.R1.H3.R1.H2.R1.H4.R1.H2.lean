import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s24919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682921000) (lf 90117) (lf 90117)) (node (lf 12349489300) (lf 138004682096648) (lf 12349489300) (lf 12349489300)) (node (lf 1810649) (lf 7305604288900155785236) (lf 1810649) (lf 1810649)) (lf 3457353)) (node (node (lf 1812111379) (lf 864791188308705334) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 1130500274902138922) (lf 4765294659) (lf 4765294659)) (node (lf 57731273269289) (lf 828753601236353050) (lf 57731273269289) (lf 57731273269289)) (lf 3441021)) (node (node (lf 6241394701) (lf 1117018059967332410) (lf 6241394701) (lf 6241394701)) (node (lf 99740291233317385788735498) (lf 855766396733407240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 972878685722574886) (lf 7986667575) (lf 7986667575)) (lf 1035953265466703883)) (node (node (lf 57727649128485) (lf 981901273039798348) (lf 57727649128485) (lf 57727649128485)) (node (lf 9076798002144061571222) (lf 5682263784414951669772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522841) (lf 963886874261880856))) (node (node (node (lf 106663500726404) (lf 1035953265466703912) (lf 106663500726404) (lf 106663500726404)) (node (lf 135802102669463) (lf 1130491477466808342) (lf 135802102669463) (lf 135802102669463)) (node (lf 59930430972003) (lf 7969786154746709934100) (lf 59930430972003) (lf 59930430972003)) (lf 3277145)) (node (node (lf 5704458261) (lf 9150449851752004452406) (lf 5704458261) (lf 5704458261)) (node (lf 46734412161093) (lf 1130534360165761072) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742797) (lf 6494001599448057430048) (lf 7315742797) (lf 7315742797)) (lf 126450682494987)) (node (node (lf 1318945) (lf 1035933474257207360) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 87967909806088) (lf 1728595) (lf 1728595)) (node (lf 136905708208312) (lf 101166881767472) (lf 136905708208312) (lf 136905708208312)) (lf 126450682626072)) (node (node (lf 59926672416811) (lf 8486466160781729382484) (lf 59926672416811) (lf 59926672416811)) (node (lf 12691900403601495359512) (lf 6272568601973985820684) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227943) (lf 94561892663336))) (node (node (node (lf 319495) (lf 864785691555921964) (lf 319495) (lf 319495)) (node (lf 11584834534455804051482) (lf 1130500273828397082) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 129757741613220) (lf 6493974572352735019030) (lf 129757741613220) (lf 129757741613220)) (lf 3506533)) (node (node (lf 14362787991) (lf 1116992771199942710) (lf 14362787991) (lf 14362787991)) (node (lf 98530627489893313900199942) (lf 1130522267282505802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973843120) (lf 999887085186564128) (lf 15973843120) (lf 15973843120)) (lf 105557411708939)) (node (node (lf 12013854883) (lf 1026926275271098432) (lf 12013854883) (lf 12013854883)) (node (lf 102762974726246480931749908) (lf 1071947978161569800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986733119) (lf 118759604682840) (lf 7986733119) (lf 7986733119)) (lf 1026920777309929496)) (node (node (lf 1062946280693858444) (lf 1035947768177016922) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12765570287405265141786) (lf 7010501415318493364236) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178801) (lf 1026920777309929512))) (node (node (node (lf 11543879812) (lf 981879282807177260) (lf 11543879812) (lf 11543879812)) (node (lf 12953575607) (lf 1130522264463933472) (lf 12953575607) (lf 12953575607)) (node (lf 127008828350631) (lf 101165136936982) (lf 127008828350631) (lf 127008828350631)) (lf 3391859)) (node (node (lf 6107160603) (lf 7114129466) (lf 6107160603) (lf 6107160603)) (node (lf 57730333745221) (lf 972854491231649800) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859795) (lf 7969849213937586257956) (lf 1859795) (lf 1859795)) (lf 136347495497735)) (node (node (lf 56628540153895) (lf 1117009263874179144) (lf 56628540153895) (lf 56628540153895)) (node (lf 48934106488855) (lf 972881979022753800) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 999906876395864132) (lf 3293449) (lf 3293449)) (lf 105560230330392)) (node (node (lf 11215908654132547092496) (lf 137998775795720) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1810651) (lf 7969885229540465754124) (lf 1810651) (lf 1810651)) (lf 3309887) (lf 981890277923356712)))) (node (node (node (node (lf 155659) (lf 1026937269984591912) (lf 155659) (lf 155659)) (node (lf 1499191) (lf 1130512367516958732) (lf 1499191) (lf 1499191)) (node (lf 122060556402848) (lf 6125039689778361270292) (lf 122060556402848) (lf 122060556402848)) (lf 3375437)) (node (node (lf 5570256915) (lf 981884780365168694) (lf 5570256915) (lf 5570256915)) (node (lf 5570650179) (lf 1130514568553513002) (lf 5570650179) (lf 5570650179)) (node (lf 66527500509225) (lf 7969786158045244817434) (lf 66527500509225) (lf 66527500509225)) (lf 3359103)) (node (node (lf 10478164998019837231116) (lf 105558217130048) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 14631395522) (lf 720660604922314760) (lf 14631395522) (lf 14631395522)) (node (lf 16577781975) (lf 882796793409601574) (lf 16577781975) (lf 16577781975)) (lf 1117019159478976523)) (node (node (lf 10920940892388331913224) (lf 1117009263874179148) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (lf 3293467) (lf 1026938369496236056))) (node (node (node (lf 2483101701) (lf 136347495776296) (lf 2483101701) (lf 2483101701)) (node (lf 9076626847213796245654) (lf 138001058545686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731139018789) (lf 7969849205141493235732) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)) (node (node (lf 1237015) (lf 1026920777310076982) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 1130514569895690302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315497005) (lf 792721502327144480) (lf 7315497005) (lf 7315497005)) (lf 116553870016523)) (node (node (lf 10625612834976808763408) (lf 8412670166292385923136) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14430150867) (lf 101166075904008) (lf 14430150867) (lf 14430150867)) (node (lf 958573) (lf 891809490222497840) (lf 958573) (lf 958573)) (lf 864785690750451736)) (node (node (lf 90671650296583557193433100) (lf 8486484175180238897236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16711885013) (lf 7010456379322219577356) (lf 16711885013) (lf 16711885013)) (lf 3457321) (lf 954857684640038952))) (node (node (node (lf 79790579942186610048679940) (lf 8486367059599694495788) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094124077) (lf 1130512368456482842) (lf 4094124077) (lf 4094124077)) (node (lf 61029942616103) (lf 720658410730946582) (lf 61029942616103) (lf 61029942616103)) (lf 3342697)) (node (node (lf 18143619768329) (lf 963875879145439290) (lf 18143619768329) (lf 18143619768329)) (node (lf 98531217821735768159698950) (lf 138003205652568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 8191102056431446442020) (lf 974947) (lf 974947)) (lf 7114014731)) (node (node (lf 8338730055520019054755) (lf 116553870311496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117112149942421) (lf 101166881308680) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640521278) (lf 882809987549134910) (lf 210014640521278) (lf 210014640521278)) (lf 5100748824)) (node (node (lf 1958065) (lf 1117019159479009382) (lf 1958065) (lf 1958065)) (node (lf 9224371956933029675210) (lf 828753600296828940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359031) (lf 4832313384))) (node (node (node (lf 253969) (lf 1116987273641558060) (lf 253969) (lf 253969)) (node (lf 35738356162593) (lf 1130512369127571492) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 882787997316579350) (lf 135805189808295) (lf 135805189808295)) (lf 3375481)) (node (node (lf 1269906) (lf 125351037075514) (lf 1269906) (lf 1269906)) (node (lf 12101532535098123534404) (lf 720657306387382280) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 991349) (lf 891802893152731172) (lf 991349) (lf 991349)) (lf 7114162187)) (node (node (lf 10847144912192639614982) (lf 117654858416200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311441748167) (lf 972885277557686280) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 972886378143219782) (lf 3211535) (lf 3211535)) (lf 117653516124184)) (node (node (lf 1581233) (lf 137999715434504) (lf 1581233) (lf 1581233)) (node (lf 6376087639) (lf 5903633724897170210836) (lf 6376087639) (lf 6376087639)) (lf 3440961) (lf 5100863528)))) (node (node (node (node (lf 548883) (lf 1026938369496236072) (lf 548883) (lf 548883)) (node (lf 11437512784544503578646) (lf 1130491477332590612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181492323) (lf 7305631310497920057364) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 14161191059) (lf 1116992771199549494) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 1130534359763107882) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 882790196339834906) (lf 61030076604459) (lf 61030076604459)) (lf 3539327)) (node (node (lf 4228128799) (lf 1026926274868215872) (lf 4228128799) (lf 4228128799)) (node (lf 100344827939107644646129676) (lf 738678302235164680) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2039929) (lf 792726999885283370) (lf 2039929) (lf 2039929)) (lf 3892641816)) (node (node (lf 10994736873683535806474) (lf 1035947767908483148) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 66526426882121) (lf 7231790286609372577804) (lf 66526426882121) (lf 66526426882121)) (lf 3490077) (lf 1026940568519524376))) (node (node (node (lf 11074117765) (lf 864785690750566444) (lf 11074117765) (lf 11074117765)) (node (lf 16711622839) (lf 1130522263792844822) (lf 16711622839) (lf 16711622839)) (node (lf 107598678076773038304034852) (lf 882786897804951572) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277151)) (node (node (lf 84023517438318590189256710) (lf 954863182198439990) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 116561454579844) (lf 1130534361105285182) (lf 116561454579844) (lf 116561454579844)) (node (lf 1957999) (lf 7969849211738563002400) (lf 1957999) (lf 1957999)) (lf 819749693805658123)) (node (node (lf 2885984291) (lf 8043744292016778559552) (lf 2885984291) (lf 2885984291)) (node (lf 14698602707) (lf 90166933094408) (lf 14698602707) (lf 14698602707)) (node (lf 761917) (lf 104465953521726) (lf 761917) (lf 761917)) (lf 1026915279751708696)) (node (node (lf 90673421238059478307602444) (lf 1117009263874359380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51133398212635) (lf 6051252709085342334988) (lf 51133398212635) (lf 51133398212635)) (lf 3244331) (lf 1035922479140667432))) (node (node (node (lf 79791760605869320014209030) (lf 954857684640268332) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 499757) (lf 137999044902938) (lf 499757) (lf 499757)) (node (lf 56631493189671) (lf 828753600967917590) (lf 56631493189671) (lf 56631493189671)) (lf 3457387)) (node (node (lf 48930482233365) (lf 105560230330426) (lf 48930482233365) (lf 48930482233365)) (node (lf 15436792007) (lf 666609712007053320) (lf 15436792007) (lf 15436792007)) (node (lf 13651122103079349665842) (lf 7969759141945038684196) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 963875879145439243)) (node (node (lf 11611185315) (lf 126450682921032) (lf 11611185315) (lf 11611185315)) (node (lf 990910679573217476) (lf 1071953475719790600) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3449251) (lf 999903577860980798) (lf 3449251) (lf 3449251)) (lf 126450682773528)) (node (node (lf 1564839) (lf 137999716098084) (lf 1564839) (lf 1564839)) (node (lf 9224371956382669815962) (lf 7010555458514021908492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359035) (lf 125351036928040))) (node (node (node (lf 1140957193) (lf 8486466138791496826924) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389105) (lf 1130500274633703462) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 6051252716781923729434) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473785)) (node (node (lf 14631002258) (lf 116555346772026) (lf 14631002258) (lf 14631002258)) (node (lf 50033081294923) (lf 972858889278226440) (lf 50033081294923) (lf 50033081294923)) (node (lf 991351) (lf 7453250308979743342630) (lf 991351) (lf 991351)) (lf 1117009263874179083)) (node (node (lf 126456052375714) (lf 1117012562409111624) (lf 126456052375714) (lf 126456052375714)) (node (lf 135804250415303) (lf 108858631045128) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 999917871512141912) (lf 3326223) (lf 3326223)) (lf 7114129432)) (node (node (lf 1466531) (lf 16845832200) (lf 1466531) (lf 1466531)) (node (lf 12913148743045081579550) (lf 7305586274501646270484) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3547567) (lf 125351037042728)))) (node (node (node (node (lf 1597573) (lf 1026940568519524392) (lf 1597573) (lf 1597573)) (node (lf 105015777091735) (lf 1130507970007253012) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 828753600833699860) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 12013756563) (lf 8043645207327418089526) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 1130514568956166192) (lf 15235342531) (lf 15235342531)) (node (lf 13355929156955920744490) (lf 972862188887408666) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 100059182202891)) (node (node (lf 6375596059) (lf 954868679756578880) (lf 6375596059) (lf 6375596059)) (node (lf 7449731147) (lf 855771894291628040) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988130267224) (lf 7969876238833885413418) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 116553870016536)) (node (node (lf 1417261) (lf 1117018059967332428) (lf 1417261) (lf 1417261)) (node (lf 48933972287513) (lf 8191020978444014092300) (lf 48933972287513) (lf 48933972287513)) (lf 3277089) (lf 1117018059967332376))) (node (node (node (lf 13221798021) (lf 1035922479140782124) (lf 13221798021) (lf 13221798021)) (node (lf 33539064422427) (lf 1130491477735243802) (lf 33539064422427) (lf 33539064422427)) (node (lf 129757741859012) (lf 999880488116797460) (lf 129757741859012) (lf 129757741859012)) (lf 3375461)) (node (node (lf 118209782145171) (lf 8486466144289054965814) (lf 118209782145171) (lf 118209782145171)) (node (lf 125358554259588) (lf 1130514570432561222) (lf 125358554259588) (lf 125358554259588)) (node (lf 1958119) (lf 891800694129475616) (lf 1958119) (lf 1958119)) (lf 981879282806915083)) (node (node (lf 11208532131) (lf 9150548936441364922432) (lf 11208532131) (lf 11208532131)) (node (lf 8043744303020015894674) (lf 855775192826560520) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941725) (lf 1071964475802632260) (lf 1941725) (lf 1941725)) (lf 864791188308672536)) (node (node (lf 792728653582860428) (lf 1035945569153761366) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765570287955625001034) (lf 7305631306099873546252) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3375405) (lf 100060390408232))) (node (node (node (lf 614411) (lf 1035922479140896812) (lf 614411) (lf 614411)) (node (lf 4362592311) (lf 1130500274231050272) (lf 4362592311) (lf 4362592311)) (node (lf 108203214782563847118798918) (lf 7453250300183650320406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309935)) (node (node (lf 10330573011789929414664) (lf 117653516124218) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 40136939708425) (lf 747674506507681800) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 792723701350400036) (lf 2023603) (lf 2023603)) (lf 1116998268757737483)) (node (node (lf 15369347237) (lf 981901273039798344) (lf 15369347237) (lf 15369347237)) (node (lf 990910679573102740) (lf 118759604551688) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3178761) (lf 909834883848290372) (lf 3178761) (lf 3178761)) (lf 105558217064472)) (node (node (lf 1450033) (lf 138003608412254) (lf 1450033) (lf 1450033)) (node (lf 761947) (lf 101164465848332) (lf 761947) (lf 761947)) (lf 3506491) (lf 105557948629032))) (node (node (node (lf 3288473609) (lf 1026915280154820652) (lf 3288473609) (lf 3288473609)) (node (lf 106115624272032) (lf 1130514568285077542) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731273498697) (lf 7305631313796454940698) (lf 57731273498697) (lf 57731273498697)) (lf 3219847)) (node (node (lf 1812111373) (lf 1026940568519524410) (lf 1812111373) (lf 1812111373)) (node (lf 58829979607107) (lf 738672804676943880) (lf 58829979607107) (lf 58829979607107)) (node (lf 974951) (lf 855785095410728998) (lf 974951) (lf 974951)) (lf 1026940568519524363)) (node (node (lf 26940786663433) (lf 126450951569480) (lf 26940786663433) (lf 26940786663433)) (node (lf 118211661586583) (lf 1071975465952673800) (lf 118211661586583) (lf 118211661586583)) (lf 3277079) (lf 119852807847960)) (node (node (lf 12416606373) (lf 138002265882632) (lf 12416606373) (lf 12416606373)) (node (lf 14967087265) (lf 6051225691885624573972) (lf 14967087265) (lf 14967087265)) (lf 3227975) (lf 116553870311464))))) (node (node (node (node (node (lf 155653) (lf 7114162216) (lf 155653) (lf 155653)) (node (lf 101167016476820) (lf 1130484879725854732) (lf 101167016476820) (lf 101167016476820)) (node (lf 14832836769) (lf 7969687075554907602964) (lf 14832836769) (lf 14832836769)) (lf 3490121)) (node (node (lf 1812127763) (lf 100060390441014) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 138001058709546) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738633) (lf 7305658335394219212826) (lf 66527500738633) (lf 66527500738633)) (lf 3473789)) (node (node (lf 10478020867438598586380) (lf 126450951569466) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 14631395522) (lf 882787994900283400) (lf 14631395522) (lf 14631395522)) (node (lf 16712130791) (lf 999900283486847014) (lf 16712130791) (lf 16712130791)) (lf 125351439925259)) (node (node (lf 57727112224777) (lf 1026937269984591948) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076770979996205891734) (lf 5903624713299868942348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195163) (lf 981901273039798296))) (node (node (node (lf 1089541) (lf 125351439925288) (lf 1089541) (lf 1089541)) (node (lf 7010591510958326464662) (lf 1130494776001740822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731139264581) (lf 792714905257377812) (lf 57731139264581) (lf 57731139264581)) (lf 3359067)) (node (node (lf 14295408787) (lf 100060658991158) (lf 14295408787) (lf 14295408787)) (node (lf 55530505183301) (lf 138001461477438) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742765) (lf 828753601639006240) (lf 7315742765) (lf 7315742765)) (lf 136347495104523)) (node (node (lf 4362346527) (lf 105560230428736) (lf 4362346527) (lf 4362346527)) (node (lf 5839167571) (lf 747687700647411720) (lf 5839167571) (lf 5839167571)) (node (lf 136905708208312) (lf 855780693203468336) (lf 136905708208312) (lf 136905708208312)) (lf 7113867288)) (node (node (lf 24741897609229) (lf 963886875604074580) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564384981) (lf 6493929530858903093260) (lf 14564384981) (lf 14564384981)) (lf 3260711) (lf 864785690750451752))) (node (node (node (lf 581639) (lf 7822284272944942678060) (lf 581639) (lf 581639)) (node (lf 11584834534455803985946) (lf 138001058578458) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1892455) (lf 828750302432985110) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 18143619768341) (lf 105557948629050) (lf 18143619768341) (lf 18143619768341)) (node (lf 98531217785703672605851654) (lf 1130525565817438282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958563) (lf 6494001601647080685604) (lf 958563) (lf 958563)) (lf 119852807700491)) (node (node (lf 15235080355) (lf 9150611986836148224064) (lf 15235080355) (lf 15235080355)) (node (lf 102762974726248130400518164) (lf 792726996127137800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449862207) (lf 130854232637544) (lf 7449862207) (lf 7449862207)) (lf 100062672109592)) (node (node (lf 1450155) (lf 9150621008329054142554) (lf 1450155) (lf 1450155)) (node (lf 122610379350171) (lf 7969732107153134878732) (lf 122610379350171) (lf 122610379350171)) (lf 3211569) (lf 100062672109608))) (node (node (node (lf 1155204) (lf 1026915279751970860) (lf 1155204) (lf 1155204)) (node (lf 12886466742) (lf 1130534359092019232) (lf 12886466742) (lf 12886466742)) (node (lf 135805726941383) (lf 7305766419586253045782) (lf 135805726941383) (lf 135805726941383)) (lf 3424627)) (node (node (lf 6107389979) (lf 136347495497786) (lf 6107389979) (lf 6107389979)) (node (lf 48933166948361) (lf 76972793364488) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 7453367401470543560740) (lf 1859763) (lf 1859763)) (lf 136347495497739)) (node (node (lf 10846928731713944436742) (lf 981902372551442504) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 52232641372183) (lf 104460584468488) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 1071964470836527172) (lf 3326217) (lf 3326217)) (lf 1116998268757737496)) (node (node (lf 1369121227708629008) (lf 137999044263944) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832853205) (lf 891789699013197836) (lf 14832853205) (lf 14832853205)) (lf 3350935) (lf 1026926274868150312)))) (node (node (node (node (lf 286731) (lf 1035944469373550632) (lf 286731) (lf 286731)) (node (lf 34638307680295) (lf 1130534357749841932) (lf 34638307680295) (lf 34638307680295)) (node (lf 1859683) (lf 6493974571253223391252) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 10134659219) (lf 1026920777309962294) (lf 10134659219) (lf 10134659219)) (node (lf 6644392003) (lf 1130522265135022122) (lf 6644392003) (lf 6644392003)) (node (lf 13282128667113555558440) (lf 101165405372442) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3383707)) (node (node (lf 10478164998020239884300) (lf 954868679756546112) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 42336231399437) (lf 891797393312530440) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 972868785957175334) (lf 16577781943) (lf 16577781943)) (lf 136347495776263)) (node (node (lf 1400875) (lf 1035945568885194828) (lf 1400875) (lf 1400875)) (node (lf 48934106603593) (lf 6493920523659648335884) (lf 48934106603593) (lf 48934106603593)) (lf 3375389) (lf 1035945568885194776))) (node (node (node (lf 4630585349) (lf 819749694074175532) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651826838) (lf 1130507970141470742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 107598678076773038304280644) (lf 855765300040679444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490139)) (node (node (lf 30238650343447) (lf 1035927976699035702) (lf 30238650343447) (lf 30238650343447)) (node (lf 125908377182403) (lf 1130522266477199422) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941733) (lf 855785095008075808) (lf 1941733) (lf 1941733)) (lf 119852807553035)) (node (node (lf 1573025) (lf 8486457142587358347328) (lf 1573025) (lf 1573025)) (node (lf 14698586323) (lf 855774093314916360) (lf 14698586323) (lf 14698586323)) (node (lf 958525) (lf 972874283515314224) (lf 958525) (lf 958525)) (lf 94562832187416)) (node (node (lf 90673421238059478307651620) (lf 9150566961834990714964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 136354006221012) (lf 7231817308207136849932) (lf 136354006221012) (lf 136354006221012)) (lf 3522857) (lf 963864884028997672))) (node (node (node (lf 79791760533807327459983364) (lf 864785693569187884) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 499771) (lf 1130514567479771162) (lf 499771) (lf 499771)) (node (lf 65427989127207) (lf 6272631657866327261206) (lf 65427989127207) (lf 65427989127207)) (lf 3359083)) (node (node (lf 48930482233367) (lf 981890277923356730) (lf 48930482233367) (lf 48930482233367)) (node (lf 127008023044291) (lf 1130534362850115672) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 747687705076613156) (lf 974899) (lf 974899)) (lf 136347495383051)) (node (node (lf 1351717) (lf 117653516157000) (lf 1351717) (lf 1351717)) (node (lf 121510599237829) (lf 855780690384781320) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 7969885257028256448574) (lf 3187075) (lf 3187075)) (lf 116553870163992)) (node (node (lf 1400999) (lf 16845283336) (lf 1400999) (lf 1400999)) (node (lf 9224371956933029675162) (lf 747674510937079820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408183) (lf 5100748840))) (node (node (node (lf 647185) (lf 7896161321232462676012) (lf 647185) (lf 647185)) (node (lf 1441187619047702576) (lf 1130525563267301412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1108016365720846534) (lf 891795196571336726) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408249)) (node (node (lf 14631002258) (lf 126450682921018) (lf 14631002258) (lf 14631002258)) (node (lf 99135754527523827993837576) (lf 747678904554258440) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 958565) (lf 972867686445547556) (lf 958565) (lf 958565)) (lf 1026937269984591883)) (node (node (lf 12282290339) (lf 1117010363385823304) (lf 12282290339) (lf 12282290339)) (node (lf 119311441748119) (lf 107759119400968) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 999907975907491910) (lf 3244303) (lf 3244303)) (lf 119852807815192)) (node (node (lf 12953460909) (lf 137999849668616) (lf 12953460909) (lf 12953460909)) (node (lf 6376087631) (lf 6124994653782087483412) (lf 6376087631) (lf 6376087631)) (lf 3473729) (lf 116553870278696)))) (node (node (node (node (lf 548899) (lf 1035945568885194792) (lf 548899) (lf 548899)) (node (lf 101717107957927) (lf 1130494775867523092) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504023779) (lf 7969714097152671875092) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 10403111059) (lf 864791188845625398) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 1130507971886301232) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 7969885237237047148570) (lf 58830516477995) (lf 58830516477995)) (lf 2684551175)) (node (node (lf 6375612447) (lf 1035933474257174592) (lf 6375612447) (lf 6375612447)) (node (lf 12249124504285601103884) (lf 747685501624123400) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13872496543863466164312) (lf 882806693443436586) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 105557411561496)) (node (node (lf 10994736881380184383498) (lf 1117012562409111628) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 48934106505241) (lf 7305577262904345001996) (lf 48934106505241) (lf 48934106505241)) (lf 3522845) (lf 119853881704472))) (node (node (node (lf 13221601413) (lf 94562832302124) (lf 13221601413) (lf 13221601413)) (node (lf 136902151184567) (lf 1130525562327777302) (lf 136902151184567) (lf 136902151184567)) (node (lf 130307497681093) (lf 7969885233938512265236) (lf 130307497681093) (lf 130307497681093)) (lf 3318163)) (node (node (lf 84023517546404981246148614) (lf 1116992771199696950) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125357547602052) (lf 1130514570298343492) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960551) (lf 855771897110446112) (lf 7449960551) (lf 7449960551)) (lf 864785690750451723)) (node (node (lf 2886000675) (lf 8412679173491640680512) (lf 2886000675) (lf 2886000675)) (node (lf 14430134467) (lf 1071946878649925640) (lf 14430134467) (lf 14430134467)) (node (lf 1711431637323710524) (lf 891820490707484740) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 94565113888792)) (node (node (lf 97318390292645) (lf 8486484176279750525014) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909905947) (lf 6125039685380314759180) (lf 52232909905947) (lf 52232909905947)) (lf 3260715) (lf 1116987273641295912))) (node (node (node (lf 106507) (lf 963864884029227052) (lf 106507) (lf 106507)) (node (lf 1564735) (lf 1130534358689366042) (lf 1564735) (lf 1564735)) (node (lf 65428391780391) (lf 7969741119849947774998) (lf 65428391780391) (lf 65428391780391)) (lf 3506539)) (node (node (lf 48929945329673) (lf 1116998268757737530) (lf 48929945329673) (lf 48929945329673)) (node (lf 126458200121538) (lf 693631310173929480) (lf 126458200121538) (lf 126458200121538)) (node (lf 2056439) (lf 765702103586127908) (lf 2056439) (lf 2056439)) (lf 981890277923356683)) (node (node (lf 125905692565667) (lf 7114162248) (lf 125905692565667) (lf 125905692565667)) (node (lf 990910679573217428) (lf 104465953177608) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3514795) (lf 1071961172301643838) (lf 3514795) (lf 3514795)) (lf 7114014744)) (node (node (lf 1958055) (lf 138000521404464) (lf 1958055) (lf 1958055)) (node (lf 1810525) (lf 7969786150348663422988) (lf 1810525) (lf 1810525)) (lf 3391803) (lf 126450682773544))) (node (node (node (lf 2214731789) (lf 9150548925446248644652) (lf 2214731789) (lf 2214731789)) (node (lf 106115691389089) (lf 138001058676774) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720617126) (lf 6125039693076896153626) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506553)) (node (node (lf 2214813717) (lf 1117009263874179130) (lf 2214813717) (lf 2214813717)) (node (lf 58829174317131) (lf 81370839941128) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121147495) (lf 828759099599880230) (lf 8121147495) (lf 8121147495)) (lf 1035945568885194763)) (node (node (lf 26940786663461) (lf 1035953265466703944) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311441649815) (lf 111057654333448) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 1071975465952804952) (lf 3162391) (lf 3162391)) (lf 136347495497752)) (node (node (lf 1466515) (lf 138001460477960) (lf 1466515) (lf 1466515)) (node (lf 14967070935) (lf 7969669061156398088212) (lf 14967070935) (lf 14967070935)) (lf 3195205) (lf 126450682888232)))) (node (node (node (node (lf 1335443) (lf 1035947767908483112) (lf 1335443) (lf 1335443)) (node (lf 135802505339063) (lf 1130522263658627092) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504007331) (lf 7969741118750436147220) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 14161240211) (lf 8412580088802280210486) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 1130522265537675312) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164155175485482) (lf 6125057710773940551712) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 105557411430411)) (node (node (lf 4228112407) (lf 963875879145537600) (lf 4228112407) (lf 4228112407)) (node (lf 6375989319) (lf 882793492458504200) (lf 6375989319) (lf 6375989319)) (node (lf 136905775325369) (lf 882798992432857130) (lf 136905775325369) (lf 136905775325369)) (lf 117653515862040)) (node (node (lf 26941055131685) (lf 1117019159478976588) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426865689) (lf 666609717644263436) (lf 66526426865689) (lf 66526426865689)) (lf 3195173) (lf 1117019159478976536))) (node (node (node (lf 882795696851353733) (lf 94565114003500) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 34638576050203) (lf 1130493676758532122) (lf 34638576050203) (lf 34638576050203)) (node (lf 129757741858980) (lf 7969687076654419230742) (lf 129757741858980) (lf 129757741858980)) (lf 3391845)) (node (node (lf 12215050386) (lf 8412697182392592056374) (lf 12215050386) (lf 12215050386)) (node (lf 1630279) (lf 1130522267014070342) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 7969903254934091546656) (lf 1958125) (lf 1958125)) (lf 1035922479140667403)) (node (node (lf 11476967587) (lf 8412697187890150195264) (lf 11476967587) (lf 11476967587)) (node (lf 48933972254741) (lf 972868784883023880) (lf 48933972254741) (lf 48933972254741)) (node (lf 16779149532) (lf 972886383511928902) (lf 16779149532) (lf 16779149532)) (lf 100060390408216)) (node (node (lf 1062946280693907620) (lf 9150621006130030886998) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12765570287955625000986) (lf 7453205258689818394636) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3391789) (lf 100060658843688))) (node (node (node (lf 1155085) (lf 94565114118188) (lf 1155085) (lf 1155085)) (node (lf 4362592287) (lf 1130507970812559392) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563847118798886) (lf 7969786155846221561878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342703)) (node (node (lf 10330573015638421454856) (lf 119852807815226) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 57730333745223) (lf 765688905285599240) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 8781442902787499622436) (lf 2056419) (lf 2056419)) (lf 5100863495)) (node (node (lf 15369281669) (lf 1026937269984591944) (lf 15369281669) (lf 15369281669)) (node (lf 1761367) (lf 12348882952) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 8191327254005001420868) (lf 3211529) (lf 3211529)) (lf 954868679756480536)) (node (node (lf 35737416605737) (lf 138004682154094) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820749) (lf 7231979437793722482700) (lf 6241820749) (lf 6241820749)) (lf 3522875) (lf 105558217064488))) (node (node (node (lf 3288604689) (lf 9150611975841031946284) (lf 3288604689) (lf 3288604689)) (node (lf 106115624206496) (lf 1130522264866586662) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731273498665) (lf 7969714100451206758426) (lf 57731273498665) (lf 57731273498665)) (lf 3375485)) (node (node (lf 6241345549) (lf 1035947767908483130) (lf 6241345549) (lf 6241345549)) (node (lf 99739700883462732043010058) (lf 747680004065902600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974935) (lf 882806693175001126) (lf 974935) (lf 974935)) (lf 1035947767908483083)) (node (node (lf 57727649128487) (lf 1117019159478976584) (lf 57727649128487) (lf 57727649128487)) (node (lf 122609976533143) (lf 122052770775048) (lf 122609976533143) (lf 122609976533143)) (lf 3293463) (lf 125351037075480)) (node (node (lf 12416606357) (lf 138003205521416) (lf 12416606357) (lf 12416606357)) (node (lf 1827033) (lf 6125012668180596998164) (lf 1827033) (lf 1827033)) (lf 3260743) (lf 117653516156968))))) (node (node (node (node (node (lf 286725) (lf 136347495530536) (lf 286725) (lf 286725)) (node (lf 11946721428) (lf 1130494775330652172) (lf 11946721428) (lf 11946721428)) (node (lf 1810593) (lf 693635713455046676) (lf 1810593) (lf 1810593)) (lf 3162443)) (node (node (lf 5570224147) (lf 954863182198292534) (lf 5570224147) (lf 5570224147)) (node (lf 5033746499) (lf 1130507971483648042) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738601) (lf 7453250302382673575962) (lf 66527500738601) (lf 66527500738601)) (lf 3506557)) (node (node (lf 10478164998020239933460) (lf 1117019159478976570) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1663170) (lf 972859988789870600) (lf 1663170) (lf 1663170)) (node (lf 16712130775) (lf 101166210678822) (lf 16712130775) (lf 16712130775)) (lf 1117018059967332363)) (node (node (lf 57727649128457) (lf 1035944469373550668) (lf 57727649128457) (lf 57727649128457)) (node (lf 9076798002144061472918) (lf 6051198665889813790732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244315) (lf 116555346771992))) (node (node (node (lf 872488965) (lf 1117018059967332392) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651925158) (lf 1130496975025029142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 59930162520133) (lf 855785094202769428) (lf 59930162520133) (lf 59930162520133)) (lf 3391835)) (node (node (lf 14295408773) (lf 954863182198407222) (lf 14295408773) (lf 14295408773)) (node (lf 55531042054213) (lf 1130511271360757822) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693645) (lf 7969741125347505913888) (lf 7315693645) (lf 7315693645)) (lf 100059182333963)) (node (node (lf 4362346521) (lf 1116998268757835840) (lf 4362346521) (lf 4362346521)) (node (lf 6107603027) (lf 765702099425329160) (lf 6107603027) (lf 6107603027)) (node (lf 16711876792) (lf 7969876242132420296752) (lf 16711876792) (lf 16711876792)) (lf 136347495235608)) (node (node (lf 26941055082509) (lf 9150548947436481200212) (lf 26941055082509) (lf 26941055082509)) (node (lf 136903762043093) (lf 6051225687487578062860) (lf 136903762043093) (lf 136903762043093)) (lf 3309863) (lf 94562832187432))) (node (node (node (lf 22541666230281) (lf 7896071249239915102252) (lf 22541666230281) (lf 22541666230281)) (node (lf 11584825526706189451290) (lf 1130507970409906202) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 57731273482279) (lf 7010483406417541988374) (lf 57731273482279) (lf 57731273482279)) (lf 3408231)) (node (node (lf 13745439023113) (lf 105558217064506) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821732469624815622) (lf 138002266128458) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958547) (lf 828753601907441700) (lf 958547) (lf 958547)) (lf 125351036928011)) (node (node (lf 12013887651) (lf 9150620994035402981440) (lf 12013887651) (lf 12013887651)) (node (lf 119311307530437) (lf 882798990016725000) (lf 119311307530437) (lf 119311307530437)) (node (lf 210014640652382) (lf 7305793463174249873470) (lf 210014640652382) (lf 210014640652382)) (lf 105557411708952)) (node (node (lf 1450151) (lf 9150621013826612281444) (lf 1450151) (lf 1450151)) (node (lf 122610245066907) (lf 738667311682322444) (lf 122610245066907) (lf 122610245066907)) (lf 3244337) (lf 1116992771199516712))) (node (node (node (lf 1409165) (lf 1035922479140929580) (lf 1409165) (lf 1409165)) (node (lf 1581121) (lf 1130494776941264932) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 7969849206241004863510) (lf 135805726941351) (lf 135805726941351)) (lf 3506547)) (node (node (lf 50031738740763) (lf 116553870311482) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259970569) (lf 675621309442588680) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 7969876235535350530084) (lf 1728691) (lf 1728691)) (lf 125351037075467)) (node (node (lf 10847144904496058220550) (lf 1026938369496236104) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 103367511432038939215151126) (lf 891820483057057800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 909835983359918150) (lf 3178765) (lf 3178765)) (lf 5100863512)) (node (node (lf 1369129474381381648) (lf 87968782221320) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1810645) (lf 972854492306014220) (lf 1810645) (lf 1810645)) (lf 3375425) (lf 105560230330408)))) (node (node (node (node (lf 548875) (lf 116555346772008) (lf 548875) (lf 548875)) (node (lf 34638307581975) (lf 1130485979774369812) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 7010483405318030360596) (lf 6913040483) (lf 6913040483)) (lf 3440973)) (node (node (lf 10403094675) (lf 1035927976698921014) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 1130525563669954602) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084331) (lf 7969849208440028119066) (lf 61030211084331) (lf 61030211084331)) (lf 3408255)) (node (node (lf 2214846491) (lf 963875879145504832) (lf 2214846491) (lf 2214846491)) (node (lf 51132458639373) (lf 972862187813158920) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577650871) (lf 1071947978162110502) (lf 16577650871) (lf 16577650871)) (lf 94560953106456)) (node (node (lf 58827831877675) (lf 1117010363385823308) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882133) (lf 828743704692031500) (lf 66526426882133) (lf 66526426882133)) (lf 3391773) (lf 117654858416152))) (node (node (node (lf 4630683653) (lf 7084369473998944649260) (lf 4630683653) (lf 4630683653)) (node (lf 9076653868811560468630) (lf 1130512368188047382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076773038304280612) (lf 7453367392674450538516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539291)) (node (node (lf 47832447000599) (lf 100062672257078) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377182341) (lf 1130525565012131902) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941677) (lf 972878685319921696) (lf 1941677) (lf 1941677)) (lf 126450682626059)) (node (node (lf 1335331) (lf 954868681233039424) (lf 1335331) (lf 1335331)) (node (lf 14295916739) (lf 972867685371379720) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 1071953475720249392) (lf 893021) (lf 893021)) (lf 94563100622872)) (node (node (lf 90673421238059478307651596) (lf 1026937270387376212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (lf 3162411) (lf 981879282806915112))) (node (node (node (lf 79791760605864921497911300) (lf 9150449846254446313516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362575917) (lf 1130522264061280282) (lf 4362575917) (lf 4362575917)) (node (lf 57731273252903) (lf 6493992586751244533782) (lf 57731273252903) (lf 57731273252903)) (lf 3391851)) (node (node (lf 48929945346057) (lf 1026926274868150330) (lf 48929945346057) (lf 48929945346057)) (node (lf 14362927298) (lf 138003608305758) (lf 14362927298) (lf 14362927298)) (node (lf 811091) (lf 8781397866791225835556) (lf 811091) (lf 811091)) (lf 105558217064459)) (node (node (lf 55528357437477) (lf 119852807848008) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311307415701) (lf 972874282441244680) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 891817186803892286) (lf 3252619) (lf 3252619)) (lf 119852807700504)) (node (node (lf 1564843) (lf 137998105485324) (lf 1564843) (lf 1564843)) (node (lf 9224371956933029609626) (lf 7969759128750899150860) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424567) (lf 116553870164008))) (node (node (node (lf 647199) (lf 954857686116761644) (lf 647199) (lf 647199)) (node (lf 1441187619047702560) (lf 1130534359360454692) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1108016365720846502) (lf 972859989864153110) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424633)) (node (node (lf 1786011) (lf 7114162234) (lf 1786011) (lf 1786011)) (node (lf 12101532535098123517960) (lf 792714901499052040) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 958549) (lf 1071946878650482724) (lf 958549) (lf 958549)) (lf 1035944469373550603)) (node (node (lf 127005875298467) (lf 1026940568519524424) (lf 127005875298467) (lf 127005875298467)) (node (lf 122610110881991) (lf 1071964470836232200) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260687) (lf 8781650087062056714310) (lf 3260687) (lf 3260687)) (lf 125351037042712)) (node (node (lf 3959873587) (lf 138000118136840) (lf 3959873587) (lf 3959873587)) (node (lf 6376087583) (lf 6493929535256949604372) (lf 6376087583) (lf 6376087583)) (lf 3506497) (lf 117653516124200)))) (node (node (node (node (lf 1204357) (lf 117654858416168) (lf 1204357) (lf 1204357)) (node (lf 101717107957911) (lf 1130500273425743892) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369789635) (lf 720657311219318804) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 12013723795) (lf 7822284278442500816950) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 1130511270421233712) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535475786) (lf 891797395594592282) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 2684551179)) (node (node (lf 2080595991) (lf 105560230395968) (lf 2080595991) (lf 2080595991)) (node (lf 5302214727) (lf 792721498568917000) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 7231979454286396899370) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 4832165912)) (node (node (lf 10994736881380117200906) (lf 1035953265466703948) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426882073) (lf 7453151215494289850380) (lf 66526426882073) (lf 66526426882073)) (lf 3178785) (lf 1117012562409111576))) (node (node (node (lf 11074183301) (lf 94563100737580) (lf 11074183301) (lf 11074183301)) (node (lf 16711688377) (lf 137998776467478) (lf 16711688377) (lf 16711688377)) (node (lf 125909316706469) (lf 891794097059708948) (lf 125909316706469) (lf 125909316706469)) (lf 3342687)) (node (node (lf 84023517546408279848181766) (lf 8043735279319965663286) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1026937276495052932) (lf 1130525565414785092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960527) (lf 7305793446681575456800) (lf 7449960527) (lf 7449960527)) (lf 954857684640038923)) (node (node (lf 3422904355) (lf 8486466149786613104704) (lf 3422904355) (lf 3422904355)) (node (lf 14430134419) (lf 792724797103849480) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 909834889216999492) (lf 2056429) (lf 2056429)) (lf 1116987273641295896)) (node (node (lf 95119232770189) (lf 8486529212276024311894) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909840411) (lf 7010483400919983849484) (lf 52232909840411) (lf 52232909840411)) (lf 3309867) (lf 100059450884136))) (node (node (node (lf 221195) (lf 981879282807144492) (lf 221195) (lf 221195)) (node (lf 35738356244535) (lf 1130494776672829472) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 747680008495218710) (lf 61029808136231) (lf 61029808136231)) (lf 3539307)) (node (node (lf 48930482233353) (lf 5100863546) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933166964805) (lf 720652908340805640) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 7010555471708161441828) (lf 2023651) (lf 2023651)) (lf 1026926274868150283)) (node (node (lf 15369281699) (lf 136347495530568) (lf 15369281699) (lf 15369281699)) (node (lf 972894631594852500) (lf 107764488110088) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567)) (lf 136347495383064)) (node (node (lf 1958079) (lf 138001460928574) (lf 1958079) (lf 1958079)) (node (lf 6241869909) (lf 792710507210866700) (lf 6241869909) (lf 6241869909)) (lf 3440955) (lf 7114014760))) (node (node (node (lf 3288473613) (lf 8486484153190006341676) (lf 3288473613) (lf 3288473613)) (node (lf 106115288670369) (lf 1130507971215212582) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 7010483408616565243930) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)) (node (node (lf 2214813709) (lf 1035945568885194810) (lf 2214813709) (lf 2214813709)) (node (lf 58829979623499) (lf 693636807732150280) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479)) (lf 117654858416139)) (node (node (lf 22542605918217) (lf 125351439925320) (lf 22542605918217) (lf 22542605918217)) (node (lf 135804250415255) (lf 999917870841004040) (lf 135804250415255) (lf 135804250415255)) (lf 3211543) (lf 116553870311448)) (node (node (lf 12282388643) (lf 138001863180296) (lf 12282388643) (lf 12282388643)) (node (lf 14967062742) (lf 8191029990041315360788) (lf 14967062742) (lf 14967062742)) (lf 3162439) (lf 7114129448)))) (node (node (node (node (lf 1597587) (lf 119853881704488) (lf 1597587) (lf 1597587)) (node (lf 101717107859607) (lf 1130534358286712852) (lf 101717107859607) (lf 101717107859607)) (node (lf 1035953273856082082) (lf 747678908983590932) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 8486367065097252634678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8338874188302428700867) (lf 1130525564072607792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 6493992592248802672672) (lf 1941613) (lf 1941613)) (lf 4832034827)) (node (node (lf 6375596055) (lf 981890277923455040) (lf 6375596055) (lf 6375596055)) (node (lf 7449731143) (lf 891800691847462920) (lf 7449731143) (lf 7449731143)) (node (lf 16712122584) (lf 891806191687614506) (lf 16712122584) (lf 16712122584)) (lf 119852807553048)) (node (node (lf 33538393350187) (lf 136347495776332) (lf 33538393350187) (lf 33538393350187)) (node (lf 66526426767385) (lf 8781316788803793485836) (lf 66526426767385) (lf 66526426767385)) (lf 3162407) (lf 136347495776280))) (node (node (node (lf 73735) (lf 1116987273641410604) (lf 73735) (lf 73735)) (node (lf 32439015923739) (lf 1130494776270176282) (lf 32439015923739) (lf 32439015923739)) (node (lf 125909249589412) (lf 693636812966674454) (lf 125909249589412) (lf 125909249589412)) (lf 3424613)) (node (node (lf 14362534034) (lf 981884781439172662) (lf 14362534034) (lf 14362534034)) (node (lf 47834058006599) (lf 1130525565549002822) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958065) (lf 909815092638990368) (lf 1958065) (lf 1958065)) (lf 1116987273641295883)) (node (node (lf 12013838499) (lf 981890278997311552) (lf 12013838499) (lf 12013838499)) (node (lf 102762974726248130400632900) (lf 999890383049900040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986864223) (lf 108864000032838) (lf 7986864223) (lf 7986864223)) (lf 100060658843672)) (node (node (lf 1062946280693907596) (lf 1117010363385987158) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287955624935450) (lf 7969714092754625363980) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3457325) (lf 954863182198259752))) (node (node (node (lf 5167751181) (lf 1116987273641525292) (lf 5167751181) (lf 5167751181)) (node (lf 4228341815) (lf 1130512368859136032) (lf 4228341815) (lf 4228341815)) (node (lf 131407143526599) (lf 855785094336987158) (lf 131407143526599) (lf 131407143526599)) (lf 3482023)) (node (node (lf 10330573015638421438472) (lf 125351037042746) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933166964745) (lf 792710503452475400) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 101166076461092) (lf 2056403) (lf 2056403)) (lf 5100863499)) (node (node (lf 1026915284114751620) (lf 1035944469373550664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232775721031) (lf 882809985133166600) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 972885278631592004) (lf 3227913) (lf 3227913)) (lf 963875879145439256)) (node (node (lf 26941055115281) (lf 137998104625160) (lf 26941055115281) (lf 26941055115281)) (node (lf 761941) (lf 7969849200743446724620) (lf 761941) (lf 761941)) (lf 3211583) (lf 954868679756480552))) (node (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 106115221553312) (lf 1130525563401519142) (lf 106115221553312) (lf 106115221553312)) (node (lf 66527500755017) (lf 720660609754202138) (lf 66527500755017) (lf 66527500755017)) (lf 3391869)) (node (node (lf 2214764557) (lf 119853881704506) (lf 2214764557) (lf 2214764557)) (node (lf 99740291179273090748661770) (lf 792716001010696200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974903) (lf 891813892429758502) (lf 974903) (lf 974903)) (lf 119853881704459)) (node (node (lf 57727112241161) (lf 136347495776328) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798002144061571270) (lf 130849266532360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424537) (lf 7114162200)) (node (node (lf 12416491669) (lf 138003608223752) (lf 12416491669) (lf 12416491669)) (node (lf 14967054497) (lf 7010456383720266088468) (lf 14967054497) (lf 14967054497)) (lf 3293511) (lf 119852807847976))))) (node (node (node (node (node (lf 548869) (lf 981901273039798312) (lf 548869) (lf 548869)) (node (lf 12349374612) (lf 1130507969470382092) (lf 12349374612) (lf 12349374612)) (node (lf 1777825) (lf 6051252713483388846100) (lf 1777825) (lf 1777825)) (lf 3195211)) (node (node (lf 3422773267) (lf 963870381587251254) (lf 3422773267) (lf 3422773267)) (node (lf 5570617411) (lf 1130512369530224682) (lf 5570617411) (lf 5570617411)) (node (lf 57731139051561) (lf 7305703371390492999706) (lf 57731139051561) (lf 57731139051561)) (lf 3539325)) (node (node (lf 10478164998020239933452) (lf 136347495776314) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1786059) (lf 82470351585288) (lf 1786059) (lf 1786059)) (node (lf 16712130743) (lf 1071957877524906022) (lf 16712130743) (lf 16712130743)) (lf 126450951569419)) (node (node (lf 10920940892388331929636) (lf 116555346772044) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 9076798001593970114710) (lf 6124985642184786214924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277083) (lf 1117009263874179096))) (node (node (node (lf 1409359877) (lf 1117019159478976552) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925142) (lf 1130500273559961622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 59930430971973) (lf 101165002719252) (lf 59930430971973) (lf 59930430971973)) (lf 3440987)) (node (node (lf 116558232961156) (lf 963870381587365942) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042086981) (lf 1130512370872401982) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693613) (lf 747685506053357600) (lf 7315693613) (lf 7315693613)) (lf 105557411561483)) (node (node (lf 4362346513) (lf 7896161332227578953792) (lf 4362346513) (lf 4362346513)) (node (lf 6107619411) (lf 792723697592205320) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 882802290967740464) (lf 2056411) (lf 2056411)) (lf 819749693805658136)) (node (node (lf 59926672416805) (lf 8412697198885266473044) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711885015) (lf 6125012663782550487052) (lf 16711885015) (lf 16711885015)) (lf 3326247) (lf 94563100622888))) (node (node (node (lf 40134926082057) (lf 8043645201829859950636) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362575931) (lf 1130511268944838682) (lf 4362575931) (lf 4362575931)) (node (lf 61029942616135) (lf 7969714098252183502870) (lf 61029942616135) (lf 61029942616135)) (lf 3457383)) (node (node (lf 48929945346069) (lf 954868679756480570) (lf 48929945346069) (lf 48929945346069)) (node (lf 98531217821735768226848774) (lf 1130534361910591562) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958515) (lf 7969741127546529169444) (lf 958515) (lf 958515)) (lf 126450682773515)) (node (node (lf 15235113123) (lf 1116998268758081600) (lf 15235113123) (lf 15235113123)) (node (lf 119311307530389) (lf 93465468026888) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014640652350) (lf 7969876249829001691198) (lf 210014640652350) (lf 210014640652350)) (lf 4832313368)) (node (node (lf 1564849) (lf 1117018059967381604) (lf 1564849) (lf 1564849)) (node (lf 122610245001371) (lf 6494001588452941152268) (lf 122610245001371) (lf 122610245001371)) (lf 3309873) (lf 105557411708968))) (node (node (node (lf 11543879812) (lf 94565114150956) (lf 11543879812) (lf 11543879812)) (node (lf 35738356260913) (lf 1130507971080994852) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407143297191) (lf 7969876227838769135638) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 119852807847994) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57730333745161) (lf 693635708220506120) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126035161941164210) (lf 882795693897973796) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 126450682920971)) (node (node (lf 10847144912192706764806) (lf 1035945568885194824) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 103367511405016791359471638) (lf 909834881834975240) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 8191327255104513048646) (lf 3162383) (lf 3162383)) (lf 116553870278680)) (node (node (lf 1450157) (lf 137999446966280) (lf 1450157) (lf 1450157)) (node (lf 1826911) (lf 5682272796012252938260) (lf 1826911) (lf 1826911)) (lf 3408193) (lf 1116998268757737512)))) (node (node (node (node (lf 286739) (lf 1117009263874179112) (lf 286739) (lf 286739)) (node (lf 11437512784544503578662) (lf 1130488178797658132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 7231844334202947633172) (lf 7181475939) (lf 7181475939)) (lf 3457357)) (node (node (lf 12013707411) (lf 100062672142390) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 138000118644778) (lf 13624713411) (lf 13624713411)) (node (lf 59930564976683) (lf 7969876230037792391194) (lf 59930564976683) (lf 59930564976683)) (lf 3441023)) (node (node (lf 2214846487) (lf 981890277923422272) (lf 2214846487) (lf 2214846487)) (node (lf 12249124504285601153092) (lf 84669374873608) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1117028512710705334) (lf 7969786166841337839658) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 100059182333976)) (node (node (lf 10994520700901422022666) (lf 1026940568519524428) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 48934106603545) (lf 7010429357724455305228) (lf 48934106603545) (lf 48934106603545)) (lf 3440925) (lf 1117010363385823256))) (node (node (node (lf 10000375941) (lf 819749695013699628) (lf 10000375941) (lf 10000375941)) (node (lf 12953526455) (lf 1130514567211335702) (lf 12953526455) (lf 12953526455)) (node (lf 107598678076771388835266596) (lf 7969876226739257507860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244383)) (node (node (lf 84022336846697872777953286) (lf 1116992771199664182) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125358554259650) (lf 138001460822078) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676909) (lf 101165808025632) (lf 15906676909) (lf 15906676909)) (lf 136347495235595)) (node (node (lf 2617548835) (lf 9150539929242110165056) (lf 2617548835) (lf 2617548835)) (node (lf 14295916691) (lf 999889283538255880) (lf 14295916691) (lf 14295916691)) (node (lf 892989) (lf 972881985465417790) (lf 892989) (lf 892989)) (lf 954857684640038936)) (node (node (lf 90673421238057828838834188) (lf 9150611997831264501844) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52233044189211) (lf 7969687071156861091852) (lf 52233044189211) (lf 52233044189211)) (lf 3195179) (lf 1026915279751708712))) (node (node (node (lf 79791760605869319544422404) (lf 94563100852268) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 532541) (lf 1130525562596212762) (lf 532541) (lf 532541)) (node (lf 61029808365607) (lf 7969732112650693017622) (lf 61029808365607) (lf 61029808365607)) (lf 3441003)) (node (node (lf 18143619751945) (lf 1035933474257109050) (lf 18143619751945) (lf 18143619751945)) (node (lf 15436669122) (lf 1130534363252768862) (lf 15436669122) (lf 15436669122)) (node (lf 679987) (lf 7010528450110397169700) (lf 679987) (lf 679987)) (lf 954868679756480523)) (node (node (lf 10773096719422698307588) (lf 125351037075528) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 121510330671253) (lf 96764002959368) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 972881980096708670) (lf 3318163) (lf 3318163)) (lf 125351036928024)) (node (node (lf 1958059) (lf 137999045009434) (lf 1958059) (lf 1958059)) (node (lf 9224362949183415074970) (lf 765688909446594572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522871) (lf 119852807700520))) (node (node (node (lf 9961593097067841011718) (lf 9150539918246993887276) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1441187618913386528) (lf 1130496976098770982) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1071983720075411622) (lf 1071939182069088278) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3449251)) (node (node (lf 14631002258) (lf 136347495530554) (lf 14631002258) (lf 14631002258)) (node (lf 1663051) (lf 855765297221763080) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543)) (lf 116555346771979)) (node (node (lf 15503646887) (lf 119853881704520) (lf 15503646887) (lf 15503646887)) (node (lf 122610110881943) (lf 972886377069330440) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 1071965570348154950) (lf 3293455) (lf 3293455)) (lf 126450682888216)) (node (node (lf 1499315) (lf 138000520839176) (lf 1499315) (lf 1499315)) (node (lf 6376054863) (lf 7010438369321756573716) (lf 6376054863) (lf 6376054863)) (lf 3522881) (lf 119852807815208)))) (node (node (node (node (lf 1335429) (lf 1117010363385823272) (lf 1335429) (lf 1335429)) (node (lf 105015777091751) (lf 138001058529300) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789603) (lf 6494001592850987663380) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 14161207443) (lf 7896071254737473241142) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 1130512369932877872) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535475754) (lf 8781559990880253329434) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 94560952975371)) (node (node (lf 4228112411) (lf 1116998268757803072) (lf 4228112411) (lf 4228112411)) (node (lf 6375989323) (lf 101165807435784) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 7453340383171314171946) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 5100601368)) (node (node (lf 11544125602) (lf 125351439925324) (lf 11544125602) (lf 11544125602)) (node (lf 66526426865737) (lf 7969660049559096819724) (lf 66526426865737) (lf 66526426865737)) (lf 3244321) (lf 125351439925272))) (node (node (node (lf 13221666949) (lf 981879282807029804) (lf 13221666949) (lf 13221666949)) (node (lf 136352328261814) (lf 1130534358420930582) (lf 136352328261814) (lf 136352328261814)) (node (lf 130307497435301) (lf 972858890352525332) (lf 130307497435301) (lf 130307497435301)) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 8412670160794827784246) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1026937276495052932) (lf 1130534361507938372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1648378493627318350) (lf 882793494874718240) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 963864884028997643)) (node (node (lf 6644129827) (lf 963875880487796800) (lf 6644129827) (lf 6644129827)) (node (lf 14698569923) (lf 101166210138120) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 972885284000301124) (lf 2056413) (lf 2056413)) (lf 100059450884120)) (node (node (lf 97318390243469) (lf 9150611998930776129622) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033349713947) (lf 7231844329804901122060) (lf 50033349713947) (lf 50033349713947)) (lf 3326251) (lf 864791188308672552))) (node (node (node (lf 352267) (lf 1026915279751938092) (lf 352267) (lf 352267)) (node (lf 4362592315) (lf 1130496975696117792) (lf 4362592315) (lf 4362592315)) (node (lf 65427854647335) (lf 6494019608349008805910) (lf 65427854647335) (lf 65427854647335)) (lf 3285391)) (node (node (lf 10330573015638421454868) (lf 116553870278714) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 57729259987013) (lf 738667307118723080) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 7969786163542802956324) (lf 2023635) (lf 2023635)) (lf 105560230330379)) (node (node (lf 11611185285) (lf 963886874261880904) (lf 11611185285) (lf 11611185285)) (node (lf 990909030104334484) (lf 108863999754248) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3383707) (lf 891820485338775620) (lf 3383707) (lf 3383707)) (lf 105557948629016)) (node (node (lf 1071961176731369638) (lf 138002266234954) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6241869901) (lf 972878683977744396) (lf 6241869901) (lf 6241869901)) (lf 3473723) (lf 136347495383080))) (node (node (node (lf 2214731785) (lf 9150566939844758159404) (lf 2214731785) (lf 2214731785)) (node (lf 106115624272048) (lf 1130512369261789222) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755045) (lf 7231844337501482516506) (lf 66527500755045) (lf 66527500755045)) (lf 3187075)) (node (node (lf 6241394715) (lf 117654858416186) (lf 6241394715) (lf 6241394715)) (node (lf 58829979639883) (lf 720658405899026440) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147447) (lf 792724800862027814) (lf 8121147447) (lf 8121147447)) (lf 1117010363385823243)) (node (node (lf 57727112241189) (lf 1117018059967332424) (lf 57727112241189) (lf 57727112241189)) (node (lf 122609976631495) (lf 118754235842568) (lf 122609976631495) (lf 122609976631495)) (lf 3227927) (lf 117653516156952)) (node (node (lf 12282388627) (lf 138001997414408) (lf 12282388627) (lf 12282388627)) (node (lf 1827037) (lf 675621314945531924) (lf 1827037) (lf 1827037)) (lf 3211591) (lf 136347495497768)))) (node (node (node (node (lf 1597603) (lf 1117012562409111592) (lf 1597603) (lf 1597603)) (node (lf 135802102669479) (lf 1130488178931875862) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 7305703368091958116372) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 1220629) (lf 864791191127326774) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 138000521297968) (lf 1613893) (lf 1613893)) (node (lf 7315742821) (lf 7969732118148251156512) (lf 7315742821) (lf 7315742821)) (lf 125351036649483)) (node (node (lf 6375858207) (lf 1026926274868248640) (lf 6375858207) (lf 6375858207)) (node (lf 7449862223) (lf 972865486348091400) (lf 7449862223) (lf 7449862223)) (node (lf 16712122552) (lf 855785096081817648) (lf 16712122552) (lf 16712122552)) (lf 125351036780568)) (node (node (lf 26941055131661) (lf 8043744303011894837332) (lf 26941055131661) (lf 26941055131661)) (node (lf 12691760790363645214744) (lf 6051207673089068548108) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211559) (lf 819749693805658152))) (node (node (node (lf 188423) (lf 864785691287486508) (lf 188423) (lf 188423)) (node (lf 11584834534455804051498) (lf 1130496975293464602) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1062975421309026468) (lf 6125039690877872898070) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457381)) (node (node (lf 117659959222418) (lf 9150611981338590085174) (lf 117659959222418) (lf 117659959222418)) (node (lf 56630687899719) (lf 1130534361642156102) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941681) (lf 972865487422292000) (lf 1941681) (lf 1941681)) (lf 1035927976698888203)) (node (node (lf 15235063971) (lf 9150566950839874437184) (lf 15235063971) (lf 15235063971)) (node (lf 102762974726248130400632852) (lf 91266444738568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986864191) (lf 1071965575314260038) (lf 7986864191) (lf 7986864191)) (lf 954863182198259736)) (node (node (lf 1062944631225090188) (lf 9150612001129799385178) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765561280206010400794) (lf 720652913172807692) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3522861) (lf 981884780365135912))) (node (node (node (lf 81000834017446539126980612) (lf 954857684640301100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11732417495893935570974) (lf 1130514567882424352) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 131407143526567) (lf 972878684648833046) (lf 131407143526567) (lf 131407143526567)) (lf 3359091)) (node (node (lf 1269787) (lf 126450682888250) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 909804095508938760) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056371) (lf 7231979450987862016036) (lf 2056371) (lf 2056371)) (lf 126450682888203)) (node (node (lf 1368103) (lf 116555346772040) (lf 1368103) (lf 1368103)) (node (lf 52232775720983) (lf 891817184522125320) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 8781623064364780814404) (lf 3260681) (lf 3260681)) (lf 1026926274868150296)) (node (node (lf 35737416572945) (lf 137998641561608) (lf 35737416572945) (lf 35737416572945)) (node (lf 761933) (lf 7969876222341210996748) (lf 761933) (lf 761933)) (lf 3244351) (lf 963875879145439272))) (node (node (node (lf 1543675923) (lf 1116987273641803820) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 1130534359494672422) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 7969732114849716273178) (lf 66527500754985) (lf 66527500754985)) (lf 3416479)) (node (node (lf 4093911053) (lf 125351439925306) (lf 4093911053) (lf 4093911053)) (node (lf 99740291233317385855918090) (lf 101165136265224) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647)) (lf 1117012562409111563)) (node (node (lf 26940786647049) (lf 963886874261880908) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191327264458147414166) (lf 5534689831825006821388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490073) (lf 136347495530520)) (node (node (lf 12349489316) (lf 16845176840) (lf 12349489316) (lf 12349489316)) (node (lf 1826977) (lf 7231817312605183361044) (lf 1826977) (lf 1826977)) (lf 3342663) (lf 125351037075496))))))
set_option maxRecDepth 524288 in
private def p24919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39f675085270d1203b45224e7587ce102272cc51709be07fc1028e591bc639d41388a3b148206045284de389be378c1024e59846e08d41318de39cea2912533c68d0c4b19fc312468984e21a22514c0cf13c5283604f8e75148a09cc5068a390192278a50bc4f70a2a083c0bd826a8ba3091c51481ed0482176c2f8869104ca098c28b8aa30b9202a411b8dcf142e091c0f682410baa19bc2e685d10d16179455185c91d1a36ec13681730186299c0fe8a18942f0f9c29384d309ba1e4c1f48a170f1928a61328263148a1724293874301e2023450c8a1b818a27ca50bc3a707011f0e71885b08a5739fc2e8868b1bc5145e6fe87d50a2e1f9412b8e771489145e28b852b1bfa29141398a428a57285c05487d509be134c129825d0f8614ac113466d8cde19b250bca17102915be2b7806e942f1f542958e770b911a260ea8e588b9329146ff8a2a8a57095c12e8e9b0fc9145e3ea851704a6095c12e87e50f8608bc13c45178a2e28e46ff8e751442284439180c513cd145e39186891d3e205450680cf01a2145c10c89e08a2f20543ea87c304c607b427e82110b92172c345867f0cd2174c120852b0a2e39f2506ca0d1bfe086405d808b141d283650f8e75141920565148dff14851a2674f8527103a3a7413282630e46032c0618a1714363a9440a84fb07d21524344868b0cd235fc11888289437293473a8a1a9d4b0e9c1d18829101a13a42788517064a0f54335833f0c2b19fc30a4e9d8fca3a74750c4df040239d45214a178186290c73a8a169d3b3a8c74e8ea11cf93a8e12587d49d4313c427485d10d1619a428b80cb0e453a7e5228a5b1bfe28ac39180c913e53a763ea8e7f1d3708bc3e14e8f86122aa2745c2651d1e3a2a74cca530a860ffc5274e9787460d4a74ace8f11a13a4e5298e918a86293a747c25d04ae227a746c2471cfe37561358dd50ba13a2e12c888e9d1306542d885af0cce19e42d085c31d0f37ec12c81e49d0b2aa418c8ab09d070b94015804c9d0302340774e7f83da09741204e7d846a20a273dca3f0922292a6d0cda113c539e643b83e910e51eb63d683e90f55397e18d83171cbd39de0ea8dea9ceb02346c34e7383b2396270ac19100de38542d74e718cee16b2731c3fb070515362938a891b662a1a2a5c04100de15ac2a685a10ace152c2e08e631bf539be0208dfb02ce11545434e6d8cce1682735c5971cd3199c2ae4e678a4e27e46d989f69ccb124453c4e638412098c13281e49cc3149c18c831d1cbf29e46d98a769cbb00fc0378e2f016d396e34585d09c6716bc71981e29cb314d42604df594f2115455c4d939bea078a32fc4d10a66364c32f4e579ca6152272ac4e91bbe394e2998d930d11394602b8041026639140c8859f1c9f19e42d74e2d9c5a1682726c0411c8938a618c831d1571153e2ce85a50a96153c2ac85fd1c51392e2b5806e9c9301bc2b3856b0a9615342ac85f91c5338a40264e478cce17e2722c13302c9390e22a82850591390629383069c7f149c1bd83f49c7b149c18c831d1c772a646d98a969c7336cc55e4e37949236cc5254e358092000c0574e338cf2170a715ce2b00dd38c633385769c5f15dc716c6670ad538ae2b68daf015d171e2a785c69c53001c1614e278cee15ca712c0491be701bc6f985589c47195c2c34e21842e098a70fc03100c5382e705859c9c3b19dc2ce4e1b8cf2160a70cc6770be9385e03785831c2b19e42b44e1384c6071c13e4e11811602ea707c5790cae168a706c0af009215cc705c6770ab1382601880609c0f153c2d24e058cfe1932701c219017538062d2806f0a9e15ba6ffc5271bf137f629380ec9bf704cc0b14df9812603c26fbc1e11beb01bc2e08df38cee159a6f8ca0b005e01826f7c52706360c5c6f6cabf1b662b1a6f5c535038e13026f4c2310a3d361e29380f08b9f13c46c345558aaa173a6f3c3a50a41050e0a0814309cd379619f86190a2e154e2a986729bc717941364de181c604122abc6690aae1a246efc4f10a9137066e085d09bbb07bc1004ddb8a0e08c429042338a0e08cc2904dd98bda09b26ebc13d004137562ab85e49ba717942ab86891b9d374609d803102b9373e27e85489b9b09b41088dcb8bca372634585c89b8f13a428b4dc5815a0842331c66309a1370e2c786178cde185a2bfc5530afd188e34586229b831a2c33445518aa2173410846138c261876345861c9b7f02b41b24dbd875214726ddc4fd04b2083a6dcc4ed07160c8c19e4db7802a00741584db5806e0ae21bbc37b06ee02726d9c2950611260e3fc8989090a260a6d8c2cf0a120b326d7c6570af136b627584311b5714cc31e866f0d0104f609e813f09cd0dfe28482cf06fd0ce604883389b53135427083808a47140c2914da78116029a1c2c38509ae0dfa6d2c4050a75368e1fb853a9b4327e41da89fc9b3f0e041bf85091b35367614783029b370a341674d998a6609ac33e867f0bcd365e0ad8155004136561dc85330c46364e345867a9b2313a428a842d1b1f19ac31dc67f0c75363629985bd0cba1a0a6c5c3eb07820c642a24d8987ae0bd41df4d878a2a36162a38d838cd2360634586889aff13a427a83950a2d03ae04d80ea9afb138426b847103a611aa6bdc4e909ee145a6bcc32d065e00826bbc1ed04aa091c11f4d7582c2061a289c4e90a25) (q (ReplayFast.packedGroup 6 0x17e42938a8914de2b145438e3f15662892562c03d0a4e0a1455ac4550b5b16b416449d9833a113c12984df09a62a4456381cb14fe276471482f71c7e08b451b820d01c6223a4ecca91039629fc08b8055007a149c037856b0cce17e44ec8abf1c7e28dc559c3f501060834558c35b1cb9276614289d914d70b741fd8aca93b300f429382c10b5b0d6c1fa445383862a42227c1d30a4e0fd408b84bd089e114c71f836d039e29bc5458a81144a03340bc854b841a3832229c45304cf0c54133444f822e015401e806f0ad6199c2fc844f08a6149c1fa835b022e015471f81cf14de069c5124453839e2a1a227c52707ea0d6c01e8267050a0b0416e81cf088b0fec5454267839e2a220d3c0830343083472e419d9c8206740d08acf1586069c03c8a9d038e2ab40e18a8d092208ec0e28acf14fa099c2248acc84cf136c269846d1205082e22a8902834f06740d08ac3034e37ac55641a7833a0684567831900aa00f408b806f0ad219e42c185af0c0e069c0e58ec51519069e0ce81a1159e0c6402a8117007a01bc2b486790b5e29f40d38a8d092208ec0998194834f068453e819d159e0c6402a8117007a0ec41db81c3153a05e4037856b0cce16842b386770b8227640f28d9304ce06640cb812d027638040b18a6b08a6113c10581a70cbd0ece6f58ab0834339040d043af807a29fc55f8aa1156e05e401582d90099017e012805e83430ed40ce8def023201541d78a8903422aa40e881c7088a0eca0d0c3b5033a0682225c35b01810ebe0ce83b5075d111603c8ede876729e454c81790a950ebe56381cd0a862aa20d0c543158d06762938307033a038c02a803d158607240e981d5039e2a7453e8aad151a01e40998179022e068455e83af05ee3a221d7c03d00de38042b384430cee366c2ac8ab51d062b320d0c3151c021134566419d80aa04640e481d303aa06747658a9314ea3afc557419d875e0ecc1da811901c601542938307039e074c0e4803d13ae2a2454c8a7900f204cc0bc84b9158a3afc55c8d9b156600ac172804d0ab219dc2ce85ad1c8a058c0c7844b088a082c0d0819d0cbd3afe03c831b089a3afa76fc1c715313b761ad80bc9db70c1c5544ed9946e2ac4041823b01cd3b5e7208e289dab28ac5178ed385f23b1a74dc5431d353af675e8a848ae315c40374ec587b208ec24883b5076e0be40c9819505fa276429f8ec49da32afc2a18abc9d9f28dc18c8a2e85e30bdc17888ec9d9b153418c8a909bdb149c6f64ecb8a4e2a9c5568db3076a2aa275ecebd15213b2601e80c9016139ee28b8e7b14a53b1e24883009d8b04dc09a84a91d87094432f42f98476004400980e705f20652760c54315393afe0c282df1c9300f47244ebd8a862a3275dcdb315853a3e2488e8e9c5338a455f8315158d3ae62b3806e9c6f149c18b831b1c6d3ade293831706362aa475acdb3154d38e671c8ac29d6706640f14eb1892223f2700ce0102c93abe12c81629d2f149c18c831d1d2d198633f866109a11ed612b87b4910f09644434e9984b23a62756c527113209744654a658332067c0cd8a05940a38245324eab8cee16540944ea99c822a62753c17902fa2a7a2aec55d0cce165c0944ea5807a05d401480489d4308ec12f4e9f87f62aaa74ec0c900ee05e47064e9b89222b0a72fc5271cbd38d613481e49c1b00f471a86330b4a058c00780051c1938d601e85610af638d26f7c31f1bdd38b671681669d33149c12b88889d2f297c6d98a5c9d2b05f45574e8d952608345134e8b811608022dac6330b6906ce09d81b29cfb022c70145ff8bc617fa72cc6330b1137962b4806e9bc72a0411d8a929547283413741b38366065a518ca351461290e11d818e8b53015c0c741879452061c2d48670945313a455145179bfa145a50dc24d03b609ba509c24704ae09aa507c11d0236377c12089cf8d1a174e33f85d291ef089c40ac1d10451145e4f18a51102a283c28b81831426290a0dbc1b71c11205652189e3102a273c2e48517046223dc3a987610f3a095c1238a45042e28f40bc817d04d62a8c506c66d0bd123de06780d31472101c5264815813e172426f822f040117262e488151bfa286c50788f714522832530c515142314cc335867f0cf916a632e85a8902b205447b825d0b9120565088527143620540768a0e902b172447b8a0d14c23a2c74a8517018a205413a8dfd148206145284a618a4e03b44f14a11943628e45088dff1442279c06287429437149c7408a1a946b28d451080d513c128d606680cb13cd28c65188a61019227ea50dc8f70b923a2c74a85171c22287c50689e30192290c51c8275148205fc509c1fd1475283612e874291ef23dc5068a1f1c2223dc5068a1f141e286c4788a130181286e0508752942714dc26e8e96941b37fc47b88150b923a2c74a8517046a241c4708489146923de2e4888f041a13f429388fd1d163a541298753015a23dc506827904f608d44838a13013e286447880a301de28e406583a314992866274832507360f546f245538aa61862509c1c514aa030c5094a0d8a4e03b42e4888f041a28f40e98e988d130ffc1c345c98b923a822e8c27104c517262e885c903fa378c1318a0d0ea517262e886890b92286450d87528d131a241314aa389e214522e8c5d11cb239f41318aa30b9207f450c8a1b0ec1) (ReplayFast.packedGroup 6 0xa1c2b386770b2a156429383f506b6137c26981a707fe0fec0ce8e3f045a28845188e990251067652e8abb01aa3a9407a8a69036e282207dc52707ea0d6c01e82fd07f627640ce4087897a09fc08b8055007a12f403780e10a4e021c15d8db301f6022411d8e9b11f903ee08b8055007a01bc2b486790c0e16bc2c180e108a637b411d813305f20bec0c7805d03320194505408781c2149c26d84d308ea3b44043845511f608ec044c54303862a32043c5690cf216bc2c1811701c201542938acf13b6114c11d813311fa039c0c788fb0a82020404480870332094425184510cbe287407d8df0892704cc17c88fd01ce063c247c2fb091e124c2a083df0112021c76145f78bee193633c86068abb00f403785670cee156402680051c0109fe53e854314fd09d613a812a833b0aec16082c704fe0a142468df5158d04de0e18a8481c3067409b80e100ee01e422281c7076d038632681d10c9a038409b8527154e36cc0e98e850ab9193632684b11bd61f4a475c0831d911f4e32684b101c204dc2938aa70aba36cc742464d826e0ecc32681d5076519360ce81370a4e0fd4070835b00aa29d455384451b6638fc0e7810d155228ac542855d05ee020c0998ec90af2195c2d980e303291576070819d0a4e0fd41ad813700aa00f45538e3f06da28ac5558083022a033429fc06f1c5e02c2070c19d0a4e0fd41ad813700aa00f407081d3076637ac18e8e9f088a0b7408680d500de159c2b586770cce15642fc804b000e0b02070c0e1057604dc0ce8055007a136c269853f076611d418e82870bf2199c2b5806f021a03941db83ff14aa11540bc87d28a7f14fc18a8527026e075476d453f833a04dc29f82dd03aa3a7a29fc0e1033a149c1fa835b00aa00f429f806f0ace15ac33b86670ab217e4160827f000e0a14246804d153205e453c453f826e067408681d5088b0ffc52d40e1838a04dc0e483b3063a015401e819d050e17e4333856b01c201ba143c31d0576149c1fa835b007a111413f8285091a37d414382c6891b149c1814445863a149c1fa835b007a0b0416482dd08aa2b1209bc19d09be134c129813700ee01e41db82f1047611140e28e4107fe297c52e8a551c7e07241168a2114c6115e1068491111d11160ce813700ee01e41db82f10476071472082bb09b6134c0e4847507fe297c5318a550922082a1dbc3ff14b10bc61ff81c314ad04de2938307088a08ec08b819d00aa00f4293813707ea0d6c0c982f1157238fc1b68a2f1582020c06680b10ae615e433b86570b2a16cc1db83ff14be04a413481c515310ede5178a79026608340ca8e0d096a05e456381c915310bc6222813704760bc20c9c117007a0aec18a8e29050e0ffc1fd8a5f158207240e980d5153229e40bc82690aba014209bc445022e067402a803d0a4e01bc2b4856b0cf2199c2c185af0c0e15dc0c983b7026e2ae471f8a2f07ea020c1ad836d0162033456043b78326015408b803d00de15ac3338577033a149c1fa835b05fa074c51183b7034e2ae471f8a2e85fb149c1fa835b007a2afc17e836d010602c40668aca876f149c0ce83f506b6111402a8117007a01bc2b586670b4215dc2b486790b5e08ec12984d3144604cc0ca82f5034e0bf40e483b107fe0fec13d851d11d6235446288ef04b211f46fd8179153d0ec601e84431d4e380217ecabf1c7e28da0d3c11700aa069a0c9c44500aa045c01e806f0ad6199c2fc85690cf2181c2d78583047606741f3852708ae04dc4eb83f506b60a1c0c982c0850f0b741fd8ac0832716bc02a8013050e06540c783d904a212346ca41378476045c02a83b707620be424882fd032a064c2548131026e04d40cc853f04a2017432f89cd1c12274222bc4570c9a074c563464d888a015408b803d00de15ac33385f90ad219e42d78583033a149c17c81d3145a0fd222bca6b088a015408b803d00de15ac33385a10ad219e42d7823b033a0f9c53b8a79153204cc0bc8195031e39142518411092a115c326867f0d1a151253bc44500aa045c01e806f0ad6199c2fc85690cf216bc2c1819d0a4e0be41fa835b05820b7c16e83fb159129ae53581c9158d29ae2228055022e00f4037856b0cce17e42b486790b5e160c0ce852705f20fd40e48a2d86b629ac16049d985ba2b2a222c527060e045c0ce844f13b2111418e8e2906323b3471f81cb1d9e0ffc730820d14be3a740e18a98888b045c0ce8055007a149c037856b0cce17e42bb8a2d03962a242228a871c7e28941fa808306b60db405880cd151511160e58285007a149c1fa835b05820b742224a2d93b2067455981c3159a067408b8055007a01bc2b586670aee28b4511c03d0a4e29dc71f8a2307ea020c1ad836d0162033453d4a2d807a01bc2b586670aee159c33b85c104a6149c1fa835b145a38fc1b68e8902f23a3475981969d1b15ac33385a1007a007c096816508860b3a744c03d1d1a2a6c51380cd016928b62b586670b42159c33b85c1007a2a5c0bc81e30332065c00d812d02c6082410680bb14592b3602a8117007a01bc2b586670b4217e415d8acd14f237d454c817902ca059c0098209041a0b242258a2e959b015401e806f0ad6199c2fc8527050a2ad41fa835b05820b74562c3fb14f52ad6142803d00de15ac33385f90a4e2ad2559c055022e00f4037856b0cce))) (q (q (ReplayFast.packedGroup 6 0x72c1ff8a7f04f6298c0bc82690fc1099e71e8aa0825b019c0e78a85025a15341778317089e2a32096ce4104cd02060e78a8080cf019c6f581d500cf0bfc0708055007a149c29e8067039601bc2b486790b0616bc303812d050e09fc04083b3154e36cc55484911d8e004c0c88199033e019450340818a7a0154293823b11fa039c00780810106063c0cc819f033639041458ed50a8612441448e3f157109fe143812d0a7a015401e806f0ad219e430380e10a4e09fc1d9823d1db509fe143812d0a7a015401e82ff00ce072c037856b0cce17e42b486790c0e16bc2c180e10a4e08ec47e80e70022003c040818f0332067c0cd828b0a8612cc2d6827e851728745058a6d006a0182143c12d0a7a015401e8067039601bc2b586670aee03842938a91150a2a0c143828b07ea0bf2145ca9101c20a2c17e428780ce072c542812d152214f402a803d010e01bc2b486790c0e03841d88e991d5a09ec1ff82868763072c02a85270412087475e8a2507ea020c55842878a8609fa096c1d300cf14f417f80e100aa00f429383b100de159c2b4856b0cee19e433385c10b06181c2d0828700ce04b45538a75076636cc0bc8aa91c8a3b1c2218283075f366c552412d81c2149c11d88fd1c8204b47328a7e825b14f402a80e10476039c03e803d02f237ec72282090fa602ec76c4067850e14f402a803d00de15b432b86310ace19dc2ac82ff01c2019c5538a75150a05e40968d9b154a00ac02682e305a22aac1ad836d07e22ab2096c4430925019e143853d00aa00f41d8806f0ad6199c2bb806714fe288c45e4067850e14f402a803d076201bc2b386770b820bfc0708179075e04b422180670fa7149c25988fd04ae0792033c2ff02f2015401e806f0ace19dc2ac8abf00ce366c0268ab705c60b4443a8aca875f0a1c1d880e1152215341778ab305f904b603785670cee170407d8e01041204b474c819703320782143c53d00aa00f41d8806f0ad6199c2d085690cf216bc2c185670cee156417f82bb050e0ebc11d8a75076605e422a8e44875f134c26d8475010e038402a852711fa039c47d800f010212cc0c78a1d075e06640cf803700c2282a143c3b10a7a0bfc02a803d050e29d454283b302f21154249ce0108a304b40cb81991b250a1e1d8853d00aa00f4037856b0cce17e42288a7f050e22f2228c0e10762134c26d82bb08ea14f402a803d00de15ac33385a10ace19dc2e082ff02f211446c981e503323a640cb8209025a058a228c2bb0a4e2a44737845504ba23ea1d8c53d05fe021c02a803d0926114403785670cee15643e98aa714ea05e409983b11b362a947418aae8fa7015401e806f0ad219e42d7858305fe038411d80e7001e063c0cc819f033628142e7c03d00de15ac33385a10ace19dc2e081791d0d114622881cf1509114629e82ff00aa00f403785670cee17040e78a6f08a205e471a8a8f14ae0b9c2038a8a8a7b045c08684450471124e24982ff01c2015401e806f0ad219e42c185af0a7a29d411d80e7001e29940c7453d8ad6199c2d085670cee170401e81791bf63914104844d03ca3a64557449385fe073c542811708a20b7c54742ff85fe37ac0ea82ff810e038402a803d1526045c2498aa100de15a42b586790cce160c2d786070aee0bfc54b88eb0a7a072c7698a808a7b2a4c55081170fa629c217fc0871526045c02a803d092601bc2b586670bf215a433c86070b9e072c540853d05fe0b7413f83fb1535173e55082870a81124e0e980871526045c4e980e100aa00f42938a7100de15a42b586790cce160c2d786070aee273454b88eb039e173c5408de309262a724e6c0871526045c0708055039e2a046f1853d01ce0b7416c807d01022a6c54a8a15006e0d3405348898476083444448eb8a4e38ea43ac35b06e6069c51b40678046001401288751416066403348bd8a8629f243ac055007a01bc2b586670b4203840bc8df702c6082474c47d39d82173e29383f506f60d6c1b68e888a832a4c7608aa08a7b015401e808700de15ac33385f90ad219e42c1818b01c2378c073807d0022020c1608edd144d114602a803d00de15ac33385a10ad219e42c185670cee17042ac80e114de2a140bc804d00060014073816304aa079217fca930a862a82043c1c5010d0bf62a1828885170d6c01e8a8706f60db45128a8b0106033405842898a4e2af45468acf1b6608ec7588ac284ff038402a8acf151a3904561823d850a3b1a11cc11702322ab2043c1c7010d067627485ce81f738b4037408781c2149c043819d097a3a1407d8eb4833b021c0708055007a149c0ce8aad088a043425e83f501f60d6c0378aa70ad638fc3338a2b0aee23aa0cec08713aa29d40708055007a149c08c84bd076601bc2b486790b5e181c07d8aa71b662aa40e18a850266124476388fd03220bfc144828b047a08e429e84a907be197a07dc3b314ea149c26d84d30576115423a89c111f6070c54281e7031a21d2043c0e10a4e137c2698117010e03ec1fa84bd033a3b5c6d98e3f06da08b47678e9904fe398410684b5117909fe17e8acb07fe15cc51a8eab14c5067629382bb060e38a207dc527097a37bc567831d06323aec7684087822e015401e8087097a01bc2b586670bf215dc07d82871446021c08b8055007a038425e806f0ad6199c2fc857701f6) (ReplayFast.packedGroup 6 0x176a2dfc5f10b7d16ae2f885aa8b2717c42c945818be216022f0c6370c55177631b86188b9f18dc30845bd8c6e180a2c8c6370b2116ce32e86508b5f197432345ad8cba183a2d2c65d0c01168632e863e8b3b1a2c325459b8bc6196a2ccc5e30c91161e2f186348b0718cc32c45798cae18c22bbc6570c4115ce32b85988adb19e42f9456b8cf2166a299c6870a6515a634285328acf19f4299454d8cf614ca2a0c6830a6514f6340853289a3199426845178476045c12f4493808237ea247c5051bcd0f2e29383ca879b149c1e643cf8a4e0f3a1e4c52707910f4629383d088af0bbc0d9406780ce399a229c5030a39114614a82cc889f019c4fe444580ce27ea1dbc06713f10ece03389f68763019c4fa43af80ce27aa184c06713d10bfe03389de85fb019c4ee42f980ce27fa178c65d0b790a2e01780628513141428e42678c6617820efce590b4906ce0e3806f9bfa01ba0c7c01d056d020603389f080df0394070818f00de074c0338a0107fe02020c7c0e100ce063c4fc41a7827205720c7c06f031e09ec0e580670a4e27b44f7826713cd063e0e2806f80de039603389e280df01bc070c06713e501be03783ff031d020603380e480df019c4fc80e1010209fc0c7806f0327019c4f3406f80ce27ac0c9811700aa01ec020831900de15ac33385f900ce149c1fa835b034e278471f8e4313ed064e0338a00831f064c040c1cf00ce27e40708289011209fc11d852707fe045c02a806713d606cc6d089fd008204cc18b80810cf215a42cf85dd00de063c14388cb0412077c6fd418f8476045c02a852704ca3a8410480bb00fa039c2c386570b66063c0ee87ce84cf08ec133428981c209ec044823b0512019c29389e704cf09a4468826711950a26070827f80ce27ba133c2f5118908e62b6806e84171ed43db419380ce2804072c54313f903860e184db09a603840e48e7b022e045411c8aa914ea2a141d98a2b1c7e124423a8aa703261154072890281c3019c07084bd1cf602244f984df09a608b4293823b041629e45178ac7008204cc041820d111e150c2598ac302d20fd42d2835b0c6615ec05b420b89be134c116823b00ce27ac4f08457140106ce26f84d3045a019c29389eb13c227cc6d0888881c3022425e8e7b00ce149c26d84d313d627cc4fc8a010476124447e8da11c7e11d410589f68103181c2d78583076a019c4f589f3139604cc11d82f9032a020424780e68113019c4f64081831e003c09980e714f20ed453e406780ce0744070808100ce02246f540e19bfa019c0e681d504cd02060e380678102019c6fe8a448103149c18380808113149c6d98067007a073c246801d051e361c5238a41149228f451f802b05b201e40bc804d0ab219dc2ce80891c8902060d982890366038413f8dfd00ce294c1338a411496292451e805906320a2c08d80811c7e287a145c17900f2019c01e806f0ad6199c2d0828b143e083422881628517019c71f8e9084ff06cc13f8289839637f4133427f836603846fe82bb1c52019c5298a4b147a09fc02c8067148201e455a8e908367074c07081b31bfa019c2938a411496292451e807902f20a241fa837b06da287c526811b041a0334706428980ce073c51f8059148201e40408a4f1c6e173a0d9cdfd00ce292c0e981b284ff044404083ff147106ce142831501c2019c5208079147a05e40d9827f07f6293213fc52707ea0d6c033803d05ba0b042fa86770ab20ffc02880d5147106ce0338a3d02f2073c51f8133062a016403c803d010201bc2b3856b0cee199c2e085a11d5e079209bc2f50fdd038603385170a4e12f40708a45076603c400e8e8f026e03860e280670a4e03840d98db30612292400e80f0836712f46fe81c304cd038629383070a4e03841fa835b057612f426984dd036637fc73141b3857638a4033803d14a628f4525826708aa0a140d982c9147617f409781750c6616940b240e1897a37f4070426780ce39ea096c0571cb903860338e928113113452840879c321562040c11b023e28cc6ff8a4e80cf39dc033807900ee020409681c5011203840408527010e0ecc53a8e411552124474a881c832729d41d9852709b6134c23a8aa708aa2702043c52701c2021c044c06700f2020403b8089025b0edc2a04089826e019c03b82f1010202242294081897a019c03c852701c20204549808784761f3c03380e10a4e01143a6406780ce37ac0ea806780ce021c0708527025a064c6f7826704fe08ec47e84b5159e0ffc13d8a6304d2232a13fc0670326149c7428db31dad064e0e9827f025a019c036803d0a4e064c1448eb714ea2ab4553817907ea11141ff837b06da0d6c5158a3101063b242b985790cee195c2ac85a3009239140158443075d0a260c9827f025a021c070852709be134c11d828907fe09ec14388cb045a09a471f8a5c85130a2429380e1025a08ec13f8a7d02f21f3a144c06704fe397c0bc812d0476038429387ce8327019c29383151db6019c18d8315051239040c942899c822b0a13fc1d3010e2a4c03380e109be134c13f8a9711d60c5c54e83ff1c7e09ec11682879d323ab213fc067010e0c54754412d80ce021c070852709be134c0968def04ce09fc18e83191d9a072c14383ff1dae09ec74b8db31c7e08b455482691d590a1e2938e3884ff149c1d98a91159e)) (q (ReplayFast.packedGroup 6 0x51c27345f780ae15ba180c315050a0b242fb830094730c64142845505910b1e22a82c6946f020c29f4a35823e392a519c4f90a8d28be00e87011af2029a512c509083211b2511cd8f0a292886126826c885f103c2174a118072195a502c9d9046d27e65cb80cd16fd27c653383ba93b314141d3851c93a30e9415849c1895a0182384c5e704d914fe01f853e8e0f00e4010470188321bee28584e68de704c40cd81908ddb09746bd8d830a911b9e12788c68dbf103421646c787ca14ea35fc3e506a11aee283851e8d5b13c450c45f386620f2a15cc6c70be60ae432945f38d8e1ab415cc2b913f216440298055021217cc38483a914421bb2356c9f90d761bb427686ad0d8e15a2356c6bb0dda270429789f900aa014c356862d0b261afa356c05500b2276447e86ac8d7f288408446bb8be61c241d482b88d430ea44fe4243848e090a306c295059d0ae630686bb04a20ae2306c6df0dce18342cec4ad0a750ae636f86e705721afc04f86f30e02167435086ec8b3b0d44508862905e21672350c4a709d628941528a2b0d420d0a379c5f30e12147436f86e709a6282a373c3e514461bb2306c5f30c1a1c22356c9f10df5182651583428b3b129c02980570d590ae637383df0dce0ae4502829f00b2014c18886090b3a1bcc155870113a21c1a379c6bf05720d3c01b82b3095617cc384853b0c1b134c28e42b98dce1afc01b829f0dbe016402986ed05620f6c14782b9140a0c4215cc05500b2183430486170c4636e447e86f30e9a1bea157c2af00320ae2513c28f0561276e28e84d508751afe36f86bf0dda288c02a805913b623f437d8527144e14ea516c4e3087d28ae2ee8568944f1b7c35f86ed00b22894029849d0dce0a8418886090b3a2702512c3db0dcd276e35f86ed1446289437d85270c5216cc4ed4a258be61c24512829f054a1c0450fc4ab143d28961ea83250c4e185c19e86a187321a82511c3d313b20f8431386e70df6185c15083250682288605086a0943f10e426a851c8d7f0f944fe86fb06a60c841948a110de6189c27d83e90bf2287c1b284d70be61c2429085f30e121a8405682310d7d287e1c986a093fb0f8c19583528be717cc33589fc8be717cc3808e050e0e287624f89d0942b185431d842b099a0cf2508c05500b20c8419583290df61bcc1e0c3e9078117ce2f986e6941712ac29d49e986560d5a121c257048517ce25583df13fa19ac31289d90be627a402c8053140a0c4414f8a0b0a75283e0ac82049417015402c84dd0a4e0d5c37d88fd0dd928262868386940f1434113435586520d52502c4a10e0d27f627886df13fa371a500c5410b6612624ffc4e1087610e401c8291056127f64f48389072e0e4437686f307ca27ee19483528b7316742dc49e993d227e61ef86e693d3027c02a805313f614bc084858b1cb627ec297805500ae27e437d80590c4627a41df49fb93f61b1e12586c693f7027c274805500a615a42c8810893f313a44fa89f3138212b42d986bb04a215024fbc3e7079527d624e89f387c227c6293853a93df185c2ea49ed882a10e24f5c617067d27a626782450d8d279e2788dc693c70a7c21549e1882e105401049df86560f2247ec3d511f92776506826c93b714ec4e0c49d1381276602a805907a60f841f286fb11fa1bb24ebce5b0b1527561e9853a93a7284428949d180b2015c48146ad835e053435649cd8cda193a4e5c66d1b8d270602c805709561c043838903881e126247ec325077d17f602085fd1c8e381c725800b02c923ee02c83190be123ae14682cc917b00cc03148898586021c02645659c4e159243ac26904bd1f4e0158079030a0b9402647c384d215bc133825e878b024c07440eb878a03aa3dac09901d11d3619883e107e60f22345c08d01d11a1e146868586f60b32318c0e901da026c1e44463833604c4318445d88ba118c2734683883a139a340c299052e139a33fce0b02c919f630882b08cf71f0c0ca467983de07fa33bcdcb04d519be25f853a8ccf12fc6d24665814e023c0ff466385020b0232ec4b70b36169a32dc0390561196605e801d0599195e30882b48ca3112425b464b83f2139a324c01f0565191e09e815c8c7f0d8c05b463d86de030231bc28d05a518d61ad844305a5188631080ba8c67178c29946319c660642315cdab085d188604a82008c3f0a3415946198a66178c136461185260a44273422b817a1434112422384461364115460f8082380207dc04101f5182e08a8a0e8a9f010c2a7437f86fe0e02303c0571485181602c8ec6847b016411e4603821e3a7202fc05300bd013601e804c809300f4024404f807a013a025c03d0095014601e8050885f13ac21741638082058a0c8c0570321039e02a80e6858b010c16242c380860b0a160c04305810b2602182c8858f010c1634169808205a20b2c04102c9059e0208166816f00fc05b40b1807e02c2059c03f016502d601f80b4815f00fc05742fb80b20bea1a1c4ed06850d062768340867f13b419f419580ae0652180c0590601145627485148a3313a428c433d89da0cf2218c4eb086110ae275842a885b13ac21646018cde198a2fcc66f0c3d173633785cc8afb19bc2be45f58cde18f22b3c67f0acd17ce33f860a8b7719fc2dd458d8cfe16322f8c6771d7117be33b86048bc717c42f745db8be2) (ReplayFast.packedGroup 6 0x159a32fca9d14fa1902211c4230cbd17d62fa85e89d3700e415a4e99896613e42a24e97864a28aa50ac2a714293a560a68d909d2709342b44e439c861902557c3db049a2aba748c3db0a8137de20884b31bed3a3e28582289d1b17a42be80dc86fb0cc41be4a2b89da28aa744c05b02153a1e30d858101b93a162768397090629ea741c125143538f62798e3c955f0a9c25084ed0ad214f455785cf0bea0c440d18a989cf715042d98e7a9cdf127c7374e7b882212cc24a49978bea2a6243cc879094e1294433487990f212a44cb4e6f894612844314e6780ba15a42e783109ccb0f7c4c44e6187be246272fc25904d939660ec81ba9ca7128424f89989c8b363c28c4e438bba0d0a720ca1514f1107614d841c9c7f016c0e04e3d88ee145271dc295060938e6207849f1c6f36ac2164aa5881e127c5524e35891211f44104d6d896635b2719c4fb07d2395a717c1251c5935a612a8d689c5b09646b44aa39546371a481c49f120538a627e82590a8d13362ee86408933133426184c5093218a41df44cd8a9a280431184cc9c1b0a6c1478438993f327c3474e0b882638026b6c3e91ad93806281846a9adb0afc6b6436587d20d926ffc33509cd37ee19a80b9141128660508a188aaf155c6e34df7857e116224dc4110966126a6fac257120135a64ee8d7a993f19b45144c758ace19ac5144bdd89e236425d7c66b0a252ae62758aae939f273c2a34aaf893e103c5004a9387be2a4a376c4fd0dd929ae55c8aae94d329ac5344a35808228d254cc49f175d294e1258d689497010464f4a4998ea2f721dac119076918161f28a98858f0c74163436586460d921e0c327078108f618c860484270c5411e41418282084a217c49f085d28fe12c8dce947b024c05d405f80e2017a23ac0550a4e01645258db31492015c51f81cb147a073c52984db09a611d26f8c4550a9d133626683be88eb115423a82b89bdf0db447545538aa635fa6f6c3a90a4137ae14f86be9bcf0cac35f4de38b7606b2646c47b029a129c36f4213842605c2502c13902e122261398a048a9f22242a74c7b826605a2373c24b0dcd2ebe153842e94af295c6464a41975e290463d4de187ca0d4a6e6cdc507aa0f6c3bc4dc587b21e0a6dcc50d0a160b4a6d0c2a7054a1fa205ace0f016936561f0832b079535a61ec8de09abb139c3088d558836008210ac08b042a02ea699c4a50855345e22a816499e307bc102433d87aa0c9419e4c0d8a8a360c6e3412f825e3032658c3c701e114fe087807b0a7d2ebe07e80f3175d32a6200853a994b04741b180b0993f014c03a85708c0708343014a9789562a5a634c0c918d131e616f8bf696af06346bb4b5596aa2d5c1718d3296ab0b7416a8b5496cb0b6c1708b6497bb2f746aa82e71aad2f761718bdc98eb0b6416f82dd1ab93166099860e8b87155c514456b8ad6170a614c1a51b25308e5b882d516d530360b9860e97fb032c087812894c70f545314bdd85ca35a25e8c40f093e10b25e0c41308752ee627084d507052afe55f8b3e88e71034215446f88e613542374bad975a31e407c8bb8975b03f40798bac977b13c42a24b0984ae377a51bc115146d2b561f1853a95a72b4c5748ad101ea2b9a569cad315aa03e45844ad381fa03cc5694889802600144444bb5895610e2540c4a715012ea6257853a969f0c8c19e4aff82e605d45a64acf989e2cb40648c9e959b314c0648ca495970ca41c14ac996b2032c57f4ac782d2383c05b4ac584b2373c561c26b1583178c3484abf82e62d3a55ec20d19652aee589817b16292ae60be818519412ade6118aed02fa305a55ac4af02b228b40ff4ab3882611c243ac11110e9153e2a7816495630a0416a82c0955f32a40bc8ca6876b0ed40734aad822a020c05b465d823602da0eec059092204cc0ee865d02c907760ee8a71832216dc2cd84b683bb077453884b69557277428c4aa98c2e17a2384c1250e112a962a085b3092918a62d9862895430ca454fc50d09cd2a6e2528a9a953b103c2154a9b8546120c2154a9986560ffc20383cb0d1627f2549c25115252a5e2098438952b173c3204a27887610e401c8a26952712a402e8a918a822a3e2d6831286fb14341be4a8d83e6028c102418f802a063a545c4a7049a05340ed81b095132cdc67d82d919f9116e259845a950f33bc67f84911a0d19fe33f804c8c270f740508612950b17d42ea4a838876138c0ff4a81829a10c253fc5030a3d291e1d38a4689a3134453ec5dd067929ee2b38a798cd6146253bc5330bb639fa53ac3e5074627ea538c5830add29be60380f5170929b64e5853c94d7068c0cd8bd094d32f040cf8cd494cf103c2164a658a7a19b44f34a63864a0cfa52fcbe716fe03d45f44a5d8a023712309c323071e0cfa1b2c3dd0a0202b41c780a106ca184c19f4a5b831a0bd468b8c59041a33c252cce530a8d051e1248146948b138c1024a439486291252ac4f714a9295e61480f917b9290e5218c0d01f22ed22a8c5510d1d29165228c7494ab08446e38a518aaa19d2527cc8d196203d45ee4a4d848e13dc0f682551b99291e282852093d727ac29e4a2b94560cf24e9c4e913a529165fe80fd1751290e07980f5171d290607c8bbc88530b940c184290fe100ce0198060947720243fc82a30fd5051e251818d0a9a396c11f4145828a)))) (q (q (ReplayFast.packedGroup 6 0x22c05f486587360f74536486387ba02841a147a790ca1e9c43185031f0d218e3d38f8710ca1e9c4e88863090e213a4e8c45308263b1454b84ab02b627447c4c4b9098127460e28471051a274416648658f4e2194240884e9f0f21a4244884e9f0b106416584708a8b13cc2598544853713841e7829b06093a1e74383429cbf093c72f4f8389ca13641c04f81845e37727bfc24b0acd3df6274824b07be31d27bdc22f0cf13de601c8b049ebf0e347af89e69eef11542248d3c8aa313f42a88dce9eeb271c252899c8287050c0b84ab186362ac2142c315050a0b0231fc11d0c7d3dce031801906052fb606780c917d9313e0648c4e9ee301e40264f6f845a094c2ab4085810a01fc19f4f6d83da083a735ce6b00953dae6d58d329ed303140618b209ecf0f744e94f6583da09541074f63895a07ac2604f6189ce0d1c1024f5f8cd618545a74f5981863d6224bc49f092d2a7624f8a9c9e670f847994153895e054a7aec08b01793d6e6d9806e945f007c5174a1789d2285a715c03f1c551f0e08887c29eb3043c7944f578b46157c024800502c928de02a8a3694fb13ac53e4f5589d6159a7a9c3d70a793d4601b8db7014d3d3e27a83950a253d3601b82b093bb277428a4f4b87b20c94050833f1b86294a5b7ca4916d22dbc5bb4d71817208a26b3cd711ace0b7c5ba4f159e1e3c527a4c21b09cd3d1e26b84d901393d1620a82ab08713c2678484409e870f5474b4f41922612cc48a4f3f819e030c57e446588ca139a1a0c32506811cde12b87369e7b142c2384f3b860601ba0a9c41702a610ea766c50d1d99342e6758b7702ea342a79cc1e703813cde0f787009e6b06340d54f3387e617ca175c04705d537fe183806e9ab7066c1354d0f85560cb41ab4cd18952128c4764bd38a1237fa5e6cd5b1a8d2f0e5e18d0f17a6068c66b4bc39786066c0d28bcc97872f0c0cf8cd09057096412b882a9e63095c1204d5f9cee01ba6adcd5b0a86357a54fc331153d3cbe77e8ebc9e5b07f41108af09e5700e421c4bf3895610ea09dc13b032d2c16147802095e32c146098af101922fca794c07f0161311e0f581c0960b2c7c58280cf188d2c7e06180c5163d3c9e0ea84c09e4b07ac0dd81cd04f51236246806e9e4702f41144f1d9e3a3b3e78a8ece9d8309347604a7b89d229ea790c24704ae09b278fc2471cfd3c760f78a9e9e37092473f422b8456088a5b7c2d716dd3c6623f88589e17142c78784e6978312ac0ac8bc0912322447854f1784ae220a3e3c28d1e25082e3e3820a9e2b14346ff4f1383e207cc0104f0f83ea3c3a1bac37506d6139a788cd731a9e150c6b84f0f83ee00823e3c25904ba1f1a6c2c4f11b093c364828257128930362788c0c9e17234c12e88a09e130ac420a843a9e0f2a3410281f1004134865ad8d2102f23412782c50d066a07dc2734dbb840e08140f78236910f095c4434091806e02441584bbd918e097444a489184b2095c448409183de1842047c08f0122139a5a4cbbd19e605f45a44c9f83da05846dd4bbd82f6061459b49a5993e2ef21c5cf05134a0e641c5875c9e0b249c48583930eb53c06780838d1e020e6c3ae49a58eae0e3c48645f9934a17e41cc838f12d51cbe397839707361caa397c851073a1cba781cf03072e0e6c3b84f0392be0e743c24781872e0e743c049a393460e5c1c689689347257c1c889a29e03242c1c889269dff0a9476c4efd8a1211b24d2c9a50f0e0e4c4b045f98ee60e2c3c745018a020c9c17a83d707d236fc2fc83b89df702ec1c14ef9921a224c05687569537103c54d4dbf87d236fa77bc3e7147d3bd6285846c9b7f0c9c6df4eef854e3bba765cecb0a993bce11b81fe9de32b042a34eef854a25526c4c2a3090e2a02314c6291b113bb60f4827c9d770f5c75d4eeb8a12139c6aac4191aa93ba675680209dcf00e41598ee5803e05721ddc4cf07753a56207849f1d29155e27885569c8b39142164d8f893e363a323c0390c8d3a562428e949c8716ec2f34a99854e390c54c4ee3894e127c43f4a67829a299c28c464189d619026c7c51314cf363c5334a21849a18cc5104ee184b209aa2bcc2390af20fc24f8c4fb064e0fa44f885489dbf096471945bd890e011c2de8a809bd3141c6f44edb818a316a24bc40f092d3b666d58a9c9daf16fc3214ed58c521252266c341099a2a724cbc57d0bd119064cb853c8b7b19042de82ec9cdf184415948799cde21e2423c847029a1f82769c68105a538e62758e38867b0a9c19e84cd0861197e153865e9da32aa41a14e9389463a4a6c2cd851b8d3b3e1998d969d9b0ccc2734ecb8c460eea764c4f912cd3b1e209843c9d8b12ac5e0498789561102436c987095212844364987930e128c42f4ec3802e007c15846fb88261bea405c80b08fa11fc3f5480b92ba12244054d9f9c22367a760c1db04d53af6166846e94db13a45364ebb8a9a188c6c44eb9851e0c1275bceb70942128c4344eb790fe12a44ce4ac39586151a313c2cd08e117e62fc86269d6b12c42604eb383b6061a758c4b908de3abe0e284c09d5b142c20d84e69d57120c3ec4ea987c60cac1a889fd1d4f0a3c752c037056529962748a649d4314242734dd98b223762097c07b025d374e6e9826c9d3f142c6ae4e9d807200d41ab49a993520f5c4c24a23893e288c54e4a7d894e) (q (ReplayFast.packedGroup 6 0x169c2cd8651092238ec5ca426985ca04a6167828d1721003e22481d51739002e0e58b8900ae07145c581d3173a00fc2f885950a862e641ff83fb17062e5c13480cb0251002608d803f041a00247258e5d1cda003c0b440098012002c5634cab838a071c5c38b8f02660834653c1691c1e2ab264bcb9d063a0c7c18c8b9317322e541f98db283bb0c640ee4c958336078a649c2dd19130fec5cb4c8780ae392a62cc68105991c1e3088706989b11345cd4c4380ae316260ec17b1735305e22a831d1c8e39b416180131a2d19fe1e38db28abb11242ae80018002002c33f454b96fe27e42a54889971a305c5c180bb012603045c0811711122e3a60bc10d147a2e025f4c37b178f150c5cc428188aa0a0418e82c8975b07fc6ee8ba3806a029a5cfc18502fe33aa44ecdf51285222e445889b04ba2332445c25904ae222a446c89d04b222321b8c37106d2139a59ac82b105a09744184b17995a2c5c0668c429653033406980d517d12c9e59381a303362e8a593cb9f033e313256ec07f1c5515760be855c937726ec2428812858312143f7401180220b0256ccad919ba34140ba8b5a95b32b640be817716512b666628183166d15ce2b98b2715ba05ec56c4b2782fa06145e3457397aa15cc5714abb969234821e1c3c301d91cde39b873894d729ac55d8b20964705dc0be8b32957b2af4575caeb193605f45884abd98922af46534aeb830605dc5894ab7956e2bac579817918392bae60b817b15d5053e0a78b35175a2c8c0a78b35175a2c9a641c2591e2d2cd60a78181030605dc59a4b2382f62c8a63fc101151531f627d8ec898f312944274ac58eae2b1439d488d84ae223263bc3dd07be2612638c4a11d75317e1948ea098b70c8c1c6833e989f0c94050833e984b35ec6e08d7695f312ac3634a4194822be21dcc2f509423b541dc4c1782fa061460b4aa589d62a92603c4d909c611aa5fcccab019231725d9c0c5184929be5378bf897632ec463880f9180d2eb60be81850306330a5a1c0f917652b9e5d68ae695b72b6c5a18ad703362b725a1c19f03462c9a592c3e1079d2b6e56d8b25034a2d0a1e8c33107a130f626c81fe987712841ef85669873095c7788f20952b01fc08e80b0886307142364313894a0c4c54a8430810f021c14240498ab2012261ac49f1db1307e12e88d893bb13dc4ee4a91894a2a42609c50b0459300e27e825d04962962600c1d31d5d2fee706830497eb02346584bf184aa091c6cc4be786da114259fc2491e69192600b8648966307c40ff4abf895e10ea528cf15004115ae12e84f708fe07845288a2883c305847b6414f829e2afc598414f829e05e40ba8cd8829f332c0bf8cf6826306040b98b3e805301e40988029033605fc0f0856b029d2b562938ad4891b1234147806e979729d41f283a3006e0d425d3c25d03da08fa467c0fd01e62e9a44ec8cf04ba22725dbc31d1be12eae6bb82551ba92c3e1518d3286cf133c1b34b0d89da0f742b34b0b961603e40798bb696172eac07e8c7695cf2b9c5c94ac995922e1a57ccb97180603d46094af597fe03d46074ae7982203d46004ac997f603d4604459781fa03e463e457382f22f2a17fc18500a10af656480d50192317a119c23301aa032462d423384662bf207fc0ff01aa313a119c0cb169903fe59680cb15f103960bc8f5680e7020c0584025824203d407e80ff046629d44758573004a0bfc60182dd180100962b980ff046629d447580f501fa0f941d483fb004a300416f8c04804b03f47c880250226043c5fa40259f2223ac07a80e501fa2b9c0128bf506362fc2012c66f004a23ac07e807304ca032409485971cd2012415e878f091230e418d8c34857b0af457a8185183d2bd661c836318692b9e7c888eb04ca2b9c63c8bf095cf00f40398053019204a42f885948ae708cc09080f501fa0f9457382ff07f63ae431842ff87ca2f9a119c3e502420d34204868b01fe01cc07a80e5046619bc01b805304ca14ec13e8e7d0ae62bd408781290b2e16547348b0d11d60bfc5878b0a85ff009461d82dd03fa0bfa61dc0250092321c0bc81d119052c3601f83f31b3a07542f884ab192e0acc1468c9519260b9c5854af598762bd41738c3c8ae715cc58680c918752f9e20480eb06a508ce09083e501ea039411942ff961a322417f8c7e961f2f9c16e82db161d2f9e58682df19310bfe0bf804881cb37f407240ff82420f945f3853501fe08ce337827a81ff08cc0518be70a6a0f94090834d01ea03fc337827d01d2099411a8e7d05fe1dca07fc1210812094c24e83e701fe040472a4bfd9d520f3a5f3c3e5046603d434580e50a750bfe2b982fe94bf0094025457381aa032c57a42ff80e62c3461d8025021e03247358128846703f41f282ff0a7615cc6f083890466127407f810114c915ce090807314ea03f407a805b04ca0f941a2832f081203ac5738c03004a0354025855f0ae62ff405e8a5e846729d407e80f502420f947cd83a9046610241a980c1052203ac1668c011f322f9c60183610ed13e6e256885d00ba25527cbc05d0e693cfe00a8f9697db07b41204aed97da3cfc5764f9997ce03245734f97803a0aca64bc315063a325a7cac4af08713e4e28280c09f23024c05e4f8f852a0b4a7c6c1a71f1707bc11780350401003600680130c1d3e1e25681ba93a3) (ReplayFast.packedGroup 6 0x19445c580e50392070c05b8b9d171215d43268096815702545cc8093172601045bf83611911002e0e28b8b0ca201045bf81d1171e046c005409780262e040498b93075a0f1c1098b94812b02545c381d1171e02545c381c5171619440208b7f023a002a04ac0951716024c5c980ab173a11540498b9300822dfc03e81c3038e2e245c7820d012e18fa055c09503922e2a04ac09515a1003622a8c1d00190256328804116fe04740498b9306c605e4022cc4d001b17f400682c8802701140098116808b2e2c3288013173a02545c3804101be3d1c5bf811501262e4c03e81d5039e2e3c5c4820d0476011405580e706360eb45cc83f5066a398a009c095170e01045bf811501262e4c22a831d02322e2c328801315a208340ef8b8e8233024c5c98095170e11540208b7f0386071c5c48b8f026632ac1068ca706c202ce6448b988027024c5c9831d00822dfc08a8055007e15c42ff856f1c0e02545c3845500fa38ac07d816900260b0c0238ad0812b025432881c51715025604a80b30036072c0e881c517122e3c5c58119015502ce0498b93063a074c5ce40ab81262e4c0208b7f00aa045403e8e5d06c22e5c1b18b99007e08ec3e183fd17050256020809301be074c7a38c0708d6138404e409395a2058c22180b300822dfc00e8095170e08345c7809300d204740558b99039a071c5c48b8b026605e40b28e1d0ab20144166836d0d0a2e6a049c04116fe02cc04a8b87041a2e3c568809302c6110c0efc1c7039a2e2c5c4865102f2310a04acad1012602cc0208b7f007e07140e58b9b17162e240e88651030a2e3c08d80950bee09542e381e48127024c0ef8b8e8127058c059804116fe00741068b8708ce024a0efc01d03aa024a0eec35b059903960208b7f038e2e3c0e2820d170d02ce56881dd17160074166833506b60b3c0208b7f00fa02cc1b68b99023a02dc6d780e50192101c5c140e58ca2110c0208b7f140603945c3846908ce02645ce8b81063e28da059c1dd1716194400e82cd066a36c40208b97070227e40598daf0abe2e6c17382fe816701045bf807d06b60db44fc80b2800305f400080fa83bb01045bf807d003a07140e381c3170e2e3c5c482cd059e0d6c221865d012f383c63d4095812a2e2c04b8195838a2e1a04bc04116fe083409980951716046c02b803f00fa007404b85b11c96065425a811783922e7204ac04116fe046c02b803f00fa007408b8b95012a2e1c10680970bbe392c43a831701372e0c1ff8b98812b280c04a8b810132026c2348163803a0b3a08bc0951702026c04c801d1406045c5c38469059d045e04a8b8100822dfc08d8057007e01f400e8133041a025c2d885df1c9616a412f81db0cfe124c5cc85a307de36bc32e40979c6239b405b863518f502560208b7f023601f404a80e7075a025c03e804116fe046c04a80e700ae0eb408b8b87041a04cc01f801d02c60b4c1ad8e5d155a0bdc33d41638886077425c8b9c822f015c0208b7f023600fc08b85f70b06074c5ce8163088636cc5ca8491096d058e0208b7f023601f400e801b05a60d6c72e8119841205c208bc1d3173a0c6404bcdb3172902560208b7f0236015c01f8e23047201145c381d3003a024e64b82cc808b162413385b50b0a39b4099820d0c0e058c0ed8516808301f400e80931702015408b8045173a07240ea81cf03a62e2c5c78b89170e194411d8041012a025c5c98ccb17320c145ca83b5062e385a04bc045173a074c5c38097039e2e2409981c9171630746268164812f01145ce81d3170e01040498b8103aa2e3c0e78b89047607245c58651022e015403e801d0b3e39b470d8cf71c9502560228b9d03a62e1c0e78b89026607245c5865103aa2e3c0498b81012e0254501844308ba2e4c5cd817b1a42077c0b2404582322e2c0e181c517122e1c225859f008a110c7268be715a10116225859f02322e2c0e28b870082024c5c081c7171e070c5c4823b0266045c02a88891bca0ddc5c984551a2e2b44022875086ef04645c58093038e2e3c04a801d05a60ddc5e3444b81262e0408c8b8b038e2e3c0e18b89047607145c38133022e01f400e8e4f1c360654073849119b9046604b8095003a006c5018119170e112c5c9846905a602e40b8444b82322e1c3288ad108962e340498b81012a025c00d821d08ca05c2225c1851735046660e865102322e6418f8ad1022e01040498b8100aa392c723856f1c0e18f45c984551a2e03ec009820908960b2231ec1170c7a19645cd83730d0b0b9c5cb463d958e2e6a08cc01d02320c743428b928233194456881170082024c5c080551c9600743428b9308aa305c07d82dd041218f45cb411781262e04034806d0232045c5cc8b8f03aa071c0e88b9d15a22e2c5c381791a662e4c6498bb69a67003c5cd4d21822e01f400e823b188633de073831519bb0eb41818b9499970dec1694889812a024c18f831d06322e645c98b9506ee3e3a234c46108d2139a232ca0308be2e7418e844300aa2e6c16f88891c91117e22f8464994f0d8c22a8ca6998705e47b84cb180ee035402541678b4e38742ff85590586001c02740b5841a02d40b34cad9c0e31ea5f3c17d17352eae1238baa958f05f42ae465180f22b422cdc3e506ad165618e831f06322e4c5cc8be71729003e0e681d117122e1c099800f02ca))) (q (q (ReplayFast.packedGroup 6 0x216423d885313a2058405682811bce19240b88c54850320bc42783df05023b7c42a42c58e56027c1d48ddb105e2b5442a82bd107e0b0c41942bd846a0af2161c0e30496049412a8a5313ae2fb215ec1ff09b21482144c3a90a490a064278529098a130c42d8289057a215414080e310650af6276885107c6149c2758a0b10ad0a0617a8280851312c4275885709d2217425988590826140c23684ab1d5d0a06314849484d30e941444215865227ec1a8803705660074149828f051a0e0c70180bb042a01bc550426783de3c7212fcdcb041d096e0f68660848300242364213893e3bfa106cddf0d1a174c31283bb0481077e2768608833f067c0ef87fe80b7016c5938c4b034a315a0f2c0170036029a0efca3b033e0a843f841a1806e195a0cfcda11475066e15384cc832b07bc0c4cf371dd105a62568ad482cf27847ca416582b23c1a0b1c1f3017d013629c804d145a0812096c64b0a3d04a644388968237046c0948b1502ea3282094c17f02e62c4a08dcc9d162205e464d4119803600540ae4117849629b207dc0fb1a1a33b40ba8b7c81f72c8c5a081831999039e664817d165d039612a812513b9035e522843c816f3e2c7bd40b5824a09b42f183df0a6502ce0928aaa815f146406b857f0ce502ae242814d094e076c2168e450c86178c2d58a1b01aa062204dc419059611aa04bc1ef045e09dc04ac1c50449024e1ee80a113d500160028bd5178a066c5e7406d83d609da035cb7516f2150c5b04051857a2c5a026c2ab055a0d3c783404984a212a47334045895e10fa020c21106be373a011c25d03da02b41ca8a54802706340f6825d049208fa007cf1b04ba037c4fb8556801b0964760400b82ae0294102400989c6135411240078e6e096412e8744800b001468881a319b100160d2819f19a5000e09c87068003001c0028b930002000c5c38ad102f2194401e80091736073c5c480570016392c6218e6908861f4c094400b801207540054009973600245ca8059173a00145c980070002000c5c38ad102f2194401e8449001e2e3c00588fb01f609642e081e480172e3c08f8111013500260028b930c1a110c0018005172600045ce800b171e001c5c38ad102f21944228835b00122dfc1b9837b172e2e6408f8b9b05ce1572005c0051726001c568800100062e1c0bc8d32800f00145c98007173a0c645ca8c9708a1001e0008003170e19445688179000e002c03581d5171d002e0028b930b2a2e740058b99062e2e5425c860c801716545ce800517260db425c82d0800f00145c98ad10002000c5c381790016280c05d80bd04120de41b9837b172e2e6418f8317173a2e545cd829505ce073c5c484931c3a156466187d300462e447878e9f1b350016005800700da0012003cad1000219440018b8702f231340498b9a800b001476e800d0636001c5cc400d8002000c5c38ad102f21944022400795a2324c0008003170e2b440bc8651176e2e745cd81cf089a2e2472685a71c3a17fc2ac82c5000e330a002c00100062e1c56881790ca22dfc0028443001a2e745cd80930636004a006cad10002000c5c38b7f02f219445db831d001a0b741b180b2800b2dfc0008003170e2b440bc8651007a01045ce8455063a003415c860f01f617c400280ad009101065bf800100062e1c5688b9b089a0ae475f801397320ffc009400383962e240e98b9d000219445688b9b030a000c5c28463192a12442e28b951cd23ae43e98b90800700045cd8ad1030a072c5c48651001604e40018f7917220b943e985610082171c0f1818d0f91010656881851d722e4417287f4800704e40008ad1030a072c5c481d3173a002c5ca849100821f4c5c8803900420a345c982df0fe900065c58b9b032a0004224811680032b44000817d032900060e48b9d15a201340e28b8708de070c5c48003038e015c7268b8f1cda38742ac809700a202545bf89f9023608342ca8000812f2b4417282e717222e5c6f78595146a2e62026c19503922e7456881c31712000c7268e1d0ab201345c9831d01250136568826915a20134015812881270b7c2a7406b96fe046c2a5400395a201dc5c18651171601ac00581c9038a070c5ce8b87171211240be8e4d0b4e17fc0018b9305be0b1c0b3835b017a024a001cad10ca22e2c0e48b9d038e2e3c001809580162fa405e400380ee2e0c5bf80030127101c4fc40038ca22e2c0e28b87038e2e3c106817d03922e7422481c31712393470e85590b4636bc03480b5015e0d6c001804f05ca23ac5c840418ac2171c2ac803d038a074c0e88b8b173a2e3c328818511f6096c0f2401383922e0c5688b8b03a607545c38603171d002e00e80931726004c5c0800b06360c545cc8b95078e0c0a005c0ab00162e1c0498b9300822dfc04a80b7012e2e7422a8009171e071c0e68b8b1712307472685a70bfe28e41408b951b3a2e4205bc0ab00162e1c0498b9300822dfc03e80690ca22e2c07281c9038602dc5ce8b890af6115465640978156002c5c3804116fe01f40ea81cf171e2e2408d820d02590256055800b170e02545cc8013170201045bf807d078e2e5402c809701ce2e740ea8b8f02360682073c09700262e0404a8b99078e2e541d680ab00162e1c0498b9300822dfc22a800906022e3c24881cd1711025e0558095173201045bf807d00d2) (ReplayFast.packedGroup 6 0x22bc48b824b171a04943b94b8b84ba360472d8b8b1b9d2e3e2e585510ba62e2e1f38b8b17d92e36306852b07ce2e2e06f8d949207052c4818a8d05de170253bc0e307b229da3f1c25d03da13c43f18d7b1ad219ac33486750dda044c2e98dc90bc60c7c5d3820f142601ec6214b8992b60e6c3b64b8791ae0e6c3a34b8581c625b25c1c4fd0ace395c2e5868d07ce083c108854702be02a4258886a96272e0c5c2839b16252e163ab82470e8d2e0e46b824712152e061ee83d912b12dfe6418893190609744614145828a065a5bcc1db06fd2dd623f897296830e5446c405b80b6033456d4b3f881e245259cc3291dd52cbe1ec83df12992c9e1ec88da96470d5c52f832f065a055c0a88020963f093c12588c2962f25c43b5839512c52c4e4718247122d2c467548594946b04dc3f4464383ca08122d5c14d191a076c32185ab1469274e127812504dd04de09b87f4816b093c05a49cb89ea0e344e54631849e094441f44d187aa0f6c4a64427894a127c4a9442584320302211c6310799108627a832303da10942118421084e1342212c4f50646274c289866b0c2a096c2128b4e961f12143e44b0383de3162577c467175d29e61cd8a7895cb129c63c49ef81c613e44f78bec95af13dc43a4ad1890a11dc3f94a7988ce29e2563c061006600bc1ab4ac192c23bbc4bb4abd854e242a558c16d1de913161ca84c494bf297c102417d99f22d4c0be8d30846708cc1024aad814e3e02049c32501252aae2788aa787be21d254fc0a7040927a611a8524846713946f0417387c627a208dcedb184103fe08d823301aa032c07f817315f52a6656d8bc3019a016a548cdbd0752135c6f04a6f845a13941c14a61894e288252fc4e506ad294e57b80c715d1294612682551ab635da522c17f02e62ce2034c0690095108e2118a2a947712942068f6a938b05fc59d4481947612044e2848712f51206240847b12ed28ee3fb882508f2209a51cc4e309b211c40e98c06946f235424188e8946b11ec6ba4a15942a29ba516ccb7192203cc6184a15976203f40798ba4941b05342df85b49407038c48749fb81c627c24fcc50d07062ee426e84e513ad24fe49c83e9127d27de27584ed135d27ae1f2835893bf0f6c1538a9093af3b3452845f789c217da4d6c259049e18624cac3e107e6181a19cc349067126162528dac91f70afc573419182660642444cbb316a521d62748a6090d736a477e485592a2261415289948fc735ec6c18e288fa7358c68d84911ab11f0e089811d18911e061c8839710d51d466a18f771a091cde1ee8e648d5b3c3c7a443c39bba098a075c0eb0d160f0c1a9468586ba0d7c631467f89b2138c236467b9dc621ec25189c68cef129c25287a684bf097c136466184aa19dc64f465f89d630d2295c2550a5519666ec8a528b8f13cc23f85148af7095c31f41e384aa07b427b85cb0bce19ac50b821104da09ac7ac807b0af6171c0f1465182421862326c09f14e9192e57780cd17dd19060658ae48c7f09b431eca0d145118d605c809c8c5318a42428489122118a675587e28c1f0b3c5dc420d81c60f64106460d84b2374a304c3290d7d181e09584088c07048473a45fd81421ab211fc23f14e917e612a86188bef02746aa45f184aa2fb22efcd811465171660a8f6918910eee1dd89e685370cc414d85f2847f1a2c799407397da08fc0398e0f1c99170607483ce813302640774467894a119a27cc3d5189d0e0627c83808b6b128c59f413182fe04c204dc509013506d60da8dd08b6301c452f45a983d63e1a2d3c5091f09168e1ae8ab08b3f12b4623459587c6277a2c4c3291795161655385271eb5160e0f78ece8aeb12b479244d189da13422b8c4ad1e7115be25286408ac313ec6df433d894a0cf22aec0c7163d154e1238f308a9f149c54f4309861217e22a5c1f51d5914a62418e348a2f0a3414b835689ff00d46eb4073822a01ca03ac075185113364068485135908561d28215091d131605680ae83c313fc0f044c381423a1a0a4c16d029112de1f28214896b13ec12b8a131582152224ac3d901c63b2a249c1251e41119e1ed8a14812713b4049446589d231d2231cd9f0d7d116e0a68ad6889713ac23c840d094a36ac587443d87ba02842a98c5a87df094429e43bb941a3c821dacbf916a50e06208845a86ff094402e83df1b1a06c21bbc4eb09da256a18ec1591b750c2618483910f010c2618483950736255a184c767071a1da2180c0571c29016e02d8b2717410bfe19583a307e63ccc3a6828f05370f141bf42818706022c77d41438592050a0cdc2f9061205dc1d74143858a08d40a187a51c221cac41f882f024a053c0e3812b1579050e04f8281058a08d441f885105fe146c0a18ec51c2208d418e809f10a220fc17f851b0286216c1c4872b03f61e94417830109ce11a40cd8eb1064a1a2c29c829b10a90c767108b3501c1066e04f885110b6215c3d2819b105d0c0642b8851013e0c8426e819b8342213c24f83db054e2a6432f8183160602b44ec885282871e9442c8c01093a14d4255814310ae213c42d832108f60f6c0cd42ff8e5620bc28e85051f2607444298259071e02b463242f7994631440648b36859308c433c4281850220fc163c235058b07fc26c851e85030ea416287a51bb620bc127849d0e5612ac229885704d2)) (q (ReplayFast.packedGroup 6 0xf9c12086290a1611bc77e837b0816136c11682531bbe1a3428884e9038e2e942608b130b3a127439780ab0acd13462c4852a801305bc1208389013618a4274800910d63bf418282190816136c3a684d107a62e940ec81e710f218c46cc82570a7e0e6c46b44d19e060e2427484090b3a0484333872f10f2075c126818b0156159c50085e7143628d2055c4d10a921fac055895a8483122424183971011002604d8efd1e06002418282af039a09045a4819f1a2634d42488d388a933714268c39709a114fe3a384830e9d14ae159860889170f9c1bd8f6e88ef13fc1ab44638f0a30ec3ba437d87e60df2215c4a906fd1086051802087e3076c50942418a16071c0e48240879b05b479e435f81162902199c08b04510b061278b0c84b70ccc775420d811a029a0f1cb771a162e7c0e28d2a83230f7c427416984a22162012c041115e06444bb88e303c600944b8816910ba129c195852707ca092c29d8f9b12fa06345d385d705e216cc48181ae804b092c12e83d901c639fc2ec8591004a27c44b5402594ea0e8c304809f0049078e4b0820d12e20f8429383dd0496078c29d859d1f363bbc4aa885d12fa06345d38a8f0bad083612581ed09d613f407183251cfe1754300840f12f90646020897703c6245c471824709d622bc12e84fd03220e2453b897107c208fc1ee820c847f18643018e56832301044bb81e3122e238c12384eb115e1b843718a77032225c4106cb9112c1078e252895483230f7412384eb04ba13f453b89ad180614f472b8123024e0c7c30b85791dde2d3a020c1e3008206441c484f707ca096c11f820d165e0cac4fe80a31d521702106c24b09d208340b48b8b15ca1532106c20d04ba0d7c1f382c10b850d7e0418b16841b092c12e84e9041a0fa453b83e7094a020c4a5423f84ba08fc4b683d906bd08fe11f8b9486bf092c5c2896d13e208344b283e70105096e1c488dd04b60d7c593823f16821d1a1afc4e906be19ac5878a2886bf2e6c2b3425b87ca094441988e1095a14ec58784dd1bd6288a0c8c9e70cd619a42e9819104ba1bb41258bed07ce2e2c071876b0046258c041c3290105064646e89e70cd606440b4883304be0f7c46a419193ce19a430e866b0c76236c470849f081e1d1c58785610856236408bc29f020b0e8c304408394ea0e8c231404183c6020c0828b8717120104039c3df07ba2522020c1ed04ba0e2427b84e900e606444ac83e1022e172c335868d0082083c71e8dcf0a8e255c0af895d07ce12c4512829a822f045c7bf4191849613a453b8117894a2522039c24b09d20e6c1c680731efe27d408b407383da097427b84e90b9619ac3468211041e28a471e8547090a12c40398f630bb619dc29941178496174c1af8e7e820b078c08289e70cd6174c1258ba71cfe038c06f81ed0cd2372427b825d041e057c3768d85063e295408e83e709d211dc08b83e10be60f341e584510642135c270825b08e210342078978822f092c27b84e91702256408b8b970842127c0c883f10b0e16da23bc24b12b62e144fa8b0c820b279c335861511ba041446b425f84a229f2082c3dd0e8e02841a182a711a9009608280250211078e45484e903c619ac29f8a2883c7220c12f88a881530f7c4514083810602a427b8b1f16fe13a42ab8389091607b40f1891108ee0f9c1068551121e08fc77c447787ca10244848605094a29dc48741e383da0e241f284f70a56078c090840907ce170c2a48477090a1a3434785d30b9a2e9c5f6820f01ee2ebc53e849f1ca114ae1f2852b024210241f380eb041a25b42ccc32b17f914ae2958b8d1709122e1f28b1f11ba230c2cc812108120f9c24588d48b3323743068ba107ce2c445934557963e279c33586690ba62e745c58bed1406279c33585d317da19a45c58e2d024a0d7e071876a81532c7c5bf88a91106224c054838909e213a41f2835f1e42048420488a307ce122e25283df1cad0d7e27485e704bf228c25283df1efd02a61dd81250e75020e041855707122c7c5bf8bb103da02a412f890b1e020f741af84a512110d7e274846508ee2e0c489425f8712078c090825f129212941ef8bae84bf0e240f18121024e048c0f6838d07ba2ebc25284a70dba1b6c4a5825f1cfe17542ed85d30cda173434885e7142e38a4584826b063e364a12fc0df01c63ccc4a641e383da13dc136863f0c1a30e4526852b04be179c23b8485063e0d7c30580e30ba60fc45d3862f1cda3932054c1ed09ee0e244ad8911071a0f744b280a90242048c5d7894f09522ecc73f85d50bb2176c2e9866d0b9a164434885e703c628a450b8f651c522c2413581090892122c18f859914952ece06f8f33170902a60f684f70c7e183461c8a4d04be11241f384b10152057c435897297632c7c27488dd11ae230c1ee8ba102422e6c5d7c4e90ace366472a868d03b20f9c714840909622e9629c84c0974318645cdc4a511a9155e58f88a9114a0f7445184a508ca14fe24287b881072e6c27b8b1f16fe279c2ab8d850cd619a433a831f0ba618546e485e3173a07b473f821100aa020c5d08e2d142638bc3b3853f01ee03cc62d4ba181be3be40718f33121d2e7658f88c31c5e1d1a5cdc8a91106229427883dd022e2e6625288a2972f092453e4b958eda008c4b24b938a4e37fa5c7c0ad03da09745c78a5c9723) (ReplayFast.packedGroup 6 0x9060048041028e182454b84ab048212c4242848916fe3612242c4f11b8e19a46c084848c133b140aa8a970072104c284865b04c6123427383350e0d151e128824f0f451216105854684e3214c2518484848313040e286da828f010476284ab001213a4138860904822294428895f11ae04ec0f6825d031a051c04489d48c132f04020424184e2010454b84ab001213a433b8241071a18244d186db114e214c46c83dd0962128c601424180120104255867704e22a5c14f86090c1e134c29d83d30db612c41208f5f183e3612120c8ad105e128c12046db91d611ba138c041178209c424480411d8a002409d84e90f7a20343d487cd04ba06340f68089028e0f4c50545c187c21702138c3970c1201047628a97007212ac33b860f09a60ac4146846f0a7612f4202827b04e209f233bc1c51f11182602085091d8a2a5c01c865b0cfa0ac424681d10b4d12161c484e9071a229c42986e312950fbe0c68c24848313a4452882f114e0f744e583ee8083010424282411711121624184850c110106004851100821f3c37684890db6110c3e886770c511f467b184b11b0a09743e847cf8012144424180408f4f0024398c51100811bb600487c1091222a2371c259049a0f6c3288bae8dc3094443246778012144433b46098c121c5236dc4f1001214440208489090601ac40488230f5e1c7c12484a310c919de0208489048201ac33b82470fc519de00487b909061f0232dca3905963c4a047c08f014d183e2098ab3051a189a0cac2ab03290df63a68e3b06f918261cd839d0fd518061ef87f88aaf1054300419588260ab42ab4009801212ac0ca83e51e8a11dc304815302cb10840b24477802a0ab423b86768c170f641ef89908c13002425581951e8a0f943178609053e10e4270841708420d5a304c4e90bb217345498f190f4917363f4847f12a111de7a2843909c2136c26a847686ff159c61d84a30f4d06560ca800902b2065400484ab04eb110421d8f0909c600dc5074195801209d420a8bb5053e00642558a2700c20654600801d0dba27fc274837f0bb22ab407485b3164a173423f857310b201744a8437f801209d420a8bb5053e00642558a27032a300400e86dd13fe13a40e3837f04462ab41e285b30bb22c942e6847f10b22a4c4a845d989d2122423e87b1152620021bfc009095614442ec819504ea105451380191e1206cc0a581d906fe27fc1d5860f0cce1b6a13ac51100121764255865b09aa182413a84c100ca075404b812b06120eac1af80bc84eb00242ec865b0c1209d46db80bc84eb076400485110bb2065432d8609130e052c0db8d9702b60dfc30583ab04ea0d7a36ec07308fa31da1bfc4e913461b74295847f10b22544251837e8dbb122423e8391102518262558c0109aa138c116828f838e3c9a0caca971d8a00e4304801d05220a3c6af81948c13104c32d45d980121b7425586ed0bb2006420a828f1e12357c13345d980121b7431786ed053e183c182874d0dc218242d986e309d20e741cd85d90b991b8e2d984e913ce2994335886d01421b8a376c009017212ac21c8987082a365a370c07307ba11f44d446dd801218bc28684ab13fe1b741fd8a09059e366c4f6462f88261b821afcf9106bd182e317860a8dc718542b3834310d91b8628584b902de11b236ec4ab13fe175c1c18bb5051a196e2558bb50cb610ea36dc1ef088a10ec79684e68d1f387c0de427184a609c475a8d848c17138c30545cd8fd21fcc3fa85cd0fdd19de220843b055a2782317c9e101163772307c60f08fe12243b7460f8e2a11f4390460b89aa23da304c50d045e07bc5d68605817223da300c4170841176623f895c80db3d8c0ea806c8baf105430745d58ef6017439845cd89420bd473d45b785ea32ea2d9c24f049609444184529803e00640ae4009801208ae2948ad10a522dd43f8406b80d61f22004c0090b3208aa1e7c32b07c609862e0808d079d08ae0f7822f1ef604647c682610455026e7c6809b0451166625c8f6287a30f141e845878a4e0cac273457981c631c22abcd791e15154601b82048a93055c102853f805e15c2213c4ad038103ae00c8a2e813707bc10c8e8b01790026004842701360f9c25883e5181a0e240758599060e075403784bb1b45117e1c8839d0e3500263148009084e026c29f838913ce19ac31d84b11b0a095c129866d07ca07bc2a48f9118262e4c22f832f065603ba2a4c62909d236541838a3700de16742a4824d163e12243d0453f87ca102458884bb03aa1336183806f1b490e561ca839d11b1026e004850b01361334293830700de085c04044cd8a16002404d816d084e0f940f78511160611ac270841908420d5c6dd8f3f000510860528420884f002428883ab0a160024157853f0c52279c2228b0316de1334055c0ab084e25d22a4c8791ea620dc3e788db1b1223e229fc2410a5612144b2838d12b514ae3f6838d0fd5026e237867f08da136c62c400989720022035c4830fa10026004809b0b120e8c2954009897205bc0358401001218a477e84db13ce167443c84cd8a2213a433582c1130613343738c3a89171384230838680d70024035850b03de05bc245846e80d70abc004860707a62e940e381e710f22f340358a6505ca2c7a004c4b9001102ae21384a1129d00260b78389013613440f7800907e6))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac2e98511046e0edc0118936810b010427b85130cd6017c2888237010a0c742eb83ef01ca0104478846711d902ce02080e50fa9021602084f70a2619ac30a805f0a2208dc059892d07ba02841a1829f156a0212059c4ad107102be4018f53103902164a084671245017e02084e901ee017c39c85190cd60214393824d18761cf2042c04101ee017c39c8511046e093c042831d0e810216256849f14f620e42c2405f815e03dc02f80410a3219d42f180851d06093c59a80b2810b093c04240af808203dc02f88010f6e20b42518511046e02bc44d8a7b095620e424440af8946299a02fc511046e0c7402f40858a3219ac2748c3b0f75017e02080f7050e093c28c86730afe19ac30a858d03320fbc0a38a7b093e128445b81250166028421e80af01ba042c042865d0aca017a1f7c4ad0a2208dc41c428781ee01042888237095a0c7444d849f1072051c3ff8a7a848b02b43d540f7808213dc28986750bc619ac288823709d203dc18e847f049e30ec14383ef0e5a076c12243ef849e13dc28986750bc604940598a1b10550a1e1f7824f01ca02cc3d084a315ae0f4c1ec8287141511fe288823701ee0c7402084f70cca16cc23f87290eb6128c7b3447f808213dc289866b0c2a144411b80f7063a199442384a30b66010427b85130cd6174c7b3847e908f20fc42183dd01420d0c15088408ccb144411b80f70a7f12ac41c43b78746041401983b700ba2f5a1c0c16107010c760ac831d156a07fc120853e8be30aac78943ef8e220fbc386453f9b7614fc3324167849e02ca07bc0f70a2208dc0208263111634c207bc86b008203dc2d98d7b0cd6174c24f8ad70be218ec3988a9b02ce1d2207bc86b09ee0104289866b0c762f4443284f70a2619ac31d8a9d053e2f4424f85b3020a174c2748a7b18760f644238173013e1d6407b88c490d712b427b8511046e0104289866b0c762f440a58dbb03fe137c2b8802f0d8e1992432c865029a210c577884090cb1f7457787da9073020436345d780821e5c07288fe8a133bdc04142818a120ca41d18280898b334441d40f783da210448d818d01ee13120b3c24f1c5d05965468167008a138c0054153895e3d140a98441055a05921ebc4dd07ad122e20985d689031354245422b8456120241bc3a713290ce620d8ab085230a4419c483189d227da282c03d1c490856282821481cb091c072458383de2eb21ebc4e10b050ee61eb83b88adf0f6c2b7481b806e19923fcc24f0ff12036406839b072e1d5a406c75b073a242a3a2c24f0e89202e12887289003094441647ff849622023a2c24b0e891fe612588c884d70e7413547e3849e092c46247d1849e092c46847cf873a0e443c647cd895a1b1a3dec1251cbd1ec66b18d6f05b22df23d3cd611ad60b645bd47899a9a2d8c16c8d48879f0c141e74781873a0e443c48a230f191cfe0058e6e84df139c30883491e9909ae1c8875c848b09bc122826a876f0edc420407580a601d2122c125000d03de07b82448ddb031463646e387ba0f6445a4367815a0d9c52e46e1808211922f8c5f101ee35a236ec24b04a21e82347c24b049e233233bc0bf13a20cbc6f04495864e0fa424a465b9b8e2a8c33581d90b1a3a240e0427187be09c2321c24b14ed18a662e80cd16a518262108dba8c0304944d645f3895a1a3c2d444f59592233c5a18c7289e713cc27a45cd84a2092c41c4599803e007400c815d153d0cc619885f307920f1471d83848b130f74730458587ba1cfa244c3dd112911fe42188c7002624b21dbc8c50026248a17ec1ff05fa08021c6c4b908dd0dfe0e881c504ed0bf608c8ba282d307c4321414787ba0f7c458413787ba1802035c3df123d01261ef8802808301ac23f8049008217342448443071a12ac004814710163d143638ad5060604dc1db406b80921664020848908860e3403585cd091205a41ef84f706fe13a424481690b9a0f7c2b3866b10b20174255876f1afe0e6c4b3880b0b121b1c03082fc809301040248489895a08ac23ec15902a62afc4c384e3082a283c01b84211e1111de1ef88008093012423e848900820f941c684ab08ee01842c244f589ea13dc45c45858a761ec4400805d05f9012602086dd08fa122402084e910161ec440085850c120a8425480491e8628ac177881b06461d34409460984a21ec22ecc3f30105166602087f508fe25e22c2c2e10bb10dfe2748dc706fe19aa295c68f03750e36020822a80d700243dc847f11550106020838d00d513461e789fc8887110c42784a110b5110e25184a912a501ae03587a685b72b9442b84a312e9090615581f1084101ae1208bc1008209042218599090600244458263095a1224376806b0c52091c3f182db0b0a1b1a242cd3b05be2d62120c04104820e361f284ab1e8a3b1454b81550a7619dc21084d314ea183a165ce7704f50a0653a84d105960a02138c3d9131d090624184890f5e1bb4411871f094613dc128839d14da0f7c3ff41478f4a1ee438a84f70dc101060208bc1028e0104762814b152e0a7c00484e9048209c43048f0110da0e34428852b16f225221c6c4e907221e04549897e84e3051c120844309e2371c33a85e304e218c4244854684e3002413884891216229442881db1dc109c63ee87bd0fc61f32120c14700820024304824113463c041cb838d04e1) (q (ReplayFast.packedGroup 6 0x97e1ef825e857b108410242418ce219a42d28dc90c3a0ba412082bd05461c5c3fe85610ff50af640883670e3d09063e082a30f75025e04b8f7b040e0b1c0ff844104820d3415e8025014a07c41ca828d06fe2b6451c842304563502220c2c7012e07fc27286bf0afe0b1c04b81ff09ca19cc35f409780da0b1c04b803908823b9a04bc09706fe0b1c1f284470d7e135c26e84e1065a14845058627004a175c211866f1575025e163806d1f02028c04b8ee701370aac6cb4097858e3e0405181ef07ca025c50584d306fe3c8a04bc06d058e111c35f84d70136025a223c6730afd11060aa82ab0729108e22f84f6872b3c4c1ca431d96aa0c721b2c3650892113469f436599fa111c683435f86ca1fba163c44106be0b1c1d58309088a1c9c1af82c71ef60094157844106be3dec0b482c70c06108c1d58309088a166425d8da4848b1e7c122870c8847065c18483ab038a05c476284b9004a2e9426083ff093a01941578bc316de1144211814703c61b743d987a91d0a1eba0f1c1e3090e010443d46038b52073c7b145758516167a220c441055e0d7c16383ab06123dec23f85750882180c13d802503aa1662301c35f058e3dec301444186be12ac2208bf309c610547a682048cff32fc5bb80c918d9180e18483ab004a12f4157859996de0b4433f859888ff071423f456b8ad62bfc596817919ad15ae67a89c5198d023e01b808e880700dc15a435f86be1b6c20189e906121114393835f0db6100c4f48309088a15ac30181f90b322dbc11780248b330b341688a970b31180e01c86030e4f12ac6d2456b86be1b6c20189e9061215ac25584bb097e0bf4157827703de0744012867f0bad15ae1af86db080627a42b54403875608d428f840309a6136450582fc8db70d7c256806d046a0eac2b5c309088a369208dc56b02f2046a2b5cc1b018a314a1afc73d0e8208d41d5830906be09ec0e8856b088a07e47c081d5174a282c36d82af0e611b6e29d8a0b0976166475e456b84f6055c25681cd00c606f21afc741046a0c241d5873d1f020d7c00c803902b6143e01282cd16dd0d7e3a081eb0e7a07140db823507560c2422281f91f0212fc36d873905a227fc28784e70cfa27845b7856b06be2bc22b5c7150ede1dcc3a3856b0e751b6e25e846f0e4e1b6c16684d5176a16623a0c73d04fa08040db87b509b2147c1d5830914811cf60fe8eec8e73180c398c5d700491c9e25e8c5908dd19ce25f8ca90a4e0c1c0d9466588a206ca32ec78d07d21e4a19ec7850f2e1e4c19e877c8c073b9415a4495849612522ebc2d116dd161600e8019014d0fbe28b87d305b20fba2bfc40704f912465a28b6d09222d9a2b2ce7704ed146601b8039040d145e5b98b4709222df2284ca49184513e639a839310e513de3928393102d12260a7847f83a209ea233c725102e1f1423380ad18d5119e40b82bf104d118e40b87c50a02207a21ec1fd0a2e0b321f7cd6f1aca124468e43bb900a1dfc434804715b5026e7bd81ef01350ede271841908360e5621082008723201417a881e863b0c7469b421389d6084a1a1c1ff040200d46d34331849627ba190c2a115250c765ac82d91a750bfe55a81591036081a135c3df123624246fb892084ab0f7c42f4211882212cc74c835d08b1051e1ef83d910c1045e1ef83d911cd03de1ef83d9123903961ef88e881670f841f9833081530a8c55e4085894220d202fcd0f14be0ab4783400f801e017c0428743073a22b2042c05f001e3c0c05484f700be010404287610a2a19a46c085088153017c042800f0f9e1dc2042c00f073a13dc0208211122a017e02f80850e72010439e84a1049e2aaa042c00f073a017c02088930152228c12780b280bf0214072805f09ee003c02080f70a2a19ac33a85d30bc61cbc5ab80071d821c4207bc255010b03940078041073a0e6c07b808511ad039602f84f7001e0e2402084e901ca09ac12785150cd6045c194828715ae0f4c0a382ff06a10a1e25184a10e59045e27b80410a2a19ac12784e91876045a135c0e504ab017c27b80410e52202c2518aa70eb1051e61d83d90ef1039602f84f7001e01041ce80e5020a110c31882ff165e21d2072c00f01ee010407240f7801e0e7402f84f7008220fc28a866b0ba6004c46140e5810a0e5202fc51100be08dc18e405f80be03940a380f7049e13dc02085150cd613a41608462828f0104072805f09ee1d6c3af849f07ba095202fc00f071214440a383e509ee003c1c4804100be145433486751b02178c51f86031cbd017e07284f700821d7c02f80e5001e09ac3ab42558e8a21d2072c04101ca13dc108c5150cea178c3de40e581ca203400740e5801e0e2428880e5028f0564119816504823bca08bc77707221d9207bc49f09421dea072c00f073a1cc2059c4a108c9021627b85150cd2372412381ed04aa084406589dc80bf045c511400f80be003c3a1889f111e04941dd400f80be010427b85130cea178c00787610e4602143998ec104aa1d4a042c05f001e1d8402084f70a2619ac2e987531e3e038c3c980238a4e0f842ce400f808213dc28986750bc6017c042800f004609540598e831075008e0208166801f017c042804109ee144c33586150ba6212c4688023125a0f7405084f9067e24f419083e1001d008e02f88d1010a212c02084f70a26) (ReplayFast.packedGroup 6 0x221212dc2a1054a266211ac2a3054a2622103c6291a5d07a66a38b6105ca353a064c4eb1c6d02de127880a814f2d8416c8d4a812b0354657406d96b632bc0648c6080c3222462e402980c200a404a806c80c300a403684df0402149c26984dd00c2357c6d980a71c2609e2053ce110d1101b6014806100da3dec053850d03de056405b834311ed02de39f8104814f00a4053827700c201b428681ef102a01847bd850d03de02dc1a18329020a2a8409e843502b9029e036802900c20a0428681ef06860714114406d805207a413e872700da00a40f4827d014e09dc0e8823500c214a4773810505fa139426c84e30d120b3c0ea8f2e814f00a40f4827704fa074411a8061040e07fc27284d909c607cc0ea868904b6041405380191e5e0b3a140c3e50cdd02562b281c709be134c04a427b9a0e33e42a18d0284e7365c7a285391a1d096e28c87c6846b3844310422f986e1bb45bb41e387620b5c17c41a5869a3d42014c1e9005105d60a6885c81f30ba456940af959e05d456640978b8a033c0648bf6805300a40fe806114ea025c13980af01f214d426d8a2700dd03e60578727012d02ce5b78a4916ca1422057c09704e62e4c04b8da5093a1014203802903fa018453a82af1c3e048411a822f0b3a12ec0598307023203c4012813b015e03e40d282e100820b9c2438491138d069615781e31b9a06943cc879d0f0e3bbc3e941e3808e0e641ce8517136103e609b817900820692057c0af01f201042438799137e24047a589ae81f3326461b80f917c902be157819f185e2f7c07c8c8e812f09ec04b84ab1e4d025e13d81e3005207f4030822f04f607440a58235023214a470481cd1c06096c1658ca9071229d418284bb0e9a009407880af00822b4c17282810ae6121c04b85d485030abc4148391161630b2057c2af015e0cf43e9819f156e165c2b940af855e02bc0cf8ab7012e091212dc0290232382411781fd00c229d411a80b3055e0094078824194822b4c17182e71459078e0e685f282f3203c1cc872480bf2b9c56982d91616000402f80f517fd02ee5e9825b0041025e04b80c5019e30fc0bc8c40812f025c60581791811025e57680c902f22faa02fcc0f05b23042014c02900be08142718bf280bf00a4030805f07463d444c3405f805208bc0308e11012d00a602f8169046a08bc03080bb0712101c3018197055e099423f81e3029e169c0cf822b0051078e3018197055e099413d847f04a6053c0cf86dd005201043e287d70e4a203c18289ef0e9a207a05dc05f046a08bc03081e3040a07cc12080bb07fe3e0a120c02504ca09ec23f814f039a180c032824083c7017c0b48235045e09942ba828b004a065c12081e303e200141738ada83e31cbc0f841e39786078a120c2af033e0a04120802996d6339c69380291a350a065b48d2519ca00a468c424185ce010456d87b283e321bc1cc8734834b1cbc1cb839d08ca09243a5405f80c2041453a822f0bb208d41408649045605c42ba814f006621e40cb81a4809b013402f41a5800a1ecc0a3829c815f32dc6348b6a813712ac21f409789162fca030c097058e02bc03081fd03f206941a5834503e212ac04d8a0b15aa36746fe806f084a02720f8c0af00c222f47738f6303d612b40e781bc834b02bc0308039012e07f4163837f06a613741968a0b056501860578097046a08bc1638a8d017e0f94030834d040a017c0f88603032e00cc01283e510f2137c475840707f63ae43378a390b2a08ac24480050dba119c0a3846480c3018416380af04660d2404b81fb014a0f945468235045e22f475c8d5f06ce282c33780250b3e108c0a781cb02e20c4c02082e715b613e2030c097058e08cc05283e5045e2a3405f80af046a11141b386c70b3a0184210828d088a282c3378241034a072c0208bc310ba1ecc243887a8483111425d866f08de08ac0d240af812e08d411782c70482052c0fe817307ca10f41ab8359164635f426e832d065e0e245028a0b0a760c0c05f813b004a08ac25d840707f619bc1f787a70cba02bc55b8047048b3da458340af88ce13cc0574241812e08d411782c7048a09041c483e50d7e135c26e84e1065a14ec012838909760b34235822b0a1109061638097048a08d41178025058e0dfc52f82bd0aea090215ec2c706fe297c1a8834707f61a2c1e54241858e025c11a8351048a0dfc43c8a5f014a018411783071abe14ec12084bb059a101c1fd866f04f60af40e6822b082d0af643c846f0396105c02083bb057a121c4e38799117e26dc28089be882f1e9c0028e7907de219c7be883a853b1b742324241812e0dfc163823506a20c1c52f80a500c2091400f8197048208ac20383fb0ce60b4424480050f5a1e9a120ca8d14be357c052834703f608bc12282351aaa3d8414e84ef057611a4203867304f6053c12982bd008209042894351812e0b1c1bf822f048a08d41a8832d0a1d0dfe1f282c684e300e415940af8a2619b427488790dba11940578d8f04e10af61bf8804848b0af41224313853e357401984ef0f0213e420b87990efe05341ef805d0625105e0238393131a26dc02e845a86ff1c94231882886cf005c00f86491e0e0d3c50542bd8956105c21f4245895610fc2718415057906965f28d2b19d62ddc63681a5173e0912174ca1502ea13d2057cea3015d))) (q (q (ReplayFast.packedGroup 6 0x146c0d283a9018a056c0fc867c818b12ac6008637005222f42038db7017e03a423b80f9018a0dfc04b447784c62dfc521442d805208dc255843d13b607f42558029117a2be46db8263017e27cc6d280ef085a11560038a42888f081426c851c887b10f4221c4ab195110f60148a1f046d029e13180a7000e223413b8129057e02841cc8c32885b2bc41c58b29024a294a062c7150e3623ec39040c3818a025c55b8a6b030a05ec0618afa8857141c290442399fa0c6c681439d80120672133cddd006a05541ce8266837b07340e381bc83eb1fdc41388170922108c0fa441783b610aa205c1590cf10ee644e89fb12010c062838332850324044df848b0502038c642413382660c021cec4150a1a3c3c302802086231434188410b83ee042a1cdc5071bd90e5e41187f1104220446b6881886fb1f9c414880f100a09342b74359814610f212ac50b04a90cce0f783331bb90d4612b87c886670d440e883331e450d467ae8226862307dc6b842eb89d60f6c22342e1883e2154153837c84d70f6438e42559d1e022c791410b866a18d207bc0a91211039636f85df0c7101ae014804501ee01ac48f8177001228a433a85e302161dec0928f2101c9042e014804501ee01ac48f8177001228a433a85e30cd616340f7824f08ca127443c8205013e042c3bd406b80d600a402280f70d1d01ae1ef8029001e00242328029001e07bc020806b01ee0114297849d0a5a128443c8a29040a19ac33a8797013e16342f1810b824a274c20b810a80d703dc014804500d601044a084a10d1e119207bc02901ee1f8c07b8029163e03dc01482550ff205dc00487451e9e19ac31d8a9b0fa1095607b824f02ee143433c804504aa0e8c25b425582ee03dc298852f001200a4054880d1c821b9a08bc3e905d504060828359154103de170825502ee07bc1dc8009005213c451484650ce216bc080800b151a0f6407b8023022e1de4092863e81ef03dc491852706560c440c4826a8203002451486750bc619ac2dd863b08ca0e5c1cd857b020204941a88a8b0e2d0e6e3e587491d0620d21cbc0f710821f6c0a68c8d085a0e7449042e1893e05dc1dc80090052248c3be840b11d909561dc817705c200240148a2908ca19d42c4813707b20f742f1898104aa2392170c3b902ee00a400482e1123223942bd81250ee90b8627884a70a5a12740f7800905c2110c102809f145219ac30a84f1004611541cd83970ec91156531865b024a1de2221c009106a15ec092872c85c30b84011891d14321d62205c1250af506be0a681ae879f017454543b982ee0f7c1dc425587e2008c12a43b9894a0024232439d8816142c2c3437d854625721a8c3df0e5909561ee825486230e8c1be4149883605220b2c15902c9054e0ac815285ff092c32c42ed89da277a175c32707710ab625684c08193032443a41f5857e2f820a4c1f5029109be2038cae813704a45bf82bf111901261ef8310808b144404d81ef0092138c022829d00520bfa0a3c4a10169026e0248205051615c2042c9e117e501264c381771ef601242888f511b7501260bb81ef0092081405280a313c2026a024c1771ef607bc28880490a16104c22a8d9d1abe09ba024c1771ef616cc1558041145219d42f18049055a0e240428465028e0f3c4fe4085888602141ce82870ec20fc439942ad8092010451486750bc605dc7bd85b3055614441568465028e0f3c6dd42ad809201040bb8f7b055a0a7c0f7808505d60bb454689e085db153c5508d9d1abd0bae2218a290cea178c33885a505d60fc41768047050e1cca024c041145219d42f186691b0205dc7bd85b30556012423284df010a3c8409284c8809311dc0248545096628cc18283e70b2a045a0a3c0f7022e3b040a342eb86a212a442288490e520bac41f43519242246c48482eb0eb1045e1a8811684df09bc6dd42eb857e0baa042c4c519a202121e5c3e1079513ce4c4805d10dd05de014800e81cf039c0c181771679137e3d184a30fc91346308848889930a1c3914491900a01743d9448b933226fc17a89c6835709340d58e431d81122609e868288ff2624233c2f51361118e7298f7488bf0f7c1ec899288b7138c2fb445588260a742c342ff846e0bfa224c171140a2cc2223c2a714750e5600581ff02a20e52220c3d907ba201a21ec0a516711096127824b11a510766aa8f60882f076471f43f3846a2b021ddc4eb0c550a0614089c6876b2c2c57a800087230b44059437f95ce0b7c56940c595da302c58a80c518810d9e155842086b3102c4f143538a9e10743a6435184ae03da1a1c00914f5032626480c8865b12942994313881a13ac27e85670a6629642e585e70bb63d94528844901910ba675484d0825f115409742e1894a129c42042cb92fa255417a8970858f0b1c06a80cb16010b1e58c80cd18890af61a68db484f3025c003424587c209e204bc097048a2bca12dcb631966033c61542498492096a14dc29b0f11080e383820285370a6c5ae82df1a890a6e17282d716bd09861828260814f0af414d80a6857b35145ae82dd1a8d0a7615685f0840f081c20383b485370b8c16a8b5e850324040c6887a8347345466f81a317b50926124824d11a509f63b182470ea9096e41e8247109904a6094825d110e232211ac23504b626ba13cc3f3053509de5de825704b2) (ReplayFast.packedGroup 6 0x259c429824d03b6061c453866111b1061e0df8029121a1fb400989671d8217a46f4866d030d06fe01481be8287004c63e8029121a0014118896b001214543348d8112ce07940a18a3283cb004c4b381e1896625a20d5c2310009061e2e3896a82e309740f04013830e004c4b28171096225a40d8896b09e201040d5819d0a2a052c3358e05092e062c2d481bf828624320c3c853002625943f6814d030e25ac0d8c503034737a40d14187802606ac4b240138026142c01487ed121a2f0442981db1bd225ac00480450296061c0af860f152d004e5e088a702e213f44b484b110a62364009825d139d06ae4b4840f093e065e0208bdc82e305c40d58029001e25aa0b8c969005224343f68de912d6010451484f10cd619d431d85e30362259474a8bd110a6052c2568769032e05c20d8c50b005224343f684131782011423688530296057c75941ab8a06068e002851e832f23640e58e59142505c609889d28287095c46c4141922e04b612b88e282531f9c12b87d681ff25ec259897c81f3010c02c83151c95039e2868a6e819b00a411b40bf86e602fa064c0090191032e06580cd1641035e07c82d705ca2c72069c18d0b6a16e424b40d189da3a42063c4eb095218ec2dd856715020c340d840c584c601ba04dc735031a1d52008ce271c320d8c18d8011194902665788b29013215740688af681332ca43208ae880b703fc2b54005805208dc02d8503000a136c131806f08a238040e9847080e703145a5818319a900160028029046e016c04c809b08262a44039409b83f2140c0968c591af901ce04c81f9005208dc02d8503142202640fc8029046e016c2818c5900b600a411b8503000a01cc04c81f91afa139c20c8029018e026c0118119060a1702063c029080e387c02f8a3d01cd026e1c48b1f06ee2e045bf80ab01a6186404d874702821cea04cc099005208dc0028a90813300a411b805b000a035c1578005018e01cc02d8029046e035c094840703e6139451c84510b820264057802900ca05c40a1819f076905c613184548287011c56940e784c60a6c13c888b090e039a06bc50301ae183c0e988eb1c1504a6039800500b604a406341418c861daa094c02916fe0e240f984e5147211442e080d3170202641318377163e02ac3288a43015e019208dc1db0355031e0028204818b06040c28b2a800b07f40fd8029046e016c2818073018a001454680a508390016063800481f332d416f8b1a818f161415e8389005232a425682cd097611bc0e8829b000e222c13b8b35054a16f410540c583fa0694763409b824a224c4868909121e140448a4005857a05a4014826316fe1004654866f051612b40a18197000a29a42144073805208dc229805b8052016c131806f05de038404d806680b7016c0fe81f9018a00a411b80730a36031c07bc0391cdd031e1d48ed3005203e406380af0231031e014840704c62dfc0578e0901d2290a057c4010b3901ce02d80c500e60abc053c7cd1dcd01ce02d81fd13d6016c0fe8029046e031403981190046030428e80ed1e8d01ce014805b03fa029c58f80c5015e382405f8b7f071e098c03980c701d2295a057c0bf00b607f45028029018a02bc0118b7f163e0e3c077826300e6031c08d81b714ad01ce3b6876f08f603da02dc129005208dc1d48233018a01cc0948029046e0ea416880b30c923cfc1f2859d014a0504363866f160a13bc24e84bb02e2053c032867707ca0ba4740819704c606fc1ff81a300b62f0c59a8a4e837f151c168839709d606fc02d8bc30f5a359a0dfc0070e2609ac11f405b8726016a0d1c70d0e221c3c38b871d14b61c8a02dc05b0f5505060fd80a51cdd04a6062807305a20abc01480f984c60a6c44682770252222c15f82a508f2355a073c26304160a6a057c0290b3a03141578401014f0b44053407380e602bc102802909b208dc2ce84010a39034e44987571186242c198890e815f034c0398023015e1fac38a87b906be1fb2057c073005216742008b7f00e612b4069816902e20a2c0df818b018a16740a781d90b0a0b4c6da89d10052098c58f837f015e0e2c34280e681ef1db43b3876f05d61d92073c8a717562362057c0e707f22b1416380af16c1034e3e6807380e60314157802901ee2a4411b40c78c96034c0638b0081ef01cc06280291b6a0d3c32482db02e2111c3f887150f721f643f484eb04b202d2039c029018a01cc11b8a9106ee03dc3f887eb0e2a1ee43ec87a5094e0f7430040f780e608140a08065005204ac3da80f880e700a411b83f50a3603140a180291b7a0ddc03982db00ca11dc0f2817105b601cc0148631029e2dfc13183130386068c0958391024a03dc488438f8fd61c543dc87ed033e02b41c78c66888f19bc0a743f587ea00a4223823686272dfc3b6873b0ede1d5c39583130e8d0fd60628029046e122c1bb807305b611dc0628029046e2744245858505a605a40b8814f025619bc1f083f5038e2dfc1bf80e70d0a0b1c3b4448b8a3a135c35f44778e2a1ee430087d882372adc23b811b018e034c57e817b15f5046e08d8b3b02f62d3223bc22f018e034c583442995b6068c2148cce84f3098c14d840704f110f61ee8718885b13ac276880887232bac65940e781ce35421bfc0290722098c5bf8d4f1a8e33842148b60818b00a411b843d085a)) (q (ReplayFast.packedGroup 6 0x36bc01f8087047100b60218c19034a33ec01680330226004467f802f010e03e4734804b166d043e1668019138232a2086c3e905f500ae680801119fe00cc0d28cfb00b20c5c089802a80ef0b9c16f8d0119fa0dcc4754033802233fc0218c191a0606fc6808033062a33f403b8b37004e32c42ac8e27021a33ec343828d18a207747ac410d837e004467f80330632341c03b8d010086306459b80271962156c2b685591ce20cec14182a906160bcc5e481cf039233bc67986f31c3e331203bcd0103d62cda019c0431832062c03b8cfb1a0629cc01984ad1b4501de0088cff00b206fc680810d19f20444015cb37007a0b8c03b8df3005504360df8d01002233fc0e68cef034a33ec1418b37007a0b8c03b802b0ab239a42f781d51a0e321c11e810d021e07e20d2c043183222f40c5c0fd1791021e03b8b368023021c6518e3b0021021e20380868243018c5e44087810e2f2403180190609021e0218c19010e03f4651408785de045459b8071010e33fa079c33b0ecd021e59b8eb91a02010c60c8027005e33ec171833b009615642af8e190aee168c043839e81170f94157407d80863064017835b06e62a546284011966e01f467e8043183200bc045855901fa2f247b988bd078e2a24681801103f5022e03b80431832009c67e802f03c2012a03ec04300fa3062043ccfd06b6114203ec0f31901010e043807d19f6010c6808b3705c6022a043c08719fa01f467d80431a0200bc2af857702420b341ad8b3705c60e840208d048243021c67e807d00860a5c35f8584822b0ffc681408b805e16c4045402b805632c2043c0431a0200bc1458bc902420a2c5e480431a0201f467d82d5005e2cdc2d885591c32168c68183ff03ca328a03ec11507c201f467e8087031501f608a834f0a7200dc146807d056e365c5414087966e045445e8bc900863404017808706ba0fdc681411580863404017811519fa22f45e48eb9024333fc59b8121010d045601b8a731416187a03ec07d01170a2c5e4407d851a022c628808d1902045403e80431a0200bc0ee80b11b5e157c59b81eb0b61010e02181a519f60d341468f4c834b2cdc0f981a505162f24017872b00ba1d920d2ca73015d010e02181a519f5010e2038ca307f6340c0898b3700ee108c67e8043005e0b64015804b1cd21a74725418b9b3a33fa09ec93508f624ca027cb37005e013c2d88abb15b206dc5e4412186b60d847ae8c50810f0b7404385b0805f00bc65180bf805204aa017cb370242033c06a82f7183234040458211005e0dcc05f825505a100be12e812101aa34040e984230422340c08980cf18320bdc0458077007a29cc0c580bd0a1a0d6c1b5837504662f2401789e119fa29cc0ff813d036a1c1c6778cfb151208ec643425d8242033c60c82f7011603a2108c1ef042108ee7238662842308445e4812105ee28f4119c0f519010846067828b1831079607e81e483f70f1462841e583ca30620e9cca303a62cda0fccc81075a37e462841e383c62cda0f9c2e51a0907ae1738d0483cb03d45fa8c8083c733f40f0c2df1a09074e17b80cf06de3d7460c41bf87f6340a0c5cca3166e0bdc0678e111831061e2fa8c8c826b136c09a40e3920a038c0c385e70b76266c4138029128a091c0ed84a900ba06b40c689c8830f209c014894507e2038e071887c826b05645f940e381c600a478640e3920a12b401481870332251401189c3133604d407181d90a56062c121879b0ba61c220cec15904e904d650985e51b02179c31285d304ae091c07182430aa6131c26784cb026a30ec5618d8b14e1061e014824f1289046e12b811a82bf26ac4c982a112e1030e0a781fd0185050e07a8bd8811302240a18019003a007c1778b0503c6019a0a1c18700dd022604082f9033a0ebc04487c902be050a044c2f9033a0ebc29384db09a606fc2e881c30366115c07080891b66019c5bf823b08e211340f585c9031a21620dfc2f90a6a130413f817b0f7209740ea80e0833b14d4600415f89b6134c0af817b0b4e11c4332827e830f00a4131414391061f240b088de826300a4449412d82b20112072c131096203944bd819d073903960148131096204b407287d90fee0d441ce412d805224444bb839d04ae2372072c1310962004c27d822b081a061c07289a51b220fa4572849f02850396014891712fa04b407241878262052c0e984bd029d04c600984fb030e04c411581870052004c27d8515073a26940f086710cd216bc6c0819d037e095c48887d9122a3a5441f4131845625ec4bb897d11c6350c3fb8029122e095c1238d5301ca2b0c10b813083c308ac0c38029002613ec28a839d134a19c433483e90b5e36040ce81bf04ae008c48741bf91c2004c1f483e7042210446b9845907560d8c6378f911b2a236a0cec0291226095c46f4187802613ec11580ff0a2a19ac31d818712e61fcc4bc8e95153a216425682f90d8e0b820c3c01309f600a411580ff0a2a19ac31d8f4109661fd44ba8c8d10b6061c12b88e0830f170c1f48143804625ba009c01312ce07843f6801312ce00a40df825304c6061c4b2847b02860674180896a81cb12cc24f80e4837f23643f6801312ce061c4b2847b028600a448682571a61061e0a18029121a1fb40098967030e102c22488a702c209641318cf8830f00a448687ed0026) (ReplayFast.packedGroup 6 0x34e0698a1a82470004062ca75020a3a9c00580c50f9903565d482148017050c005812301aa07bc286832902be1344082415f84560be20a1c3e503de050c194815f06b20d5a0afc14300160ca40918e9d03de1c041594143801602040fe8a74801707bc10281ef0016050c08281230a1a0ca41a6861f0705050e09181ef0a1a02e408280371cde04d62938d9d024f0204701806e824707bc50781ef026a155c55040d5874a143428e40cb8cfe032c06a4121866a07dc188808108d1047e0e581c50375035658380d5189104764db83b9137d04560a7802c81f305640ff40d7848e17e2002c231074a0012069c24d094e16ec63f8f54810b02140148744810b009c000874f0e920a8c04283df0cbe1d4a042c085005a121c013408580021d3a03fc1871d81009e0138770808305641644027808201fc01384ad09661dbc229808509b632a2042c07f0962009c256804109661dbc7b1845314fe140c700846d1952149c7108f5a804f01fc2588041010a02942558026810b00a4395802d029a1d5c3a38079894601e2013c4c109661dbc2818413004d01fe00080290eae1d1c1238085095a02944f9876b07b201fc5524085805200b400080850e5602943ab81db01a61d1a020c773008213a40148757049e28a43358c3b0ec900b606b80b7005a10f408a80010e3e1c940bb800908ca129438b40d78e4203d4000871f005a10f408a844b0e2d00b6000871f01ea035c2418a290cea178c3348d810cd600a43898177022a1a543498711005a2c242bd8a13063e048c0938d9304be1c5a06bc72501f200a438980010e3e123c0d880d70e4104560148713048e1c4206bc0d707be1c5a06bc24f0e2e112c07a407781ae01da088c41b0799043e1ea83408113149c0448f3a81eb1c5408787eb07ca03d41d480290fb20494127860707ce18346ed87b8821f00a43ec80f50142043c00988370fde04443dc82c30f91044607a81111bb5043e01487d9024a043a088c0290fb2049407a83a70026043e309861b0bc63c843e4410d8462276400240fd851203e61188269000903d63fb87e900521f643fa84a1049e0f7c37040f380020292076c0091451029646e80290fe2244412b80a512ee009427880090a2a00b433a84b10bc6284c76081d9055a215a052c0a5016f27640d840a58052244412b80a51bd222a425682470fe225cc64f86610aaa07643488eb51465029601489110fe2215c1f885e70ba602946f488a8814b2d5c4ba4093812e086412d40879d8209346f185e6810b1db40a6872a80fb08c428381ef0102146432b4077997232dc16c8b2080e3103c1dd4001895627cc000404f805236ea000c07d009e000403883e507521022038c0011bd212ac03b8071010a0ac4044800113b206ac221852480ef00044ec807680ff1dac3b882f50ec901c600089d9095601dc21c402f87ca0e8c2044001809e12ac014802f008a01040968e0905f2021c0388bd9177e2b8c0fe853b088600041e98be5019e3c0c05b828708c901c60178045008200a4007812d1c12021c0ad804f00fe07f4029820900fa013c25580931642330460a80710b2e37e404b8c490f862b7418b8bfb1979024e07e80f501da301203fc041195e01fc07e820d184d021e17c8af8805f013c255802f08be00a40ce82491d6e021c1c480a501261e544d5815f0142077a049ceb70492024c3b9878705423d0a049ceb70492024c497896110de203c0ed8125008e274c4f2863281273adc1248092814b1dfc4c980931311021e5fd8065010e02c4052877f12aa0e644c440b18f2a26ac1cc8970814b02940bc81f100ba02c43c384ed064102c6023839908ce2b7a052c77310ba25f448b812500ba0bd45dd40878492117c043877312e225f44aa8917024a16da043ceb7010e02943bf80931325029627682a11d2e2a4c43b40878f0e13cc407804715c10216795843a80ff322c0a18cae80fb0c1c2558d5f1b4501e60c6811a809f12ac5fd84ab1b4a013c0ea81b3098101de26a81a280d3105421f404f895627cc266404d9f2e1dfa025c83d04ae2132021c3650ea100fe0718817057e1fda017c02f009a2a340528084806708c4180402f8a7e07f40aa815b1af2166c0aa815b1af214fc0fe82ab1bc20d2c50583051abd00b612b839c805700ac0168b7d02fe33b2016c18503022cca015cd2d16a2060c66d4027839210c2008cb37005a33ec0f9802b1946101c008802d19f6010c60c802f1a020d5407940118056328c01380110229009e0168cfb03e62cda008c04318322cdc013804f0026004467f8317006600b467d82830ab217bc086403380660b3400c802d19f6004467f830b024100b6019828d03ba2cdc0158ca31a0a00fc62888bd1792012c173802c8097010c60c807f166e00ac651802f0b62156471380b1023a045201fc0331a0a010c60c8b37004e004467f8059005e1a1c03b8d03062e00fc67c811f04f607246798abb00f2141201fc01103aa07340e38a8715761fd2019c033007e010c310403f8056328c09580431f0100ce6288cfd002233fc0218c19005e2cdc013803f03c600cc142403f98a233f40158ca306c60d8468183fd1a0100ce2fd85ff1b5e158c0348f28805b101c680402b808630640c581a5005633f4544802c805700ac0088cff00660c5c089805914e6043c1b9807d18a2)))) (q (q (ReplayFast.packedGroup 6 0x1c1a001c1ef002e3a3c0ff86bb02da142c040801503de000c00c818f04ce0c241d584851a8100660f781950231005e0f78019044e088c61e8039002e00040d3401983de00642838814803307440e38abb005a0004014822b025601b200bc08101f212b4045853a802b005c00c828d1b7207bc00d80150e0e1544010401591d60a3400d8f05002a07bc1678413031e002c04d8a8c8037019c167401780320a3400b841b059d005e00d828d1b7207bc00b88eb06f204d427340178036005c1468db903de007401882b51b2e19e411883ab0a9e0dc46d98d5e8063161c1a28db31abe139a00ec0bf003a0a346dc81ef00a228c404c84e703fa0d240b4401d802e0a346dc81ef059e05b4114822d00ce1ab400d8017051a36e40f782cf059a05b459c8229056a08c402683d700890066018801f003a07bc14b8019052a015403781890532275c168405580620a6414b8019003a007c0f780550102275c0c482d080ab0a540f7821b1abe1a0201dc001045500c66dc81ef059a0b3c0338031007605bc60983790172152c22e802103ae15240a2403b805212fc0188059059e0b34033823103de079c0e184bd02de2a5c3378c1307a60c141bd837307a237e436384051062019443c803b048207f4035804d050208d402a8056807707a40428f108063071c02c82cf059a019c0f780310076016c031808d0136006c20d854f01e1023625681bc80c7016c0e68029007601641678231029200840468dba80b700ec02c80310052086416782cd00ce07bc095805b03fa116c1b8824080b700ec02c803104320b3c166806703de016c1b8845b06b2027a02dc02900b200c4213812b0432085c16782cd00ce08c40f7824106b2016c08a403b80b200c40148219042e0b3c1668067046207bc095806300760d6404f8115084e016e02d8253039a2a6405880090f6502c602d8a9903e21ecc0b387a2813f085c129823100520e240a78ec7039a00b42168137195206e424e85b306861f9c3d981251441018e031802900b200c416682cf042e086404f812b00ce08c40a581fd02ae056c0e685b304820e241b4836d06ae0c141e48ca9093a024c004804d01860a041be87b28127094c1188093009a373453d40638052016401882cf013e04ac0338219042e08c403181cd0a7207040358ca9009a016c54c87b280c714e40fe8ca9048100c60188063013f0054074409b8176104c0ae4031851608c401482cd03aa026c0858021006236ea04dc339059d021e0a780990059019e15d806708ae09fc25c8e72810b002444e84870251016602c82cf059a020409081ef08c2317c2c140599b720b3c166808100b204840f78e8f06f2021427f81fe810b00a41e1405983de281c112837908d1015e02b896112aa245c4be8aaf10b9015e1cc81f1131226c44978e930b9e0c3a02ac2cb073211fc05840538002118a026c029010a0134029878702461e3c256879d000227cc3cc879509d6127c24a40538f3a13b40268085005209f425689f30f2a0c942bc877e809b00a43b1802d010a1cd40ed82570efe12a4026808701361e72017c0290189003e02c802f00a60994007809f00aa015c029802f04ca03540074059805e014c132800f00b2015402b80d581da19ac2e9811a80b300bc0298265001e0164327866d01d90166017805304ca003c02c82b900aa015c08180ed01aa19aa081c02f00a60994317800e81ab174c12186c480b3016402b849a80a700a4029409f81da273450e4053805e1b3400086d502ee12940048f7d0d8100be017809f0052014c36783a90d4e035435980010206114c36a82b902f23b5c6464103813e00a406a86b309521b32029c09f00520354359825100aa014c34d80a107ba04242c5858f0c2e00bc02c862311fa1b4c30988370da1027e0bf80d5049e00bc02a80530d2e04940c386b11cbe179c2c6810702060f641ee809f0d721a8435a418781aa05fc34b8125049e00bc02a805304620e6c2158a470d6a0e2435b83dd01420c8c19f8dc3020d05fe0c3817f024a1a520bfc187049e00bc02a805302fe041c08183d907ba027c35586a10d5105fe2c885ed030e05fc72f86a4830f093c02a805300ae076c0c3819d035a14b408385910bda286a0c3c187024a0534000869e830f076c127805300ae06a40ce8125030d067617885eb1435061e0ed824f00a6015c0d482f10bd605fc006869882ff37a401740d58046015402c8057033a195432985db0bc20694000818707b223f41e080d5049e126455c84a10dc90356017817f00521b3c06a86d0830f008c014805500ae061a0cec02f004606740d280010345069602a80590dfa0f6447e83c1077a1bbc37a83e70016020a0d1c05500b2015c50e849b0df20ae447e85031b7a1baa0cec02f00b2015c2f08001033a126c05b82b8833b008c01486d70dfa1c0c12783d909d615a425286e881ab0f9406a418b89d60cb208dc2430d9100be01486d9005e1bfc000870500ae008c35786bd0d960534253811a805f00a436c824f00aa014c1ec802f0c5a164c08381250d4500be1ec802900aa016447e83bd077e1bc41f383270dee04ac01741878da6090c3614185860e0c1419b83ca82ff37f423a417980a6015c12881ae82870ccc26984d71bd2038c0048ddd0d8e1f341f2849d0b9a14a423282610c15046600e83950231) (q (ReplayFast.packedGroup 6 0x3d400c80a5005218c4006801b107e242448a88c31bd2053400b818d112610bc5428ba6803703d400c80a509d600a4318849d003a213c42d883304ae007c42883db01a20a9c2b7801b0b42060454e401f801a37a441784fd0a7212741d48191047d007607a8019014a13ac0a6801d082e254a00ec0f5003202940a684eb003a105c46a401d829a01e200dc019014a13ac0148631093a3664299883f122a283446140198a7214d4505401780522454207841f0a72003414f80a9042a0ea400984531bce3d0408b890e801b000c00080248017003400b89b5095e056409680e300320594005829d03560e5200cc9a109da1e2c0148935002e26d4006812d01c6010445c82591316051c4dc4017802e12944c54017800622e400684ad09d627cc4d9864311e9003600b8871000226d401489351bd2204c45c800d0bce00642438012803321c4014893503b600044da814d049a031c4c5401781c600044da8871002e26ec31e4017902600a449a83f111e9005600a875b000224a400b892b0fba11ec00c84ad13b2249c01988951802058405680c118a9006600088431252005c49587dd191a18e46e48003112a05c44634017816e0056497800f800605da005c2ab00d100260148893029a20bc0a58c831106038412384ad0b3a047c52283d30052224c2758b991b31000e005814b000600a46f4800f02b20294011800905f21f345978015122e25541f9824f13090056007800905f21f340118003004e00544a685fd1291005600180270016003c0ac80a500120be43e6802900462cbc0a58a79094a242c12780c88013003c01180030016056405284eb1bd2009c0148009122e25f44b88125049e127c1ec81410c31003e0008de90016052c0018029014a0b6c0078197167e000c07a80ed032e19ac33a840f0bc6034c42d400f8052005407a400b8016003c00b82c9000600a400087cd014a08ac035891701c625544b0824f05d5003e0078017859219e400180f50052066c17c8e2101c200240a0400f8016008c5e081ef040a0b2400180f501d61f34201806b06060b2c1f98b671ab2060c671400b8592000c00584d50a1a142c5f980e480170064014800301ea07bc102814f038e08b47ae82c900163b14052806b002d002e00180f503de066c0a782c9039203ec07f8009008a28a405282db0cd618ec080800b001d00661648679000603d4014821700d6245c42e81db028207140398d22802f05d400ac91712fa217403c88e2801f2a04239885880170b8464684b310b5000e00a8003001608c400b8019003607f41fd8ca9080e100425f801d0076000425d84ad00ee1e9c01081130f620c7c00f800f033e00ac0828b7100d600fa007c00f1a4e339c6ab812f1a1100ae01e819f05b20d1c5638d2919d201d45f14021829e00ac00fc2170a860a6a00ec50b0032005c005801b19520fec118801509760444237846b043a106424084210755006e00b801919520054001801b001608c400c801d07f612ec00f401b8002000c0108105001608c401d8019003a006c1c4801703de00a46548407093a00c401a8139027e153c1ba822d0b66024a01ac01b006214a400c8003002a002c1188407002e32a40108105007600740a5838903de12ec182835309120dac09d809707de0cf2018c017015e0062010c0030032002c11883ab07ca2c8c0058231000600641d5817307ca0d5c197801b002a00a4077812b1c12017a00ec4d70a1a007200fc46f08d608742708481003b166c1d5401b801608c40274019800600540594017800600541d983b1002e0b5422240178a6e149c26e800b0462000c00a802907f6101c2278193002e0eac1ab81fd00d6006200bc4d309ba37ec1c38d87030a049a005c6791bba000c00a831d01021004654803503de000425d859d05fa069c021810504aa050a001c003002a002c285801700360874559401b8826142c0f780810df637741a4808e802f002c285801503de044400d808103fe005c10181191421006e00580150006087479e82930036044401482710c120aba00dc50b03de08c403e852301020d141db84e680330134092893e8017002c6f4800104560be4001800103de3d74324850d002d002e0008de9000607bc11582f91bba0884308800b1d360812005c0031bba08846f4822b05f207bc00c800b0652191c10240199e7e02f200bc61108420682001c015000605bc1c64003802e07bc00c8003069a0812001c019002e000c11881ef00760be41028231075614340484019802e000c118801503de006410d821700363b0c00e8309088a007c0228bf3086601346d2803b0195007e222822b1a1600b40d0822e803b0e144fc81c707fe00dc043401b803a2b2c00d401d840a00dc05189e105263a9200dc5871b3a357c27382910409006600a8017000608c40f78019003608b407384d309aa00747a888bd06ce08ac035804d0196369433384ad029e07d200ec01f17e63a9200dc0030032087c01b81ef02d6123430884210cf900666788017800608c40fe801709ae134c28680010032029c1d540199bc20aba00bc017086e0a3c0018017003200e40f7848d0cf9006621a803902aa07f40f782731af202746fe84e6802f07bc00b80030462057c07b40178002005400c8151002e3cfc7bc4019807204440ae4017800207bc0a88f3f1abe) (ReplayFast.packedGroup 5 0x4cc6bb400b801e002a029c00f00a50136007804c8097003c0254075801e1242039c00f08bd01be007842480db003c124406b801e1cda034c00f0cf5019e007898880cb003c4594063801e21a202fc00f1319016e007899c80b3003c4924057801e251a02ac00f1361014600788c0809f003c3854045801e26f2021c00f11410106007886e807f003c426403d801e21fa01dc00f120d00e600788ee806f003c41e4035801e23ca019c00f100900c600787b28057003c3f34027801e203a012c00f10510086195800c80270f24006400b804a002c0068265009a0494480889d0042004c17f4021801600341ec82651202227408e864d05fd002e4808027136e008c010882510f6179c0ed84b507ce002c19589af0cf60b02005c0210bce174c43d83cb01be002a013c901004621ec79980df0042179c2e9800b9e36002a012c0291285008641283f1004621ea005c003117d00163fc80011266246c252802509d600846f487df112e150429e85af0c2e24dc0058a7f08a600641c480050eba218c00a400b801604f41c0402587be246a010c00f1271007e2438008803b13ac53040198546002200bc2a50011003600780030052005c40f80cd0019005e07e802900060024000801f002e22ec49d8791134e04940238399014203744cb8e5e802f03f400f801d0012005c00c8dcd0f06084c3c9401981fa007c0148003001200040238019002a226415283990142218c30d858101b202b449882af074e2da200cc00901fa007c023800300321b8c45a8125054a0e642614019824a005c12c826d0bc603f40048021073200640c589808043005c12c826d0bd215f400480fd003e011c06e80db014202b44ec899e803f00a40018009000220643f0880708821efc0168125054a0e640508ed11cbd007601480030012000400b8487117624ec3c889a704b204941cc80a1008e3a34136401987ba0f7c4c04017849e092c01488ca802702844d7400d809a002400180471122098c5a94009803a003453f800d002e0074040853b07ca291c0098027000600a40048913115600644ae401d821a003200dc14d082d006609286131552397a004c0290006006c3228001014a03d423d80190702002412788928033006c2f38003115a245472f8125004d002600080a500361a3407a847b0c8a000c00c84b31c720e0451982530011006e58f8001014a13ac00c80ab0acd00661e98019003600a4001882f16fe098c070859c803708241e98017005214ec5bf826301c1006600c80f50002029400d807f0006320a00dc0030261006607a80f3191a16ac31c8dc902e200a44614017802e14d429c859c802f))) (q (q (ReplayFast.packedGroup 4 0x4c02c803f054e0534007401380a601b401180011062159c2f380270016004c01b801b89260132009c5330b7e159c2f383f100262a2a00ac0670082006c00a4027804e00ac018824d006601d400082ed0015003e038800e801309a4000800b0012007c0198019005e00c4022c4eb152500be000802e801309a40018105005208dc0044039816a0132009c03700ba00e2006c00d00250026144804d16b601146a08009012a34f41ff88eb0006020a022cb5b04de0a241a6804d019e309a004c2dd001100f60238008801b0f8c006403b81420132011c03b07be017c039806b0a62000c0268065171e008a01dc03b00d60e8c1748072807701ac08283a305560914039402580060192011c3df0071003e007802502a6016c014800f004a0314022800b094a13ac0128023001a125401d4025807a016c1ef802900ae0934000800b031616fc1e78024801f0154007807680ab003c01e805509da01e401d802900ae09342b385e707e2009203cc05507b6016a007c00f00a3008c006400f801e014403bc00100d101460148057001e00f4126805507aa13b42b385e7004a0fc401d400f801e00ea027c1250099003e02a83d509da003c0018050801f06640148057009e014c0f684fd04ae091c2b3854d1cae2fc406b85cb1cb60fb41f5807b041e) (ReplayFast.packedGroup 3 0x2744103400d8402058c030400b805a001468f80b7140a00440bd8d3080130b14002c001000a00a4007800304c602243e64005800a00a402580050052002402c8259004900260058019008a002a002c01300d200a40368023001613ac00780090a8216b400a800500b213ec719805d1cae0f9c00c800d05de012200ac0230016013c00e401380d200a400584eb007e00e4031400d80420032007c029001e004c0058831002a00d4011806f002e014c2b485dd006a00ec0878050802b000c0078013002a01bc41880530046159c2f386430036010a00ac051001d004e256847c801f014c013802300da00040058831002a)) (q (ReplayFast.packedGroup 1 0x2401480030416001c01e80011116007c5ad40098052000c131800300120714005817d0059002e0028003148e0032004c0050012291c005800d801a) (ReplayFast.packedGroup 0 0x408680048003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24919 : (runProg 6 (evenMask 217) (s24919,get4 s24919 0) p24919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h76 h84 h87 h90 h93 h94 h104 h112 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u78 := (R u14 Z652 14)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5143 u84 84) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6028 u68 68),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7061,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3656⟩,⟨⟨(R u1 Z392 1),(R Z5418 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),Z6452,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2676,(R Z7322 u28 28),Z2676,Z2676⟩,Z3876⟩,⟨⟨(R u14 Z667 14),(R Z5575 u93 93),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1897,(R Z6755 u68 68),Z1897,Z1897⟩,⟨(R u57 Z3034 57),(R Z7593 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4675⟩,⟨⟨Z983,(R Z5709 u102 102),Z983,Z983⟩,⟨Z2238,Z6885,Z2238,Z2238⟩,Z3439,(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5178 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1377,Z6176,Z1377,Z1377⟩,⟨Z2561,Z7124,Z2561,Z2561⟩,Z3729⟩,⟨⟨(R u14 Z453 14),Z5441,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1723,Z6532,Z1723,Z1723⟩,⟨(R u62 Z2780 62),Z7412,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4031 u76 76)⟩,⟨⟨Z758,(R Z5603 u102 102),Z758,Z758⟩,⟨Z2083,(R (R Z6791 u68 68) u116 116),Z2083,Z2083⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7695 u28 28) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z1080,Z5756,Z1080,Z1080⟩,⟨(R Z2267 u48 48),Z6905,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3501,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5236 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1470 u61 61),Z6252,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7191,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3782⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5504 u117 117),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1787,Z6660,Z1787,Z1787⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7486 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5639 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2161,(R Z6817 u68 68),Z2161,Z2161⟩,⟨(R u63 Z3230 63),(R (R Z7764 u28 28) u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩,(R Z4807 u76 76)⟩,⟨⟨(R Z1128 u94 94),(R Z5828 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2321 u61 61),Z6950,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3545,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z5260 u102 102),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u87 Z1584 87),Z6336,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2655,(R (R Z7255 u28 28) u116 116),Z2655,Z2655⟩,Z3835⟩,⟨⟨(R u14 Z603 14),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1832,(R Z6727 u68 68),Z1832,Z1832⟩,⟨(R u121 Z2961 121),Z7535,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4505 u100 100)⟩,⟨⟨Z926,(R Z5670 u100 100),Z926,Z926⟩,⟨Z2198,(R Z6852 u68 68),Z2198,Z2198⟩,⟨Z3357,(R Z7815 u116 116),Z3357,Z3357⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R Z1203 u23 23),(R Z5964 u68 68),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7018,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3611,(R Z5119 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5151 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1341,Z6076,Z1341,Z1341⟩,⟨(R (R u112 Z2503 112) u128 128),Z7069,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3671⟩,⟨⟨(R u1 Z405 1),(R Z5423 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1677 1),Z6472,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2686,Z7349,Z2686,Z2686⟩,Z3880⟩,⟨⟨(R u14 Z677 14),(R (R Z5587 u100 100) u102 102),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6764 u68 68),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3058 121),(R Z7610 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4703⟩,⟨⟨(R Z996 u28 28),(R Z5715 u102 102),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,Z3447,(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5188 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1391,(R Z6196 u28 28),Z1391,Z1391⟩,⟨Z2576,Z7141,Z2576,Z2576⟩,Z3738⟩,⟨⟨Z493,(R Z5448 u100 100),Z493,Z493⟩,⟨Z1734,Z6580,Z1734,Z1734⟩,⟨(R u62 Z2792 62),(R Z7442 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4151 u84 84)⟩,⟨⟨(R Z783 u48 48),Z5611,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u121 Z2112 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3188 62),(R Z7716 u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩,(R Z4771 u76 76)⟩,⟨⟨Z1097,Z5763,Z1097,Z1097⟩,⟨(R u112 Z2280 112),Z6923,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3512,(R Z5063 u84 84)⟩⟩,⟨⟨⟨Z162,Z5242,Z162,Z162⟩,⟨(R u62 Z1509 62),Z6268,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2620,(R Z7200 u116 116),Z2620,Z2620⟩,Z3800⟩,⟨⟨Z551,(R Z5512 u93 93),Z551,Z551⟩,⟨Z1791,(R Z6696 u116 116),Z1791,Z1791⟩,⟨(R u57 Z2939 57),Z7498,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z859,(R (R Z5653 u100 100) u102 102),Z859,Z859⟩,⟨Z2171,(R (R Z6829 u28 28) u68 68),Z2171,Z2171⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7774 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R (R Z4815 u76 76) u93 93) u102 102)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5864 u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2342,(R Z6961 u28 28),Z2342,Z2342⟩,Z3572,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5266 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1614,Z6376,Z1614,Z1614⟩,⟨Z2659,(R Z7270 u116 116),Z2659,Z2659⟩,Z3858⟩,⟨⟨(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93),(R (R Z5536 u93 93) u102 102),(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93),(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93)⟩,⟨(R Z1839 u40 40),(R Z6733 u68 68),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7550 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R Z943 u23 23),(R (R Z5676 u100 100) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2217,(R Z6859 u68 68),Z2217,Z2217⟩,⟨Z3384,(R Z7828 u116 116),Z3384,Z3384⟩,(R (R Z4840 u76 76) u100 100)⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),(R Z5976 u68 68),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨(R u63 Z2413 63),Z7038,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3616,(R (R (R Z5127 u84 84) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5159 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1364 u28 28),Z6112,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2518 57),Z7075,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨(R u65 Z422 65),(R Z5429 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),Z6492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z7375 u116 116),Z2735,Z2735⟩,Z3886⟩,⟨⟨(R u7 Z713 7),(R Z5592 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1949,(R Z6779 u68 68),Z1949,Z1949⟩,⟨Z3071,(R Z7641 u116 116),Z3071,Z3071⟩,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨(R Z1046 u23 23),(R Z5727 u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2250,Z6893,Z2250,Z2250⟩,Z3456,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5222 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1424 90),Z6220,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2586,(R Z7150 u116 116),Z2586,Z2586⟩,Z3754⟩,⟨⟨Z515,(R Z5454 u102 102),Z515,Z515⟩,⟨(R (R Z1760 u100 100) u102 102),Z6600,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2825,Z7457,Z2825,Z2825⟩,Z4195⟩,⟨⟨(R u1 Z817 1),Z5617,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2121 121),(R (R Z6804 u68 68) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z3193 62),(R (R Z7739 u28 28) u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4778 u76 76)⟩,⟨⟨Z1102,(R Z5784 u117 117),Z1102,Z1102⟩,⟨Z2304,Z6932,Z2304,Z2304⟩,Z3521,(R Z5068 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z5248 u100 100),Z166,Z166⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z6288 u116 116),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2629,(R Z7217 u28 28),Z2629,Z2629⟩,Z3806⟩,⟨⟨Z559,(R (R Z5517 u93 93) u117 117),Z559,Z559⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6713 u68 68),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7508,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4435⟩,⟨⟨(R u90 Z895 90),(R (R Z5658 u100 100) u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z2183 u122 122),(R Z6838 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3333,(R Z7794 u116 116),Z3333,Z3333⟩,(R (R Z4821 u76 76) u93 93)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5898,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2347,Z6983,Z2347,Z2347⟩,Z3589,(R (R Z5109 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5280,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1637,Z6408,Z1637,Z1637⟩,⟨(R Z2663 u116 116),Z7293,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3862⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5547 u93 93) u117 117),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1873,(R Z6744 u68 68),Z1873,Z1873⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7572,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4583⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5685 u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2223,(R (R Z6867 u68 68) u116 116),Z2223,Z2223⟩,⟨Z3390,(R Z7849 u116 116),Z3390,Z3390⟩,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5992 u28 28) u68 68),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2423 u48 48),Z7046,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3620,(R (R Z5132 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5166 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1373,Z6136,Z1373,Z1373⟩,⟨(R u121 Z2547 121),(R Z7097 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u65 Z430 65),Z5435,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),Z6512,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2744 u61 61),(R Z7393 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z3991 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5598 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1993 7),(R Z6784 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7663,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨Z1076,(R Z5741 u102 102),Z1076,Z1076⟩,⟨Z2257,Z6898,Z2257,Z2257⟩,Z3472,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5230 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1455,Z6236,Z1455,Z1455⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7170 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3775⟩,⟨⟨Z535,Z5476,Z535,Z535⟩,⟨(R (R Z1764 u100 100) u102 102),Z6632,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 (R u87 Z2858 87) 120),(R Z7472 u116 116),(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,Z4223⟩,⟨⟨(R u65 Z840 65),Z5623,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2131,(R Z6809 u68 68),Z2131,Z2131⟩,⟨(R u126 Z3207 126),(R Z7747 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4800 u76 76)⟩,⟨⟨(R Z1123 u94 94),(R Z5807 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2316 u61 61),Z6939,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3527,(R (R Z5090 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5253 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u63 Z1560 63),Z6308,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2634,Z7232,Z2634,Z2634⟩,Z3824⟩,⟨⟨(R Z570 u28 28),(R (R Z5523 u93 93) u100 100),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1822,(R Z6718 u68 68),Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7520 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4463⟩,⟨⟨(R u90 Z908 90),(R Z5664 u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2188 u122 122),(R (R Z6844 u28 28) u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3351,(R Z7806 u116 116),Z3351,Z3351⟩,(R (R Z4827 u76 76) u102 102)⟩,⟨⟨Z1182,Z5942,Z1182,Z1182⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z6999 u28 28) u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3595,(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5299 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6428,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2669,Z7300,Z2669,Z2669⟩,Z3868⟩,⟨⟨(R u14 Z657 14),(R Z5560 u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1888,(R Z6750 u68 68),Z1888,Z1888⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7588 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4627⟩,⟨⟨Z976,(R (R Z5698 u100 100) u117 117),Z976,Z976⟩,⟨Z2230,(R Z6880 u68 68),Z2230,Z2230⟩,Z3427,(R (R Z4851 u76 76) u102 102)⟩,⟨⟨(R u90 Z1316 90),(R Z6008 u68 68),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 Z2484 112),Z7054,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3645,(R (R Z5138 u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6032,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u112 Z2493 112),Z7064,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3658⟩,⟨⟨(R u1 Z398 1),(R (R Z5419 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R Z6456 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2680,Z7325,Z2680,Z2680⟩,Z3877⟩,⟨⟨(R u14 Z673 14),(R (R Z5577 u93 93) u117 117),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z6756 u68 68),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z3046 121),(R Z7594 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4679 u117 117)⟩,⟨⟨Z986,(R Z5711 u102 102),Z986,Z986⟩,⟨Z2239,Z6886,Z2239,Z2239⟩,Z3443,(R Z4860 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5179 u84 84) u117 117),Z35,Z35⟩,⟨Z1388,Z6184,Z1388,Z1388⟩,⟨Z2563,(R Z7126 u116 116),Z2563,Z2563⟩,Z3733⟩,⟨⟨(R u90 Z476 90),(R (R Z5443 u100 100) u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1724,(R Z6536 u28 28),Z1724,Z1724⟩,⟨(R u62 Z2781 62),(R Z7413 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u14 Z761 14),(R (R Z5604 u102 102) u117 117),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u57 Z2086 57),(R Z6793 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7703 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨Z1082,(R Z5757 u117 117),Z1082,Z1082⟩,⟨(R u112 Z2269 112),Z6906,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3503,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5237,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1471 u61 61),(R Z6256 u28 28),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2613,(R Z7192 u28 28),Z2613,Z2613⟩,Z3783⟩,⟨⟨Z547,(R (R Z5509 u93 93) u100 100),Z547,Z547⟩,⟨Z1788,Z6664,Z1788,Z1788⟩,⟨(R u57 Z2935 57),Z7490,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4391 u93 93)⟩,⟨⟨(R u65 Z853 65),Z5641,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2162,(R Z6818 u68 68),Z2162,Z2162⟩,⟨(R u63 Z3231 63),(R (R Z7768 u28 28) u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5830,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2325,Z6955,Z2325,Z2325⟩,Z3546,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),(R Z5262 u102 102),(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6348,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2656,Z7258,Z2656,Z2656⟩,Z3837⟩,⟨⟨(R u14 Z609 14),(R (R Z5530 u93 93) u100 100),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1833,(R (R Z6729 u68 68) u116 116),Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z7540,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4507 u100 100)⟩,⟨⟨(R Z938 u23 23),(R Z5672 u100 100),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2207,(R (R Z6854 u68 68) u116 116),Z2207,Z2207⟩,⟨Z3359,(R Z7817 u116 116),Z3359,Z3359⟩,(R Z4836 u76 76)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),(R Z5968 u68 68),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u126 Z2380 126),(R Z7020 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613,(R Z5121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5152 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1352,Z6100,Z1352,Z1352⟩,⟨Z2507,Z7071,Z2507,Z2507⟩,Z3672⟩,⟨⟨(R u65 Z415 65),(R Z5425 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1678 1),Z6480,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2689 u56 56),(R (R Z7360 u28 28) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3881⟩,⟨⟨(R u14 Z678 14),(R Z5588 u100 100),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1931,(R Z6772 u68 68),Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R Z7628 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4713 u117 117)⟩,⟨⟨Z1023,(R Z5720 u102 102),Z1023,Z1023⟩,⟨Z2244,Z6890,Z2244,Z2244⟩,Z3451,(R Z4871 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5208 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1392,Z6200,Z1392,Z1392⟩,⟨Z2581,(R Z7143 u116 116),Z2581,Z2581⟩,Z3739⟩,⟨⟨Z499,(R Z5449 u100 100),Z499,Z499⟩,⟨Z1746,Z6588,Z1746,Z1746⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7444 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4159 u84 84)⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u78 78) u79 79),Z5612,(R (R (R (R Z805 u72 72) u76 76) u78 78) u79 79),(R (R (R (R Z805 u72 72) u76 76) u78 78) u79 79)⟩,⟨(R u121 Z2115 121),(R Z6797 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3190 62),(R Z7728 u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z1098,Z5766,Z1098,Z1098⟩,⟨(R (R Z2292 u76 76) u100 100),Z6924,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3515,(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z5243 u117 117),Z163,Z163⟩,⟨(R u62 (R u14 Z1510 14) 62),Z6272,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2622,Z7203,Z2622,Z2622⟩,Z3801⟩,⟨⟨Z553,(R Z5513 u93 93),Z553,Z553⟩,⟨Z1805,Z6700,Z1805,Z1805⟩,⟨(R u57 Z2941 57),(R Z7499 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4415 u93 93)⟩,⟨⟨Z864,(R (R Z5654 u100 100) u102 102),Z864,Z864⟩,⟨Z2173,(R Z6830 u68 68),Z2173,Z2173⟩,⟨Z3318,Z7778,Z3318,Z3318⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5874 u68 68),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2344,(R Z6969 u116 116),Z2344,Z2344⟩,Z3574,(R (R (R Z5104 u84 84) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5268,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6392,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2660 u116 116),(R Z7276 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3859⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R (R Z5537 u93 93) u102 102),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1842,(R Z6735 u68 68),Z1842,Z1842⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7562 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4567⟩,⟨⟨(R u87 Z954 87),(R Z5678 u100 100),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2219,(R (R Z6861 u68 68) u116 116),Z2219,Z2219⟩,⟨Z3385,(R Z7830 u116 116),Z3385,Z3385⟩,(R (R Z4841 u76 76) u100 100)⟩,⟨⟨(R u120 Z1223 120),(R Z5980 u68 68),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u63 Z2415 63),Z7040,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3617,(R (R Z5128 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5160 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1369,Z6120,Z1369,Z1369⟩,⟨(R u121 Z2535 121),Z7078,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨(R u65 Z424 65),(R Z5431 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),Z6500,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,Z7379,Z2738,Z2738⟩,(R (R Z3977 u76 76) u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z5593 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1950 u40 40),(R Z6780 u68 68),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z3092 u64 64),(R Z7644 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R Z1047 u23 23),(R Z5730 u102 102),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2251,Z6894,Z2251,Z2251⟩,Z3458,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5223 u93 93) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1427,Z6224,Z1427,Z1427⟩,⟨Z2592,Z7154,Z2592,Z2592⟩,Z3756⟩,⟨⟨Z517,(R Z5462 u102 102),Z517,Z517⟩,⟨(R (R Z1761 u100 100) u102 102),Z6608,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 Z2836 63),(R Z7459 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4203⟩,⟨⟨(R u1 Z823 1),Z5619,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2123 121),(R Z6805 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7741 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z1103,Z5791,Z1103,Z1103⟩,⟨Z2308,Z6933,Z2308,Z2308⟩,Z3522,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5249 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1553,Z6292,Z1553,Z1553⟩,⟨Z2631,Z7223,Z2631,Z2631⟩,Z3808⟩,⟨⟨Z561,(R Z5519 u93 93),Z561,Z561⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6715 u68 68),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2954 121),(R Z7510 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4439⟩,⟨⟨Z897,(R (R (R Z5659 u100 100) u102 102) u117 117),Z897,Z897⟩,⟨(R Z2185 u122 122),(R (R Z6839 u28 28) u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3337,(R Z7796 u116 116),Z3337,Z3337⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5910,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2348,Z6988,Z2348,Z2348⟩,Z3591,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5283,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1638,(R Z6412 u28 28),Z1638,Z1638⟩,⟨(R Z2664 u116 116),Z7294,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3863⟩,⟨⟨(R u14 Z653 14),(R Z5549 u93 93),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1874,(R (R Z6746 u68 68) u116 116),Z1874,Z1874⟩,⟨(R u57 Z3020 57),(R Z7578 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4603⟩,⟨⟨Z971,(R Z5693 u100 100),Z971,Z971⟩,⟨Z2224,(R (R Z6872 u68 68) u116 116),Z2224,Z2224⟩,⟨Z3422,(R Z7851 u116 116),Z3422,Z3422⟩,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z5996 u68 68),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u112 Z2428 112),Z7049,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3633,(R (R Z5133 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5167 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1374,Z6156,Z1374,Z1374⟩,⟨(R u121 Z2548 121),Z7103,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u65 Z431 65),Z5437,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),Z6520,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2745 u61 61),Z7398,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5599 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1995 7),(R Z6785 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3107,(R Z7665 u116 116),Z3107,Z3107⟩,(R (R Z4759 u76 76) u84 84)⟩,⟨⟨Z1077,(R Z5745 u102 102),Z1077,Z1077⟩,⟨Z2258,(R Z6899 u116 116),Z2258,Z2258⟩,Z3489,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5231 u93 93) u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1461,Z6240,Z1461,Z1461⟩,⟨(R (R Z2608 u116 116) u122 122),Z7184,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3776⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5482,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1765,Z6640,Z1765,Z1765⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7475,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z4235⟩,⟨⟨(R u65 Z843 65),Z5626,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2151,(R Z6814 u68 68),Z2151,Z2151⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z7750 u28 28),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R Z1124 u94 94),Z5809,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2318 u61 61),Z6940,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3528,(R (R Z5091 u84 84) u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z5254 u100 100) u117 117),Z247,Z247⟩,⟨(R u63 Z1563 63),Z6316,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2635,Z7244,Z2635,Z2635⟩,Z3825⟩,⟨⟨(R Z571 u28 28),(R (R Z5524 u93 93) u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1826,(R Z6719 u68 68),Z1826,Z1826⟩,⟨(R u121 Z2958 121),Z7521,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4469 u100 100) u102 102)⟩,⟨⟨(R u90 Z910 90),(R Z5666 u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2189,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2189,Z2189⟩,⟨Z3352,Z7812,Z3352,Z3352⟩,(R Z4828 u76 76)⟩,⟨⟨Z1193,Z5950,Z1193,Z1193⟩,⟨(R u62 Z2365 62),Z7001,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3596,(R (R Z5116 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5301,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6436,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2670,Z7303,Z2670,Z2670⟩,Z3873⟩,⟨⟨(R u14 Z661 14),(R Z5561 u93 93),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1893,(R Z6751 u68 68),Z1893,Z1893⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7589 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4631⟩,⟨⟨Z977,(R Z5700 u100 100),Z977,Z977⟩,⟨Z2233,(R (R Z6881 u68 68) u116 116),Z2233,Z2233⟩,Z3428,(R (R Z4853 u76 76) u102 102)⟩,⟨⟨(R u90 Z1317 90),(R Z6016 u68 68),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7055,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3647,(R (R Z5139 u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5146 u84 84) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6052,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7066 u116 116),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3661⟩,⟨⟨(R u1 Z402 1),(R Z5421 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1672 1),Z6460,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2681,Z7337,Z2681,Z2681⟩,Z3878⟩,⟨⟨(R u14 Z675 14),(R Z5579 u93 93),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z6760 u68 68),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z3047 121),(R (R Z7595 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4687⟩,⟨⟨Z989,(R Z5712 u102 102),Z989,Z989⟩,⟨Z2240,Z6887,Z2240,Z2240⟩,Z3445,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5181 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1389,Z6188,Z1389,Z1389⟩,⟨Z2566,(R Z7128 u28 28),Z2566,Z2566⟩,Z3735⟩,⟨⟨(R u90 Z486 90),(R Z5444 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1726,Z6572,Z1726,Z1726⟩,⟨(R u62 Z2789 62),Z7419,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u14 Z770 14),(R Z5606 u102 102),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u57 Z2089 57),(R Z6794 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7708,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z1088,Z5759,Z1088,Z1088⟩,⟨Z2271,Z6918,Z2271,Z2271⟩,Z3505,(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨Z158,Z5238,Z158,Z158⟩,⟨(R Z1472 u61 61),Z6260,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2617,Z7193,Z2617,Z2617⟩,Z3786⟩,⟨⟨Z548,(R (R Z5510 u93 93) u102 102),Z548,Z548⟩,⟨Z1789,(R Z6668 u116 116),Z1789,Z1789⟩,⟨(R u57 Z2936 57),(R Z7491 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u65 Z854 65),Z5645,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2164,(R Z6821 u68 68),Z2164,Z2164⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7769,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5855,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2334,(R Z6957 u116 116),Z2334,Z2334⟩,Z3547,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R Z5263 u102 102),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102)⟩,⟨Z1606,Z6352,Z1606,Z1606⟩,⟨Z2657,Z7261,Z2657,Z2657⟩,Z3840⟩,⟨⟨Z615,(R (R Z5532 u93 93) u102 102),Z615,Z615⟩,⟨Z1834,(R Z6731 u68 68),Z1834,Z1834⟩,⟨(R u121 Z2963 121),Z7542,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4531 u102 102)⟩,⟨⟨(R Z940 u23 23),(R Z5674 u100 100),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2212,(R Z6856 u68 68),Z2212,Z2212⟩,⟨Z3372,(R Z7821 u116 116),Z3372,Z3372⟩,(R (R (R Z4838 u76 76) u100 100) u102 102)⟩,⟨⟨(R (R Z1207 u23 23) u56 56),(R Z5969 u68 68),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7032 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3614,(R (R Z5123 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5153 u84 84) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1358,Z6104,Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z7073,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3674⟩,⟨⟨(R u65 Z418 65),(R Z5426 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z6484,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2723,Z7366,Z2723,Z2723⟩,Z3882⟩,⟨⟨(R u7 Z707 7),(R Z5589 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1942,(R Z6775 u68 68),Z1942,Z1942⟩,⟨(R u121 Z3060 121),(R Z7632 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z1032,(R Z5723 u102 102),Z1032,Z1032⟩,⟨Z2245,(R Z6891 u28 28),Z2245,Z2245⟩,Z3452,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5209,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,Z6208,Z1393,Z1393⟩,⟨Z2582,Z7146,Z2582,Z2582⟩,Z3741⟩,⟨⟨Z503,(R (R Z5450 u100 100) u117 117),Z503,Z503⟩,⟨Z1758,Z6592,Z1758,Z1758⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7449 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4171 u84 84)⟩,⟨⟨Z811,(R Z5613 u117 117),Z811,Z811⟩,⟨(R u121 Z2117 121),(R Z6802 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z7732 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4773 u76 76) u102 102)⟩,⟨⟨Z1100,(R Z5775 u117 117),Z1100,Z1100⟩,⟨Z2295,Z6925,Z2295,Z2295⟩,Z3517,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z164,Z5245,Z164,Z164⟩,⟨(R u62 Z1515 62),Z6280,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2623,Z7204,Z2623,Z2623⟩,Z3803⟩,⟨⟨Z555,(R Z5515 u93 93),Z555,Z555⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z6704 u116 116),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2945 57),Z7500,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4427 u102 102)⟩,⟨⟨Z877,(R (R Z5655 u100 100) u102 102),Z877,Z877⟩,⟨Z2177,(R Z6835 u68 68),Z2177,Z2177⟩,⟨Z3322,(R Z7780 u116 116),Z3322,Z3322⟩,(R (R Z4818 u76 76) u93 93)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5878,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2345,Z6978,Z2345,Z2345⟩,Z3575,(R (R Z5105 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5273 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6400,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2661 u116 116),(R Z7288 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3860⟩,⟨⟨(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93),(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93)⟩,⟨(R Z1844 u40 40),(R Z6737 u68 68),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7566 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4571⟩,⟨⟨Z958,(R Z5681 u100 100),Z958,Z958⟩,⟨Z2220,(R Z6862 u68 68),Z2220,Z2220⟩,⟨Z3386,Z7831,Z3386,Z3386⟩,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u57 Z1248 57),(R Z5984 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2417 63),Z7042,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3618,(R (R Z5129 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5161 u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1370,Z6128,Z1370,Z1370⟩,⟨(R u121 Z2541 121),(R Z7080 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨(R u65 Z427 65),Z5433,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),Z6504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2740 u61 61),(R Z7381 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5594 u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1990 7),(R Z6782 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7652,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R Z1049 u23 23),(R Z5738 u102 102),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2252,Z6895,Z2252,Z2252⟩,Z3469,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5224 u93 93) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1433 90),(R Z6228 u116 116),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2596,(R Z7156 u116 116),Z2596,Z2596⟩,Z3757⟩,⟨⟨Z518,Z5465,Z518,Z518⟩,⟨(R Z1762 u100 100),Z6620,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2839 63),Z7461,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4215⟩,⟨⟨(R u1 Z828 1),Z5620,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u121 Z2125 121),(R Z6807 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),(R Z7742 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4782 u76 76)⟩,⟨⟨Z1108,Z5802,Z1108,Z1108⟩,⟨Z2310,Z6937,Z2310,Z2310⟩,Z3524,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5250 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1554,Z6300,Z1554,Z1554⟩,⟨Z2632,(R Z7225 u116 116),Z2632,Z2632⟩,Z3809⟩,⟨⟨Z564,(R (R (R Z5521 u93 93) u100 100) u102 102),Z564,Z564⟩,⟨Z1820,(R Z6716 u68 68),Z1820,Z1820⟩,⟨(R u121 Z2955 121),Z7513,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4447⟩,⟨⟨(R u90 Z899 90),(R (R Z5661 u100 100) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2186 u122 122),(R (R Z6840 u28 28) u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3339,Z7799,Z3339,Z3339⟩,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5918,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u62 Z2354 62),(R Z6990 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3593,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5287,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1649,Z6416,Z1649,Z1649⟩,⟨Z2665,Z7298,Z2665,Z2665⟩,Z3864⟩,⟨⟨(R u14 Z654 14),(R Z5554 u93 93),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1879,(R Z6748 u68 68),Z1879,Z1879⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4607 u117 117)⟩,⟨⟨Z973,(R (R Z5694 u100 100) u117 117),Z973,Z973⟩,⟨Z2225,(R Z6878 u68 68),Z2225,Z2225⟩,Z3424,(R (R Z4849 u76 76) u102 102)⟩,⟨⟨(R u121 Z1276 121),(R Z6000 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z7050,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3642,(R (R (R Z5134 u84 84) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5168 u84 84) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1375,Z6168,Z1375,Z1375⟩,⟨(R Z2556 u117 117),(R Z7105 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3716⟩,⟨⟨Z436,Z5438,Z436,Z436⟩,⟨Z1706,Z6524,Z1706,Z1706⟩,⟨Z2772,Z7400,Z2772,Z2772⟩,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5600 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1996 7),(R Z6786 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7671 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,(R (R Z4760 u76 76) u84 84)⟩,⟨⟨Z1078,(R (R Z5748 u102 102) u117 117),Z1078,Z1078⟩,⟨Z2262,Z6900,Z2262,Z2262⟩,Z3498,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1464,Z6244,Z1464,Z1464⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7186 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3778⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5484 u117 117),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1770,Z6644,Z1770,Z1770⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7477 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4247⟩,⟨⟨(R u65 Z845 65),(R Z5628 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2157,(R Z6815 u68 68),Z2157,Z2157⟩,⟨(R u63 Z3228 63),(R (R Z7752 u28 28) u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R (R Z4802 u76 76) u102 102)⟩,⟨⟨(R Z1126 u94 94),(R Z5812 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2319 u61 61),Z6942,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3531,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5256 u100 100),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u63 Z1566 63),Z6324,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2651,(R Z7248 u28 28),Z2651,Z2651⟩,Z3830⟩,⟨⟨(R Z572 u28 28),(R (R Z5526 u93 93) u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1827,(R Z6720 u68 68),Z1827,Z1827⟩,⟨(R u121 Z2959 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4471 u100 100) u102 102)⟩,⟨⟨(R Z913 u84 84),(R Z5667 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2194,(R Z6848 u68 68),Z2194,Z2194⟩,⟨Z3353,(R Z7813 u116 116),Z3353,Z3353⟩,(R Z4829 u76 76)⟩,⟨⟨Z1194,(R Z5956 u68 68),Z1194,Z1194⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7005,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3608,(R Z5117 u84 84)⟩⟩,⟨⟨⟨Z387,Z5305,Z387,Z387⟩,⟨(R (R Z1658 u94 94) u128 128),Z6440,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2674,(R Z7305 u116 116),Z2674,Z2674⟩,Z3874⟩,⟨⟨(R u14 Z663 14),(R (R Z5562 u93 93) u117 117),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1894,(R Z6753 u68 68),Z1894,Z1894⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7590 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4635 u117 117)⟩,⟨⟨Z980,(R (R Z5703 u100 100) u117 117),Z980,Z980⟩,⟨Z2236,(R (R Z6883 u68 68) u116 116),Z2236,Z2236⟩,Z3434,(R (R (R Z4855 u76 76) u102 102) u117 117)⟩,⟨⟨(R u90 Z1328 90),(R Z6020 u68 68),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u112 Z2487 112),Z7059,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3649,(R (R Z5140 u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5149 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6068,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7068,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3663⟩,⟨⟨(R u1 Z404 1),(R Z5422 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1674 1),Z6468,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2682,Z7346,Z2682,Z2682⟩,Z3879⟩,⟨⟨(R u14 Z676 14),(R (R Z5582 u93 93) u117 117),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R Z6762 u68 68) u116 116),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z3048 121),(R Z7596 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4695 u117 117)⟩,⟨⟨(R Z992 u28 28),(R (R Z5713 u102 102) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2241,Z6888,Z2241,Z2241⟩,Z3446,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5185 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1390,Z6192,Z1390,Z1390⟩,⟨Z2572,(R (R Z7135 u28 28) u116 116),Z2572,Z2572⟩,Z3737⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5445 u100 100),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1729,Z6576,Z1729,Z1729⟩,⟨(R u62 Z2790 62),(R Z7421 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4139 u84 84)⟩,⟨⟨(R u14 Z772 14),Z5608,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u57 Z2095 57),(R Z6795 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7710 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4769 u76 76)⟩,⟨⟨Z1089,Z5762,Z1089,Z1089⟩,⟨(R u112 Z2274 112),Z6919,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3506,(R (R Z5062 u84 84) u102 102)⟩⟩,⟨⟨⟨Z161,Z5239,Z161,Z161⟩,⟨(R u62 Z1504 62),Z6264,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2619,Z7198,Z2619,Z2619⟩,Z3789⟩,⟨⟨Z550,(R Z5511 u93 93),Z550,Z550⟩,⟨Z1790,Z6672,Z1790,Z1790⟩,⟨(R u57 Z2937 57),Z7497,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5648 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2166,(R (R Z6827 u68 68) u116 116),Z2166,Z2166⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7772,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5858 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2336,Z6960,Z2336,Z2336⟩,Z3550,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R (R Z5264 u102 102) u117 117),(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨Z1608,Z6368,Z1608,Z1608⟩,⟨Z2658,Z7268,Z2658,Z2658⟩,Z3854⟩,⟨⟨Z625,(R (R Z5534 u93 93) u102 102),Z625,Z625⟩,⟨Z1838,(R Z6732 u68 68),Z1838,Z1838⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7544 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4535 u102 102)⟩,⟨⟨(R Z942 u23 23),(R Z5675 u100 100),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2213,(R Z6857 u68 68),Z2213,Z2213⟩,⟨Z3382,Z7827,Z3382,Z3382⟩,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),(R Z5972 u68 68),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2401,Z7037,Z2401,Z2401⟩,Z3615,(R Z5125 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5155 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1363 u28 28),Z6108,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),Z7074,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩,⟨⟨(R u65 Z421 65),(R (R Z5427 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),(R Z6488 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2729,Z7373,Z2729,Z2729⟩,Z3883⟩,⟨⟨(R u7 Z710 7),(R Z5590 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1945 u40 40),(R (R Z6777 u68 68) u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z3069 u127 127),Z7639,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4753 u76 76) u84 84)⟩,⟨⟨(R Z1044 u23 23),(R Z5726 u102 102),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2246,Z6892,Z2246,Z2246⟩,Z3454,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5210 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1421 90),Z6212,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2585,Z7148,Z2585,Z2585⟩,Z3753⟩,⟨⟨Z514,(R Z5452 u100 100),Z514,Z514⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6596 u116 116),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u126 Z2816 126),(R (R Z7451 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5615,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2119 121),(R Z6803 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3192 62),(R Z7737 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4774 u76 76)⟩,⟨⟨Z1101,Z5777,Z1101,Z1101⟩,⟨Z2299,Z6928,Z2299,Z2299⟩,Z3519,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z165,(R (R Z5247 u100 100) u102 102),Z165,Z165⟩,⟨(R u62 (R u14 Z1516 14) 62),Z6284,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2626,Z7211,Z2626,Z2626⟩,Z3805⟩,⟨⟨Z557,(R Z5516 u93 93),Z557,Z557⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6708,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2947 57),Z7503,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4431⟩,⟨⟨(R Z885 u26 26),(R (R Z5657 u100 100) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2180,(R (R Z6837 u68 68) u116 116),Z2180,Z2180⟩,⟨Z3326,(R Z7792 u116 116),Z3326,Z3326⟩,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5890,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2346,(R Z6980 u116 116),Z2346,Z2346⟩,Z3579,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5275,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6404,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2662 u116 116),(R Z7292 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3861⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R (R Z5540 u93 93) u102 102),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨Z1871,(R Z6739 u68 68),Z1871,Z1871⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩,(R Z4575 u117 117)⟩,⟨⟨(R u87 Z961 87),(R (R Z5683 u100 100) u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2222,(R Z6865 u68 68),Z2222,Z2222⟩,⟨Z3388,(R Z7832 u116 116),Z3388,Z3388⟩,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z5988 u68 68),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u63 Z2418 63),Z7044,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3619,(R (R Z5130 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5163 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1372,(R Z6132 u28 28),Z1372,Z1372⟩,⟨(R u121 Z2542 121),Z7096,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨(R u65 Z428 65),Z5434,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),Z6508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2741 u61 61),Z7387,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5596 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1992 7),(R (R Z6783 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7654,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R (R Z4757 u76 76) u84 84) u102 102)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5739 u102 102) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2256,Z6897,Z2256,Z2256⟩,Z3471,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5227 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6232,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2605,(R Z7168 u116 116),Z2605,Z2605⟩,Z3763⟩,⟨⟨Z519,Z5467,Z519,Z519⟩,⟨(R Z1763 u102 102),Z6628,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z7466 u116 116),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z4219⟩,⟨⟨(R u1 Z830 1),(R Z5621 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u121 Z2126 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),(R Z7744 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z1114,Z5805,Z1114,Z1114⟩,⟨Z2313,Z6938,Z2313,Z2313⟩,Z3525,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5252 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u63 Z1557 63),Z6304,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2633,Z7227,Z2633,Z2633⟩,Z3823⟩,⟨⟨(R Z569 u28 28),(R (R Z5522 u93 93) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1821,(R Z6717 u68 68),Z1821,Z1821⟩,⟨(R u121 Z2956 121),Z7518,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u90 Z907 90),(R Z5663 u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2187 u122 122),(R (R Z6841 u28 28) u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3341,(R Z7801 u116 116),Z3341,Z3341⟩,(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R u87 Z1177 87),Z5930,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u62 Z2356 62),(R Z6997 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3594,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5290,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6424,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2668,Z7299,Z2668,Z2668⟩,Z3866⟩,⟨⟨(R u14 Z656 14),(R (R Z5555 u93 93) u117 117),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1885,(R Z6749 u68 68),Z1885,Z1885⟩,⟨(R u57 Z3022 57),(R Z7586 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4615⟩,⟨⟨Z974,(R Z5696 u100 100),Z974,Z974⟩,⟨Z2226,(R (R Z6879 u68 68) u116 116),Z2226,Z2226⟩,Z3425,(R (R Z4850 u76 76) u102 102)⟩,⟨⟨(R u121 Z1277 121),(R Z6004 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z7051 u116 116),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3644,(R (R Z5136 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5170 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1376,Z6172,Z1376,Z1376⟩,⟨Z2560,Z7121,Z2560,Z2560⟩,Z3719⟩,⟨⟨Z440,(R Z5439 u117 117),Z440,Z440⟩,⟨Z1712,(R Z6528 u116 116),Z1712,Z1712⟩,⟨(R u62 Z2777 62),Z7407,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4027 u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5602 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1997 7),(R Z6789 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7688 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z1079,Z5753,Z1079,Z1079⟩,⟨(R Z2264 u48 48),Z6903,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3500,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5235 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1469 u61 61),Z6248,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2611 u122 122),Z7189,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3780⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5497,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1773,Z6652,Z1773,Z1773⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z7484 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4351⟩,⟨⟨(R u65 Z847 65),Z5630,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2159,(R (R Z6816 u68 68) u116 116),Z2159,Z2159⟩,⟨(R u63 Z3229 63),(R Z7753 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R Z4803 u76 76)⟩,⟨⟨(R Z1127 u94 94),Z5826,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2320 u61 61),(R Z6944 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3534,(R Z5094 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5258 u102 102),Z270,Z270⟩,⟨(R Z1574 u23 23),Z6328,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2652,(R Z7253 u28 28),Z2652,Z2652⟩,Z3833⟩,⟨⟨Z599,(R (R Z5527 u93 93) u100 100),Z599,Z599⟩,⟨Z1828,(R Z6725 u68 68),Z1828,Z1828⟩,⟨(R u121 Z2960 121),Z7531,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4495 u100 100)⟩,⟨⟨Z917,(R (R Z5668 u100 100) u117 117),Z917,Z917⟩,⟨Z2196,(R Z6849 u68 68),Z2196,Z2196⟩,⟨Z3355,Z7814,Z3355,Z3355⟩,(R Z4832 u76 76)⟩,⟨⟨Z1199,(R Z5960 u68 68),Z1199,Z1199⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7012,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3609,(R Z5118 u84 84)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5308 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,Z6448,Z1659,Z1659⟩,⟨Z2675,Z7316,Z2675,Z2675⟩,Z3875⟩,⟨⟨(R u14 Z666 14),(R (R Z5573 u93 93) u117 117),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1895,(R (R Z6754 u28 28) u68 68),Z1895,Z1895⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4643⟩,⟨⟨Z982,(R Z5708 u102 102),Z982,Z982⟩,⟨Z2237,Z6884,Z2237,Z2237⟩,Z3437,(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z6024 u68 68) u116 116),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z7060,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3651,(R (R Z5142 u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24919 ok24919)
