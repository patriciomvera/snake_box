import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s34739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 1044953874765250648) (lf 90117)) (node (lf 55528357437477) (lf 8412553052910864777244) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906183) (lf 8412724213885960978504) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474179749) (lf 7305631311597431685142) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 123151745286184) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 1071931485487005704) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15973761226) (lf 8781397864592202580000) (lf 15973761226) (lf 15973761226))) (node (node (lf 7674638256168252833928) (lf 837769590141796363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 8412670155297269645356) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 8560262102494514708488) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988130267224) (lf 1044939578295517222) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 15944730714125) (lf 1035944469373550603) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 7822320309438543102010) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690001999) (lf 7969885229540465754124) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 909834889216999492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 8486403079600620503068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 114361558548502) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10537279629) (lf 981870486713761803) (lf 10537279629) (lf 10537279629)) (node (lf 11879702699) (lf 1117009263874179112) (lf 11879702699) (lf 11879702699)) (node (lf 51132995624981) (lf 8781370829800298774536) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449976881) (lf 114361961283616) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 102258876825611) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 837769590544482358) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 999876089398591500) (lf 16711885015) (lf 16711885015)) (node (lf 2105565) (lf 8560081977201117233194) (lf 2105565) (lf 2105565))) (node (node (lf 120956816408716) (lf 1117012563684425818) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907571875973) (lf 8412724206189379584058) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926708908190) (lf 104463939616788) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 127557308973160) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 8486529180390187106332) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832722061) (lf 9150612001129799385178) (lf 14832722061) (lf 14832722061)) (node (lf 8781695141208057757862) (lf 1044949472826425366) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187979) (lf 9060220968) (lf 1187979) (lf 1187979)) (node (lf 3288703017) (lf 7822239236948668891180) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 936845488643506184) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 828753601907441700) (lf 679987) (lf 679987))) (node (node (lf 14563860617) (lf 116553870213131) (lf 14563860617) (lf 14563860617)) (node (lf 4362575931) (lf 8043681236124437119030) (lf 4362575931) (lf 4362575931)) (node (lf 12765570287955625000986) (lf 8191048000041778364428) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 1044936280431722544) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 85766202261532) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 1035944469373550656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345490641) (lf 114360349671444) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 1071965575716913222) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 12550774955) (lf 981884780365135912) (lf 12550774955) (lf 12550774955)) (node (lf 14027448523) (lf 630578715964833800) (lf 14027448523) (lf 14027448523)) (node (lf 8121032777) (lf 972881983452151834) (lf 8121032777) (lf 8121032777))) (node (node (lf 1140957193) (lf 837764092583575563) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 963864884029161516) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 7969876220142187741192) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 828759099599880230) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897410068490) (lf 954873081225707592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223011872) (lf 8486484158687564480566) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510321749) (lf 828759097855049740) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7969903263730184568880) (lf 3211535) (lf 3211535))) (node (node (lf 15100813457) (lf 9150359765465805717532) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745223) (lf 1117019159478976576) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778806339) (lf 114362363183124) (lf 6778806339) (lf 6778806339)) (node (lf 3506497) (lf 8781623064364780814404) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 1071984268622545000) (lf 155659)) (node (lf 11611185315) (lf 954848888547180572) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 9150611991234194735176) (lf 114912455598217) (lf 114912455598217)) (node (lf 125909249589412) (lf 6494001593950499291158) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 614411) (lf 9060220939) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 954873077803057192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 7305586267904576503816) (lf 6107619411) (lf 6107619411)) (node (lf 893029) (lf 936845490254118944) (lf 893029) (lf 893029))) (node (node (lf 1812127763) (lf 900819985864507403) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 8265105209906579554348) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 720652908340871180) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303956185273) (lf 7969885243834116915238) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129505521677) (lf 981902372551442443) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953868501719538221060) (lf 8412616119798322495546) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376087583) (lf 8781559983183671934988) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 1044942878038360132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 8412670146501176623132) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 8486484176279750525014) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805324288199) (lf 114361961201686) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11610988677) (lf 1026906483658555403) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 1117010363385823272) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 855774098280972296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657385143260479536) (lf 7305793446681575456800) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10256777044238822162438) (lf 954865381221548043) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414163272303001642) (lf 8412553067204515938358) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 136903762026697) (lf 7305586270103599759372) (lf 136903762026697) (lf 136903762026697)) (node (lf 25636552798) (lf 114361961365546) (lf 25636552798) (lf 25636552798))) (node (node (lf 2214846487) (lf 1035951066443415563) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 9150620990736868098106) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690051161) (lf 104464342319124) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326247) (lf 1071975470918910040) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929636) (lf 94562295316520) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120960239354052) (lf 9150621011627589025888) (lf 120960239354052) (lf 120960239354052)) (node (lf 1908841) (lf 828750302701420570) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 116557292929064) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 8412535047308448284716) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151126) (lf 114361558433800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 828759099465662500) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 117657073008704) (lf 14564139169) (lf 14564139169)) (node (lf 4362575901) (lf 9150485880549023481910) (lf 4362575901) (lf 4362575901)) (node (lf 122610245066907) (lf 855771899526119436) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 114361961414704) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293663) (lf 981870486713860124) (lf 53330676293663) (lf 53330676293663)) (node (lf 127007486189767) (lf 1026938369496236096) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890896033) (lf 882802288551657492) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522871) (lf 130855843905646) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1116992771199516712) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 675614712372822024) (lf 13893198023) (lf 13893198023)) (node (lf 128108608659657) (lf 8781541976481743814682) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473609) (lf 954857684640038923) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 1035922479140831276) (lf 12416606373) (lf 12416606373)) (node (lf 8191327264458147414166) (lf 936857583271591944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 7969786164642314584102) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 1008916276754251848) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 14832853205) (lf 104465953816588) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 8560262124484747264048) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 8412670170690432434248) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789603) (lf 999907975236206612) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 999913479773864006) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 1026906483658850332) (lf 15369347237) (lf 15369347237)) (node (lf 128107668971721) (lf 8486466160781729382484) (lf 128107668971721) (lf 128107668971721)) (node (lf 61029942616103) (lf 855780696290361366) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1663115) (lf 774704900767711243) (lf 1663115) (lf 1663115)) (node (lf 96768634421388) (lf 1026930672914726952) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 8191029983444245594120) (lf 14295916739) (lf 14295916739)) (node (lf 909415) (lf 882806692772347936) (lf 909415) (lf 909415))) (node (node (lf 12013756563) (lf 1008906381149601846) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 8412697176895033917484) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764553) (lf 792710503452540940) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058410315186360) (lf 972891879862108198) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280076) (lf 1035945571099918422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571876035) (lf 8265096210403906191418) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195735) (lf 1071971069919608844) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522845) (lf 999907981276201030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 9150548916650155622428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663171) (lf 9150593984532266614870) (lf 1663171) (lf 1663171)) (node (lf 131407143526567) (lf 936856484699471894) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 1116978477548142603) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 1117012562409111592) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 828753600028393480) (lf 121510599237829) (lf 121510599237829)) (node (lf 974965) (lf 8781541979780278698016) (lf 974965) (lf 974965))) (node (node (lf 14429708439) (lf 1026922976333217803) (lf 14429708439) (lf 14429708439)) (node (lf 1414162721943142426) (lf 963870381587300406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272265) (lf 6272586616372495335436) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 972891880130543658) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1117018060974129252) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 1008916274136809536) (lf 56629748359235) (lf 56629748359235)) (node (lf 1585320401457348696) (lf 792723697592205332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162411) (lf 891820491110137924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 981879282806915112) (lf 1400875) (lf 1400875)) (node (lf 120960239304844) (lf 792723702222815268) (lf 120960239304844) (lf 120960239304844)) (node (lf 7047274569) (lf 7305649328194964455450) (lf 7047274569) (lf 7047274569))) (node (node (lf 1302663) (lf 123151745089547) (lf 1302663) (lf 1302663)) (node (lf 11879678096) (lf 7379535393577343860780) (lf 11879678096) (lf 11879678096)) (node (lf 122610110881991) (lf 1071957875511640072) (lf 122610110881991) (lf 122610110881991)) (node (lf 135255098540210) (lf 104465954013220) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 118759605141654) (lf 123151745286155) (lf 118759605141654) (lf 118759605141654)) (node (lf 860289795624386718) (lf 8486457137089800208438) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999920078253867162) (lf 8781370831999322030092) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 936856486444302384) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164884652048) (lf 6715389547731715719196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486430125394151096454) (lf 1026940568519524416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345375905) (lf 972874282441244692) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473723) (lf 936857587298123844) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 1008908577555300392) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 792708304429285384) (lf 16040714439) (lf 16040714439)) (node (lf 136355080093924) (lf 1071971070859132954) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456909) (lf 1008900883591462956) (lf 11879456909) (lf 11879456909)) (node (lf 1507492) (lf 8043681230626878980140) (lf 1507492) (lf 1507492)) (node (lf 9076798001593970114710) (lf 8781541966586139164680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 891813892429758502) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073868947) (lf 1035937874786959432) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 900822184887844922) (lf 13356277955) (lf 13356277955)) (node (lf 1843421) (lf 114361961119756) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 108864403341382) (lf 3277077) (lf 3277077))) (node (node (lf 15235063971) (lf 8412535038512355262492) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098123517960) (lf 8265105225299742343240) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1859779) (lf 118761215164436) (lf 1859779) (lf 1859779)) (node (lf 3260743) (lf 8560262136579375169606) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7896107269240841109532) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 8486484175180238897236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798886) (lf 8781442895090918227990) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887652990688889487364) (lf 85766202163211) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 981901273039798312) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 7969687068957837836296) (lf 14430134419) (lf 14430134419)) (node (lf 16040911055) (lf 999900283084193824) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243008891726479364) (lf 1035927978913873974) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651925142) (lf 9150593961442522431532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 891789696731086860) (lf 136904298930391) (lf 136904298930391)) (node (lf 893021) (lf 8781623047872106397734) (lf 893021) (lf 893021))) (node (node (lf 121506840682637) (lf 1008926169741606923) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295834821) (lf 9150548933142830039098) (lf 14295834821) (lf 14295834821)) (node (lf 122610245099679) (lf 114359275798548) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277089) (lf 999910180299456586) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 9150566931048665137180) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027415749) (lf 8412724223781565628506) (lf 14027415749) (lf 14027415749)) (node (lf 131407143297191) (lf 8781541974282720559126) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 100059182333963) (lf 385055) (lf 385055)) (node (lf 35737416622121) (lf 1117018059967332392) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960574963908) (lf 936842190108573704) (lf 120960574963908) (lf 120960574963908)) (node (lf 974931) (lf 1071971071261786144) (lf 974931) (lf 974931))) (node (node (lf 10805764233) (lf 1116994971498381370) (lf 10805764233) (lf 10805764233)) (node (lf 104466155454634) (lf 1035927976698970166) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 891813893100847152) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 1117019159478976523) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 963886874261880896) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025212113) (lf 792724797103849492) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375405) (lf 114362498400326) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 1116987273641295912) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 1044931878425788464) (lf 7449731147) (lf 7449731147)) (node (lf 7047258185) (lf 104465953931290) (lf 7047258185) (lf 7047258185))) (node (node (lf 1695903) (lf 126450682626059) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 8412553061706957799468) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 972881982244192264) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 936857585150640164) (lf 991351) (lf 991351))) (node (node (lf 50031738724379) (lf 126452897726528) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015575691422) (lf 8486466144289054965814) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 7453232280287582666764) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7969885249331675054128) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 8043555121041219354652) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 1035951066443415616) (lf 1646665) (lf 1646665)) (node (lf 9445746397715736690848) (lf 13960151060) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375425) (lf 7969903274725300846660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (node (lf 90673421184014633310388236) (lf 109955995140136) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101206729) (lf 114358336258056) (lf 15101206729) (lf 15101206729)) (node (lf 136355080077512) (lf 6494001599448057430048) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14026940553) (lf 1035922479140667403) (lf 14026940553) (lf 14026940553)) (node (lf 1396180759362289686) (lf 9150485875051465343020) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66526426882133) (lf 999913475613114376) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 963886877550231636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 1008908577555349562) (lf 13624729795) (lf 13624729795)) (node (lf 1810589) (lf 936856484028383244) (lf 1810589) (lf 1810589)) (node (lf 3227927) (lf 122058542874718) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 7822257242551085383708) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 8265123239698251857992) (lf 110514274869385) (lf 110514274869385)) (node (lf 107598678076773038304280644) (lf 1044953867785797652) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162443) (lf 8781695123058330501190) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 1071975472529522776) (lf 155653)) (node (lf 10773096719422698307588) (lf 8486340029205837201436) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595147913) (lf 8486511190180933402696) (lf 128106595147913) (lf 128106595147913)) (node (lf 127558718603460) (lf 936836693489877014) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 125351036977192) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 5682272789415183171592) (lf 1728595) (lf 1728595)) (node (lf 15973761194) (lf 7305676353091263610912) (lf 15973761194) (lf 15973761194))) (node (node (lf 1204243) (lf 100059853537291) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8486457131592242069548) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 8781623031379431981064) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956299993) (lf 1071961176059789350) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 7896107285733515526202) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 8560181039900245147660) (lf 6510338135) (lf 6510338135)) (node (lf 3195163) (lf 114362364133444) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 9150485866255372320796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 9150611997831264501844) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726957799) (lf 999900282413105174) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11611021453) (lf 981870490002604060) (lf 11611021453) (lf 11611021453)) (node (lf 11879702695) (lf 981902372551442472) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076821) (lf 6125057697579801018376) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449944113) (lf 972881983854805024) (lf 7449944113) (lf 7449944113))) (node (node (lf 47832446984211) (lf 900822189115768890) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 7379535399074901999670) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 1044912086343385100) (lf 123709622493385) (lf 123709622493385)) (node (lf 2097372) (lf 104465954062378) (lf 2097372) (lf 2097372))) (node (node (lf 120957017759884) (lf 1026943869403299936) (lf 120957017759884) (lf 120957017759884)) (node (lf 15369674949) (lf 8486511182484352008250) (lf 15369674949) (lf 15369674949)) (node (lf 1008928926440472734) (lf 114359544266772) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227943) (lf 130855843856494) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 9150611967044938924060) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832771269) (lf 9150621008329054142554) (lf 14832771269) (lf 14832771269)) (node (lf 9076843046387410583718) (lf 8560262110191096102934) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 4295294987) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 7896026213243641315372) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 7969786148149640167432) (lf 48934106488855) (lf 48934106488855)) (node (lf 13651122103079349665842) (lf 936839992964333604) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14564139159) (lf 116557561364544) (lf 14564139159) (lf 14564139159)) (node (lf 4094124077) (lf 8265042165009354391606) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955624935450) (lf 8559982881516640485388) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3449251) (lf 1071957878195994672) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 900805692213231644) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 1117009263874179136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025113761) (lf 972868784883023892) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 118761216000088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 1008906378532012072) (lf 12550791339) (lf 12550791339)) (node (lf 14027448519) (lf 7305541231908302716936) (lf 14027448519) (lf 14027448519)) (node (lf 8121032745) (lf 1044939577490210842) (lf 8121032745) (lf 8121032745))) (node (node (lf 2214731789) (lf 94562295316491) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 981879282807078956) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 8560172030501967134728) (lf 135804653068439) (lf 135804653068439)) (node (lf 974935) (lf 7231916401692590342182) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 963880280480464968) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187618913386528) (lf 9150566945342316298294) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321693) (lf 855780695619272716) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 972891880533196848) (lf 3244303) (lf 3244303))) (node (node (lf 1008894837821505680) (lf 6863008536317934354460) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964745) (lf 7896161336625625464904) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023779) (lf 999906875724562452) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7969903275824812474438) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3473751) (lf 8781695132953935151192) (lf 286731)) (node (lf 125905692565667) (lf 963856087936139292) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906181) (lf 9150620998433449492552) (lf 128107668906181) (lf 128107668906181)) (node (lf 127558718357668) (lf 828753600967917590) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1155211) (lf 126452897726475) (lf 1155211) (lf 1155211)) (node (lf 96768634470564) (lf 963880277192015912) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839151123) (lf 7453160220494521352200) (lf 5839151123) (lf 5839151123)) (node (lf 892973) (lf 8560081971703559094304) (lf 892973) (lf 892973))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 8486466138791496826924) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495457864) (lf 738667307118788620) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956054201) (lf 8191246172719034187814) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537050976269) (lf 1008923973335646294) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 8486403096093294919738) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376054863) (lf 972891878117277708) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 1071964475802632260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 9150539909450900865052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 9150566962934502342742) (lf 14698537163) (lf 14698537163)) (node (lf 135805324288167) (lf 972881983183716374) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11611119757) (lf 1035913685262712860) (lf 11611119757) (lf 11611119757)) (node (lf 12819226795) (lf 1008926169741606952) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 936838891573641224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 202317522370608) (lf 936856485370560544) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 10256777044239291965446) (lf 963872583899070522) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414163272303001626) (lf 9150422830154240180278) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14564368585) (lf 936831195260567564) (lf 14564368585) (lf 14564368585)) (node (lf 25636487262) (lf 936857585553293354) (lf 25636487262) (lf 25636487262))) (node (node (lf 6375612447) (lf 1117015861950873696) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 954873077803057216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690051105) (lf 114359946969108) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408169) (lf 1044957171689521246) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 900814488306286632) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114362766885004) (lf 9150621013826612281444) (lf 114362766885004) (lf 114362766885004)) (node (lf 7047274597) (lf 855771900465643546) (lf 7047274597) (lf 7047274597))) (node (node (lf 1302667) (lf 116553870016523) (lf 1302667) (lf 1302667)) (node (lf 11879694508) (lf 8486322023603420708908) (lf 11879694508) (lf 11879694508)) (node (lf 103367511405016791359471638) (lf 972878683709308936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 855780697229885476) (lf 1859795) (lf 1859795))) (node (node (lf 14564139145) (lf 119855827861568) (lf 14564139145) (lf 14564139145)) (node (lf 4094009373) (lf 8043735279319965663286) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 7305631306099873546252) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 972881984928546864) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293661) (lf 1008892084880736284) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023060679) (lf 1035945568885194816) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345441489) (lf 891809487940616212) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 999917877283504216) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134925950981) (lf 3391869) (lf 40134925950981) (lf 40134925950981)) (node (lf 26941055131685) (lf 102258876825640) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 720650709317615624) (lf 14966972619) (lf 14966972619)) (node (lf 136904835915977) (lf 972891879056801818) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288604689) (lf 963864887317676076) (lf 3288604689) (lf 3288604689)) (node (lf 12349489316) (lf 1116987273641459756) (lf 12349489316) (lf 12349489316)) (node (lf 9076798002144061571222) (lf 7969885227341442498568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8560081975002093977638) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073885339) (lf 1026930675263766600) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 1810651) (lf 114361558466572) (lf 1810651) (lf 1810651)) (node (lf 3178773) (lf 8560289146082511536176) (lf 3178773) (lf 3178773))) (node (node (lf 11208532131) (lf 7896026204447548293148) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 8486457146985404858440) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892579) (lf 1071965570347876372) (lf 1892579) (lf 1892579)) (node (lf 3162439) (lf 1044949476047650886) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1035913683047809052) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013001) (lf 9150548947436481200212) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273252903) (lf 936845489583030294) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 819740903148535836) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1035937872303685672) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 828747002958528520) (lf 14295916691) (lf 14295916691)) (node (lf 7449927727) (lf 891813892027105312) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 8486484153190006341676) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 101164465160204) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315055288) (lf 999913477626380326) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 88521223397517) (lf 1035945568885194763) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295802051) (lf 8412670162993851039802) (lf 14295802051) (lf 14295802051)) (node (lf 123710025195727) (lf 8781623033578455236620) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 1044943977549987910) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8265123215508996046876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1794251) (lf 8486529212276024311894) (lf 1794251) (lf 1794251)) (node (lf 127008828350631) (lf 936857584211116054) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 94567060045864) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1026943867054456872) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573217476) (lf 936839991085285384) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958547) (lf 936859783905493024) (lf 958547) (lf 958547))) (node (node (lf 14429905047) (lf 1035930175722176523) (lf 14429905047) (lf 14429905047)) (node (lf 105015911276699) (lf 981884780365217846) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 6493947545257412608012) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 1044949474168602666) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 1117018059967332363) (lf 10805829787) (lf 10805829787)) (node (lf 47834058006599) (lf 1026930672914726976) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600517664) (lf 114360215437332) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195179) (lf 114362364182596) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1008900880973791272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 101166881873968) (lf 1695823) (lf 1695823)) (node (lf 7047274537) (lf 828753601236353050) (lf 7047274537) (lf 7047274537))) (node (node (lf 1433735) (lf 125353386082344) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 7822257251347178405932) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 882809989696618504) (lf 122610110881943) (lf 122610110881943)) (node (lf 991349) (lf 114361558663204) (lf 991349) (lf 991349))) (node (node (lf 118759605059720) (lf 125353386082368) (lf 118759605059720) (lf 118759605059720)) (node (lf 105015844192430) (lf 9150539923744552026166) (lf 105015844192430) (lf 105015844192430)) (node (lf 999920078253801626) (lf 855774098549407756) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 7969876242132420296752) (lf 3293449) (lf 3293449))) (node (node (lf 10625756967207516225552) (lf 6862963500321660567580) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486466154191170060422) (lf 1035947767908483136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005191888) (lf 1071953475719790612) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506491) (lf 7969885260326791331908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 1026922976333217832) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 101164196724744) (lf 16040845519) (lf 16040845519)) (node (lf 128108541542600) (lf 7305649331493499338784) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940557) (lf 1008900880973791243) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 8265042159511796252716) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 936859782294880264) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 909828290939273254) (lf 16577781975) (lf 16577781975))) (node (node (lf 6862900449933387776138) (lf 1117002667811340360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 954865381221597242) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 999903580276899852) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 111063426596938) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 8412679177889687191624) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859747) (lf 122059750096916) (lf 1859747) (lf 1859747)) (node (lf 3293511) (lf 8781623065464292442182) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 8043681221830785957916) (lf 30239321546787) (lf 30239321546787)) (node (lf 7969930299079227113608) (lf 9150566961834990714964) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108203214755541699262988326) (lf 104465953898518) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9887652997285959254020) (lf 900805696441352220) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154468903) (lf 1008922871206674472) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 828750301493461000) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 1044936279357980704) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 1116992772206690358) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 8486529189186280128556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 909804095509004300) (lf 15101272279) (lf 15101272279)) (node (lf 892989) (lf 8560289140584953397286) (lf 892989) (lf 892989))) (node (node (lf 87971467575436) (lf 1026940568519524363) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369576645) (lf 8265123232001670463546) (lf 15369576645) (lf 15369576645)) (node (lf 1008928926708973774) (lf 972859988789870612) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195173) (lf 1044946176573243466) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 8412724189696705167388) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027415693) (lf 8486511200076538052698) (lf 14027415693) (lf 14027415693)) (node (lf 135805189808295) (lf 936859783234404374) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 102263641554984) (lf 647199) (lf 647199)) (node (lf 3288719401) (lf 1117019159478976552) (lf 3288719401) (lf 3288719401)) (node (lf 120960776315076) (lf 828759097586614280) (lf 120960776315076) (lf 120960776315076)) (node (lf 974899) (lf 8560262115688654241824) (lf 974899) (lf 974899))) (node (node (lf 12416458903) (lf 109960223064128) (lf 12416458903) (lf 12416458903)) (node (lf 104466155454618) (lf 1116992771199598646) (lf 104466155454618) (lf 104466155454618)) (node (lf 52233044189211) (lf 7453178237092054122508) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 114361558761520) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 1117019160754192486) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 981901273039798336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179345) (lf 101166210138132) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 972886383914582086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 100059853537320) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 12752191605) (lf 6375989319) (lf 6375989319)) (node (lf 7047258153) (lf 882806692369694746) (lf 7047258153) (lf 7047258153))) (node (node (lf 1695919) (lf 136348502523944) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 9150422824656682041388) (lf 1466531) (lf 1466531)) (node (lf 122609976631447) (lf 1044939576282251272) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 972891879727890468) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 126450682822667) (lf 50031738740763) (lf 50031738740763)) (node (lf 860289795624386718) (lf 9150548930943806783542) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321755) (lf 936839991353720844) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 8560181059691454447664) (lf 3244301) (lf 3244301))) (node (node (lf 10805813393) (lf 8264916049926136627228) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 1117015860944044096) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746396616225063072) (lf 13960200212) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3408193) (lf 972891881875374148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 3408255) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238059478307651596) (lf 116553870213160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399313) (lf 972852292208459784) (lf 14027399313) (lf 14027399313)) (node (lf 16040878251) (lf 828753601639006240) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879587985) (lf 1116987274648551468) (lf 11879587985) (lf 11879587985)) (node (lf 1396180759362191382) (lf 7896161321232462676012) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332287348809) (lf 1044949471886901256) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164312) (lf 1044936279760633894) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1026922976333267002) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 7969876222341210996748) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 127556101013608) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 7896044218846057807900) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013063) (lf 8412697192288196706376) (lf 119311039013063) (lf 119311039013063)) (node (lf 107598678076773038304280612) (lf 1044957166320730132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195211) (lf 972891882278027338) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 1044957173300133982) (lf 286725)) (node (lf 88255274378863047984037892) (lf 9150422815860589019164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013061) (lf 9150593976835685220424) (lf 119311039013061) (lf 119311039013061)) (node (lf 127558718603428) (lf 7305649325995941199894) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 221195) (lf 85771235328007) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 126450682822696) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 6493929528659879837704) (lf 5839167571) (lf 5839167571)) (node (lf 15973564586) (lf 828759099197227040) (lf 15973564586) (lf 15973564586))) (node (node (lf 1543675923) (lf 900819985864507399) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 675616911396077580) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 936856485773213734) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537319477269) (lf 1117009263874179083) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042054213) (lf 8043681238323460374586) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087639) (lf 8781541968785162420236) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 972885284000301124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 8043735265026314502172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1486230763019452426) (lf 9150621005030519259220) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 131407277777095) (lf 1044936278686892054) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293049477) (lf 1008892084880637963) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 1008923970718318632) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 6493992579054663139336) (lf 48933972254741) (lf 48933972254741)) (node (lf 7315726385) (lf 1044939577892864032) (lf 7315726385) (lf 7315726385))) (node (node (lf 10256632915856606773254) (lf 900822184887795723) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2039993) (lf 8043618185729653817398) (lf 2039993) (lf 2039993)) (node (lf 136904298930389) (lf 1071933684510261260) (lf 136904298930389) (lf 136904298930389)) (node (lf 210014640652382) (lf 1044936280029069354) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1302559) (lf 1026943867054456843) (lf 1302559) (lf 1302559)) (node (lf 14295801989) (lf 9150593969139103825978) (lf 14295801989) (lf 14295801989)) (node (lf 1004422578034032798) (lf 999883785980035092) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260711) (lf 999917876880851032) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 9150620974244193681436) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027366541) (lf 8486529217773582450784) (lf 14027366541) (lf 14027366541)) (node (lf 9076870068535266164902) (lf 8781623039076013375510) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 109960223064104) (lf 1302673) (lf 1302673)) (node (lf 4362477609) (lf 8043600165833586163756) (lf 4362477609) (lf 4362477609)) (node (lf 52232641372183) (lf 8560081958509419560968) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 8560036937906308562980) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 117656804573248) (lf 12416458889) (lf 12416458889)) (node (lf 4094124061) (lf 8412616117599299239990) (lf 4094124061) (lf 4094124061)) (node (lf 12765561280206010400794) (lf 8781343810401557757964) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3482023) (lf 891817191635730480) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 954848888546983964) (lf 14966841503) (lf 14966841503)) (node (lf 118210990497987) (lf 981902372551442496) (lf 118210990497987) (lf 118210990497987)) (node (lf 141302345490593) (lf 999890383049900052) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408183) (lf 122059750883422) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 1026920777309929512) (lf 12550758563) (lf 12550758563)) (node (lf 14966989007) (lf 936825697433911304) (lf 14966989007) (lf 14966989007)) (node (lf 7047028777) (lf 936856484967907354) (lf 7047028777) (lf 7047028777))) (node (node (lf 3288473613) (lf 900814492534374444) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1008900880973955116) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 8781532959386884407304) (lf 135804116066455) (lf 135804116066455)) (node (lf 974903) (lf 7305703377987562766374) (lf 974903) (lf 974903))) (node (node (lf 120407194837147) (lf 963880280748900424) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 8412724203990356328502) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241820701) (lf 936845488911941644) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 999913478297468976) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 819740898383806492) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 8043735289215570313288) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876195) (lf 114362497417236) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 8560199086184591867974) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 8781695136252470034526) (lf 548875)) (node (lf 15369281699) (lf 981870486714056732) (lf 15369281699) (lf 15369281699)) (node (lf 119310502109321) (lf 8265105231896812109908) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 85770966990876) (lf 1269899) (lf 1269899)) (node (lf 96768634470540) (lf 981894675969933352) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 936831194992132104) (lf 14430150867) (lf 14430150867)) (node (lf 7315693613) (lf 8781442900588476366880) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 963870384875814966) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 9150548925446248644652) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987481672) (lf 747674506507747340) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136904835801273) (lf 8560181054193896308774) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237020685) (lf 1008923970718318603) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910847266820) (lf 9150485882748046737466) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6376054815) (lf 999913475881549836) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 114362498351174) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 8265105201110486532124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 8412724221582542372950) (lf 1695947) (lf 1695947)) (node (lf 128108608413863) (lf 1044939577221775382) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 1035913683047514123) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1026940568519524392) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 8560027915313891016712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 202317522337840) (lf 936857584882204704) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 84023517546408279781031942) (lf 981886979388424203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414163272302936090) (lf 900819985864589366) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 16711885013) (lf 5903651734897633214476) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 936859784576581674) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 963880277192015936) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 999887084514967572) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424553) (lf 1071978769453793374) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929608) (lf 954857684640038952) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 120960239353996) (lf 1071933684980760588) (lf 120960239353996) (lf 120960239353996)) (node (lf 57731273498665) (lf 7305631313796454940698) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433739) (lf 117656804573224) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 9150404810258172526636) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610110882003) (lf 999900281473581064) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 936845490522554404) (lf 1859763) (lf 1859763))) (node (node (lf 101165808402568) (lf 119852807749643) (lf 101165808402568) (lf 101165808402568)) (node (lf 105015911309487) (lf 8265096208204882935862) (lf 105015911309487) (lf 105015911309487)) (node (lf 120410684874907) (lf 936836692818788364) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 1044939578966605872) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293649) (lf 1026906483658653724) (lf 53330676293649) (lf 53330676293649)) (node (lf 127008023044291) (lf 1117010363385823296) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709622460577) (lf 909823886718533652) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 1044953873557291096) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 900822184887795752) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 738665108095533064) (lf 16040714443) (lf 16040714443)) (node (lf 136904835899593) (lf 999913476821073946) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731940489) (lf 963864884028997643) (lf 9731940489) (lf 9731940489)) (node (lf 1507506) (lf 7822320301741961707564) (lf 1507506) (lf 1507506)) (node (lf 9076770979996205891734) (lf 8191246156226359771144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 104465954029606) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 1035937874518523976) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 9150611981338590085174) (lf 5033730115) (lf 5033730115)) (node (lf 14832853149) (lf 891817189219811340) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 8781695110963702595632) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 8043600157037493141532) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 9150539933640156676168) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504007363) (lf 114362765885460) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 1071971073811923014) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1116978477548437532) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035209) (lf 8265123246295321624660) (lf 128107132035209) (lf 128107132035209)) (node (lf 61029808136231) (lf 7969786155846221561878) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 819740897712504843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1117002666804314152) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 7305604282303086018568) (lf 14698602707) (lf 14698602707)) (node (lf 909391) (lf 114361558630432) (lf 909391) (lf 909391))) (node (node (lf 945853788618670227) (lf 1026920777309929479) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135801968320663) (lf 9150566939844758159404) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 104463000043532) (lf 14564384981) (lf 14564384981)) (node (lf 1121531562716496056) (lf 1044949473900167206) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 121506840682651) (lf 1117010364392734806) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369543875) (lf 9150539925943575281722) (lf 15369543875) (lf 15369543875)) (node (lf 123710025195679) (lf 882787994900283412) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 1071965575314260038) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 8412697168098940895260) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698537163) (lf 9150611998930776129622) (lf 14698537163) (lf 14698537163)) (node (lf 135805726941383) (lf 7969885235038023893014) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 94560953106443) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 1035951066443415592) (lf 1450033) (lf 1450033)) (node (lf 120960776315090) (lf 8560036922513145774088) (lf 120960776315090) (lf 120960776315090)) (node (lf 958515) (lf 999913477223727136) (lf 958515) (lf 958515))) (node (node (lf 118209782145171) (lf 1116994971229945914) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 1008906378532094006) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 828747003226963980) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 104465954111536) (lf 3195139) (lf 3195139))) (node (node (lf 10805829783) (lf 1117018061242564708) (lf 10805829783) (lf 10805829783)) (node (lf 56630151028807) (lf 1035937872303685696) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585320401323098144) (lf 999889283538255892) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244331) (lf 972885284402954308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 1026915279751708712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 104465416757296) (lf 5302214727) (lf 5302214727)) (node (lf 66527500754985) (lf 936842191316533274) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695879) (lf 125351036780555) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 8043618180232095678508) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 891817188951375880) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 1044936279626416164) (lf 958565) (lf 958565))) (node (node (lf 118759605141640) (lf 125351036977163) (lf 118759605141640) (lf 118759605141640)) (node (lf 105015844192414) (lf 8265105215404137693238) (lf 105015844192414) (lf 105015844192414)) (node (lf 990912328639266970) (lf 936838891842076684) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 8560172052492199690288) (lf 3326217) (lf 3326217))) (node (node (lf 10805829789) (lf 774704902110019612) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489772093574) (lf 1117012562409111616) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8302034753247350751392) (lf 12752191508) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522875) (lf 8560181070686570725444) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90671650296583557193433100) (lf 1035930175722176552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448521) (lf 891787497707831304) (lf 14027448521) (lf 14027448521)) (node (lf 1117020816129425608) (lf 936838893184253984) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10805715081) (lf 1026915279751708683) (lf 10805715081) (lf 10805715081)) (node (lf 1396146124410372118) (lf 8412616112101741101100) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332287348821) (lf 7969903241739952013320) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 114361558679590) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 1117002666804314123) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 963872580610555962) (lf 14161584323) (lf 14161584323)) (node (lf 1810645) (lf 1044939576550686732) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 13960200376) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 837755296893321244) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 8486466154184659615816) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876069) (lf 127557308317716) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 8560289158177139441734) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 8265042150715703230492) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262138234951729288) (lf 8412724220483030745172) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407277777123) (lf 882806692101259286) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9731940485) (lf 954848891969896476) (lf 9731940485) (lf 9731940485)) (node (lf 7449468971) (lf 1026937269984591912) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 7305631303900850290696) (lf 14698569875) (lf 14698569875)) (node (lf 131407076245678) (lf 1071957877122252832) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1243039678052057092) (lf 1116992771199516683) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 9150611975841031946284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043081) (lf 114358604693516) (lf 136903762043081) (lf 136903762043081)) (node (lf 761917) (lf 8781650069469870669862) (lf 761917) (lf 761917))) (node (node (lf 120957017759898) (lf 1035947767908483083) (lf 120957017759898) (lf 120957017759898)) (node (lf 13490495621) (lf 8412697184591615311930) (lf 13490495621) (lf 13490495621)) (node (lf 8265145767599913156766) (lf 999881586956746772) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227941) (lf 118761215950936) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 8486511165991677591580) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832722117) (lf 9150593986731289870426) (lf 14832722117) (lf 14832722117)) (node (lf 9076870068535266394310) (lf 972891878788366358) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647215) (lf 102258474024971) (lf 647215) (lf 647215)) (node (lf 4362477615) (lf 819749694476828716) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 855780695350837256) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 8781695102167609573408) (lf 811091) (lf 811091))) (node (node (lf 14563942551) (lf 109960491499584) (lf 14563942551) (lf 14563942551)) (node (lf 104466155389082) (lf 7822320307239519846454) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909840411) (lf 936833394283855884) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 972878686393663536) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 774704900767809564) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1008922871206674496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490649) (lf 882796790993436692) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 999907981678854214) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 900819985864507432) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 122058139672670) (lf 7449731143) (lf 7449731143)) (node (lf 66527500738601) (lf 114361558581274) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7600842271574581133446) (lf 136347495235595) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 900814488306450476) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 7305793433487435923464) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1044949473765949476) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 136348502523968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738221944865) (lf 8265123229802647207990) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241869909) (lf 855777397084340236) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 8781541988576371720240) (lf 3260685) (lf 3260685))) (node (node (lf 15100813469) (lf 8412490002516081475612) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 1035953265466703936) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859683) (lf 118760007204884) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 1044949475913433156) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490069641) (lf 3441023) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238057828838834188) (lf 117653516058664) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206673) (lf 999873890375335944) (lf 15101206673) (lf 15101206673)) (node (lf 16040681643) (lf 7305658338692754096160) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027071633) (lf 1116987273641295883) (lf 14027071633) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 8043735273822407524396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 1071971069651173384) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583272) (lf 1071957877524906022) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888236565) (lf 1026937272333533268) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1035930175722225722) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 7453376395475658784780) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 130854635896942) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 8043618171436002656284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 8486484168583169130568) (lf 128107132035271) (lf 128107132035271)) (node (lf 107598678058756990325784612) (lf 1071984262045827092) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244363) (lf 999913480042299466) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 1071978771064406110) (lf 548869)) (node (lf 10773348921001831055364) (lf 900805692213428252) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 8486529204579442917448) (lf 128107132035269) (lf 128107132035269)) (node (lf 1044961022799544484) (lf 936838892513165334) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 352267) (lf 9060024331) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 136347495432232) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 7231799291609604079624) (lf 6107603027) (lf 6107603027)) (node (lf 15168258218) (lf 7305703374689027883040) (lf 15168258218) (lf 15168258218))) (node (node (lf 1812111379) (lf 900819990092513334) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 8043744281021662281772) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 693631310173995020) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185305) (lf 936857585284857894) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129505521685) (lf 981902375571374166) (lf 51129505521685) (lf 51129505521685)) (node (lf 55530236715013) (lf 8265042167208377647162) (lf 55530236715013) (lf 55530236715013)) (node (lf 6376087631) (lf 7969903243938975268876) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 999906881764573252) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 8265096193911231774748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1486237360290619402) (lf 8412697199984778100822) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 131407277777063) (lf 1071957876451164182) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10537246853) (lf 1026906486007955484) (lf 10537246853) (lf 10537246853)) (node (lf 16040468655) (lf 1035945568885194792) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 828752500516749320) (lf 51132995510293) (lf 51132995510293)) (node (lf 202317522370664) (lf 1071961175657136160) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10256777031044682629126) (lf 954865384644313146) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 8264979114614571089974) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 855766401967898636) (lf 15101272277) (lf 15101272277)) (node (lf 25636552814) (lf 909831589742592042) (lf 25636552814) (lf 25636552814))) (node (node (lf 2214846491) (lf 1035951068658057312) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 9150611983537613340730) (lf 15369543813) (lf 15369543813)) (node (lf 1843297) (lf 101165807435796) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 1044953873154637912) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 819749693805658152) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832771213) (lf 9150612004428334268512) (lf 14832771213) (lf 14832771213)) (node (lf 9076870067985174806694) (lf 8781695096670051434518) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 109960491499560) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 8264961094718503436332) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151174) (lf 104465953783816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 7305676355290286866468) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 117653516058635) (lf 14563942537) (lf 14563942537)) (node (lf 4362575917) (lf 8486403093894271664182) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287405265141786) (lf 828750301761896460) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 909831590145245232) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 963856087935942684) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 1008923970718318656) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709890961617) (lf 1071947978161569812) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 127557309022312) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1035927976698888232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 7969624018563054534664) (lf 16040730831) (lf 16040730831)) (node (lf 136904835916005) (lf 936857584479551514) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731785) (lf 954857688062918700) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1026915279751872556) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 7453376393276635529224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 936845490656772134) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 981894678989979720) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187618913386528) (lf 8486511180285328752694) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305051) (lf 8560081960708442816524) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 1044949474571255856) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 7379517370382741323804) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 8265096218100487585864) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369789635) (lf 972886377069330452) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 972891882009591878) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 1008892084880932892) (lf 11611185285) (lf 11611185285)) (node (lf 128106595131529) (lf 8412679184486756958292) (lf 128106595131529) (lf 128106595131529)) (node (lf 61029942616135) (lf 936839992024809494) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1400971) (lf 85764591550475) (lf 1400971) (lf 1400971)) (node (lf 95119165653132) (lf 1008916274136809512) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 7969669054559328321544) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 104465953980448) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 981884783385329718) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8265123224305089069100) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 765688905285664780) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153058410315186392) (lf 936859784308146214) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85837127663781805736280084) (lf 1026938371845161046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490495683) (lf 8043735281518988918842) (lf 13490495683) (lf 13490495683)) (node (lf 105784551419033653416149022) (lf 1044949472155336716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 972886383511928902) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 8486466129995403804700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504387) (lf 8486511197877514797142) (lf 14698504387) (lf 14698504387)) (node (lf 131407143526599) (lf 1071961174986047510) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 1116978478555529244) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 1035947767908483112) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 6494001586253917896712) (lf 119311307530437) (lf 119311307530437)) (node (lf 202317388120112) (lf 8560181050895361425440) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 14429642899) (lf 1008908580441292858) (lf 14429642899) (lf 14429642899)) (node (lf 11584825526706189451290) (lf 954863182198341686) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930377) (lf 6125012663782550487052) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249009888) (lf 7969903260431649685546) (lf 17249009888) (lf 17249009888))) (node (node (lf 6375596059) (lf 1035953265466703883) (lf 6375596059) (lf 6375596059)) (node (lf 47833655337027) (lf 981894675969933376) (lf 47833655337027) (lf 47833655337027)) (node (lf 53332555800609) (lf 747687700647411732) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457321) (lf 1071984267011932264) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331913224) (lf 963864884028997672) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120959836651660) (lf 101165808132128) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121032807) (lf 936836693758312474) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695883) (lf 123154362794024) (lf 1695883) (lf 1695883)) (node (lf 11879694480) (lf 837764092986343468) (lf 11879694480) (lf 11879694480)) (node (lf 119311441748167) (lf 1044936277747367944) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 118757994446984) (lf 123154362794048) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911309471) (lf 8412670160794827784246) (lf 105015911309471) (lf 105015911309471)) (node (lf 999920078253867210) (lf 7969714092754625363980) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913))) (node (node (lf 10625612834976808796176) (lf 1116978477548240924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7896134315035445444742) (lf 1008926169741606976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345441441) (lf 114361020842004) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440955) (lf 1071984267414585448) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 954865381221548072) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 747672307484491784) (lf 14966972615) (lf 14966972615)) (node (lf 1117020816129425608) (lf 1044949473094860826) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10805715085) (lf 981879282806915083) (lf 10805715085) (lf 10805715085)) (node (lf 1458340) (lf 7896107278036934131756) (lf 1458340) (lf 1458340)) (node (lf 9076798002144061472918) (lf 8560181037701221892104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 882806693175001126) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073901723) (lf 1035937872303685643) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 9150620988537844842550) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 909831587729326092) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 107764891713604) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 8264961085922410414108) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527523827993837576) (lf 8043744296414825070664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15504007331) (lf 999910174259494932) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 8191327255104513048646) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 7822320292945868685340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 8412697198885266473044) (lf 128107668906121) (lf 128107668906121)) (node (lf 108203214782563847118798918) (lf 8560081966206000955414) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887580933094851559428) (lf 837755296490422283) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 963886874261880872) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 936833394015420424) (lf 14430134467) (lf 14430134467)) (node (lf 909359) (lf 972878685319921696) (lf 909359) (lf 909359))) (node (node (lf 46731190509587) (lf 1026920779927552054) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 8412724198492798189612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 882782497342128140) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058409375531192) (lf 1071971071664439334) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 121506572230797) (lf 1117010363385823243) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182403) (lf 8486466146488078221370) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099727) (lf 891795194289242132) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244321) (lf 114362766786634) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 8486484144393913319452) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698504387) (lf 9150621006130030886998) (lf 14698504387) (lf 14698504387)) (node (lf 135805726941351) (lf 8560181045397803286550) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385031) (lf 94567328481320) (lf 385031) (lf 385031)) (node (lf 26941189365801) (lf 1035953265466703912) (lf 26941189365801) (lf 26941189365801)) (node (lf 118761551708356) (lf 7305676339897124077576) (lf 118761551708356) (lf 118761551708356)) (node (lf 974947) (lf 1044949473497514016) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 1116994970222805003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816351084699) (lf 1026920777310011446) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187843240136) (lf 855768600991186956) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3219847) (lf 882806693846089776) (lf 3219847) (lf 3219847))) (node (node (lf 12819112095) (lf 1117019160485757030) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 1117002666804314176) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212121) (lf 1071946878649925652) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326251) (lf 1044942878441013316) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 1035922479140667432) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 999895882152001584) (lf 6375989323) (lf 6375989323)) (node (lf 8121032805) (lf 936845489851465754) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433759) (lf 126452897726504) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 8264979109117012951084) (lf 1499315) (lf 1499315)) (node (lf 119311441649815) (lf 114361961086984) (lf 119311441649815) (lf 119311441649815)) (node (lf 958549) (lf 891817190830424100) (lf 958549) (lf 958549))) (node (node (lf 1269787) (lf 125353654517824) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 8412679167994082541622) (lf 105015844126878) (lf 105015844126878)) (node (lf 999919527894007962) (lf 828753600296828940) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 936857585955946544) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954589) (lf 7379472334386467536924) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489704943750) (lf 1026943867054456896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397716005191840) (lf 108863999754260) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3350935) (lf 8781541999571487998020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083120300038) (lf 3359103) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90673421238059478307651620) (lf 1116994970222805032) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206735) (lf 909801896485748744) (lf 15101206735) (lf 15101206735)) (node (lf 136355080093896) (lf 8781388857392947822624) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879456905) (lf 1026915282369413164) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759362289702) (lf 8486403088396713525292) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 48934106603593) (lf 972891877848842248) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 972878685722574886) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618172539944263818) (lf 1117002668079775816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235326147) (lf 981886979388473402) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 1071961174314958860) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 118760007991384) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 7379535384781250838556) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 9150548940839411433544) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139018789) (lf 999917870841004052) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 8781650087062056714310) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 8412616103305648078876) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262142083443769480) (lf 8486511196778003169364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608643271) (lf 891813891356016662) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293082253) (lf 963856091224653852) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 1035944469373550632) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 936836692550352904) (lf 1744981) (lf 1744981)) (node (lf 7449976937) (lf 891817190561988640) (lf 7449976937) (lf 7449976937))) (node (node (lf 1243039678521843716) (lf 1116992772475125814) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1515703) (lf 9150620983040286703660) (lf 1515703) (lf 1515703)) (node (lf 14564384969) (lf 972854491231715340) (lf 14564384969) (lf 14564384969)) (node (lf 1711431637323710524) (lf 7305703380186586021930) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 990879889489084556) (lf 1117012562409111563) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 9150566947541339553850) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708973726) (lf 101165404733460) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162407) (lf 122059750834270) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 9150593952646429409308) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624713357) (lf 8486529214475047567450) (lf 13624713357) (lf 13624713357)) (node (lf 9076870068535266394278) (lf 999913476552638486) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590002182) (lf 102263909990440) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 7379517379178834346028) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 7305703361494888349704) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 6494001601647080685604) (lf 811059) (lf 811059))) (node (node (lf 12416376969) (lf 116557292929088) (lf 12416376969) (lf 12416376969)) (node (lf 102816283967642) (lf 7896107283534492270646) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765570287955625001034) (lf 7969687071156861091852) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3285391) (lf 999900284157935664) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 819740897712603164) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 1026937269984591936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179297) (lf 891803990382395412) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506477) (lf 1044943977952641094) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 954863182198259752) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 122058542325854) (lf 7449862223) (lf 7449862223)) (node (lf 57731139051561) (lf 114361961234458) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187857) (lf 819749693805658123) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 954857684640202796) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068487) (lf 936856483759947784) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 828755801064947750) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 136347495432203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223011888) (lf 8412697182392592056374) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241869853) (lf 7453250294686092181516) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 936859784979234864) (lf 3162383) (lf 3162383))) (node (node (lf 123705863938193) (lf 8486276978811053899804) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 1117018059967332416) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040483) (lf 127556100358164) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 8560262135479863541828) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900799099506311300) (lf 3473791) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 119852807749672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085524113) (lf 1044909887320129544) (lf 123709085524113) (lf 123709085524113)) (node (lf 15235375275) (lf 936839992695898144) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 8265096202707324796972) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882121) (lf 8191327221019652587528) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583256) (lf 891817190964641830) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1116994970222854202) (lf 15235375299) (lf 15235375299)) (node (lf 6510338139) (lf 936857583540027404) (lf 6510338139) (lf 6510338139)) (node (lf 3326231) (lf 891820490707484740) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 8264979100320919928860) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 9150566955237920948296) (lf 114912455614601) (lf 114912455614601)) (node (lf 107598678076773038304034852) (lf 828750302432985110) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342667) (lf 999917878491463768) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p34739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c87d517781fe118c06e517581fe45ce23280dc8f3f1e7c04c5171854e0b3a3b8c8430ee145be3f5874aa2db213c3b0c7e50fc60d9a211c0bf08461d821aac6d306a943f687e80bea2d703fc87f47fb90ce1fea87fc08f054203723afc059017e1d7c432874b00e60014428442390ce1fec21147ef817e43fc0934763817e1d7c3b1886510aa1d2c3f78071000e0eea8b4c065054603728b3c87b0e49459606482cea2c700dc04c51618e9e1ed2884c0e908aa44228afc5cd09011da63b480bea2bb01640935109848e0f9439dc0590e7543b61ca8608a1bf1d7c05f4851a1be088a361c86d10a21b0a86cc059046e00ec037482581ce08ec14b875286330c7c18c47a780b200f41f580708efb035c06890d88ea701643a988250f4e0884007800521d91d4e02c87530efa442287ed0fd0449456e06280d7059d45663bc8784a1e7005405f90f30e691fd63eb87f48f3f1e7c05f51578ec202fa8aac76d02311e1e0f58786a2a71d3c3ad51518ab612242be8540a273019489c514f837a4536152835684a7021c129514ba26a452612487af10bd44d63699134a28f0d1c15f8366a28b0d041af514390f61f3643687cca233022c07882872231450642d87dca27f07fc177513d8dfa44ee38f885910da21aa3d7c84d0f5d44e615190d8a26f42442d951358db21bf2899c87b102f21b440b50cf858a0d7a3e5d12b0f9621e4867485b90ba216a3b3c767017d44c64068831110120064368800a1730d7c85c87caa25f1b8c2c18728a25b06f41ad512b85aa0caa3b6c76d10ce1d32894c46701b91d0607687408f6321943d851278cf218fa892c1e90c2a089a3d1c8550f45448e3cb874f90aa1d3a88ec05d04764472890c05b017e43fc096511f90f21f2a88ec03900dd1d664338758a08f1ca443bc71f208e21da3a4c74910ee1ca288dd02b1065446602880aca21b021c02e81e9221a09543d087b390ce1eca87ed0fd0f45445e02e910ca1f7069c0bf80bf012e1e7e3af88650ead1d06045804b01591cce3cf87a70e661d043a587f321f544563b180be8e7702fc3af87630e661cec3a587ef21f743ec039511390aa1fba888c7a7104a1fca887c46b0b4944360f48222a2170dbc26283c2a21301bc0018124a20f013483351058122440e23080dca20343fc05f473f8e7e02fa3bcc8550ef143fe3bc90fd90aa1d8a39fc73f0ec943ee00383bc8eeb21943ba473780b61cda87cc06f21bb02fc86e874a8f0f0abc032830304551dee42187868e7f1cfc3bd8124a1d343a43cf50f7835a049287ac8650f3d1e0e43387828fd721943f550f390ce1d82878c79303a105de04681768e6f042405f875f0ec21d8c39987370e761e4c3c1877903a2057c2be8126a1df1dec42187a4a1db049403790eb8eea43a6432874aa1cf0464872c79521c7219c3b650e18e821e9a86fc7a7017e1d043b34179811a042c0bc50dd90ca1d7a86dc065055e43660f5822a90971aa43a2c7451095435e36c8727205a1bea82ac04f20a940c6046817886ab1b64818435386aa035c1a950d587321f262ba84b28e8f1d1c3e450d383ea07dc36850d18cd61c3a867c7d906c14336099831aa1970284228418f82b2063a864c6d90e51431e0ed81a28e87216c3a187dd06bd431637383b7098d430e16b82eca18307148588356a17f1bc41908712a17b1f841b050bb83de00ca85cc7490fb142de0f68051042d42d62468513096942ce37287288f8721e43e150b181b6168a857c2d9215b0c9417650ab891a1454854c5770969429e24a85150ad212d2852c2d905d91bfe36986fea14715ac391485390a61b0a401c85d1005428640e88310fa5205643c8814900f21e4403509f8af202840ef819ea13b0aac133509b8ad610cc22450998e4a425e353909590ee21e442250938b62424642d885d1059423e37282f6a11b1b5c27b84850951422e8458cf68e2f1cb438b508b99f60f8467450898e5a19e2843c0c501921682842c46f038613842ce508380ce0f4437983cea1031fc483fc8430ef541f61e8861f8c3e18a4368507b85b20baa83cc6d50bfe07c638f883710ba21ba0f7c1ef03e21b42274c6f309d2019c23483d0a0ef019c23483cea0eb1bbc2cd507388e60372838c571089941be0dc859ca0db1bb438a506b8ae21142834c0c301a2078a833c061082a01fa832c5c320c711942405061859e417e06b81e2a0bb19e433986ed0da1416e03080f700fd4166030840f00fd415e07d82ce8ba30a9c34e44ef89de1b1c27445c98ba2172439145b98b8216e4391459f88c6019c1f9837107a1166e2cf80d90b35413e231904ea0ab018407c840900fd414e030846307fe0f42828c46307fe0f3a827c3ff0901413638f835f10d621b43ed504b842a083401950498af21c8a823c87910d141160f98266a0871b4c37e85fb2083216441ac86d106940fe13b903d8e3e1ef44268870a07715c43915039814e1c840ef81a2a06f1b3c17650358c72405a819c55b0a8140c637e902f8e4e40b642b902b90f221da814c72d0646409e2998712a04b044c0ba50238d961b1c321863d056208aa810c6d30dbe1bfa80fc491092600ca80ec68b05861aba80dc2d520330d04194501783e60aa411950158ab615f4809c4890a7d40468088b3f0a0e2d52808c4fd09fe2d0a807c2c30d1609da37dc6d30df5) (ReplayFast.packedGroup 6 0x1542938c39f0c0549be2f48032a4db2674935c57f0a8549a604280890906123c2a2899c90070214044923b090e206440184aaa4cf140c932c6d90dfe498e36c87498e92215a930c6d90dfd497e1558356a4bb179405582610d0e0a3c69884310426082c0b38032a4b70e0c2fc52418ac6490292cc50324af068c0e385b4a4ab123c2a7523b8aba48ea8a0d14106c1077e0ef81d701b9494e27986fea4a30b0c13d524f810a02242ac85670ade267491d8980a49b0984341524b88662672924d13b0df5491e1308338a48b0984921c2d90671490604280830692072c0c8523f90b61bfa91ec2d5066148ee2438544a25b0aac19a912ca47301743f9911321c248de88a800b044548d604484590ff148ce2b58554a4630dc41fa83cea3db03f48f6522f877a45bc039522d837203f48b9522b80b613144369081025948a60c18094a44f17ac34052258ae6068a7a9c03d07be0ef47a7d16f00e136266c48f5907d23d3a6c4c3df07c63d4a6becd890c2a35f2911c2a523f1165e2cb84950a9d48860dd810b02e5487e2a49024a43b03242f591b08bb314c42eac5d90e42175290dc11105b205ca90cc0f720b3013c82c5217892a159c2c8854ea42b085c16d82eca4270dc427091baa42305cc0bb81130a9d483e2e58722a41b07142d151998be64662905c62f0c6a1b42904c5390b49481e04581a0a40b15dc391437d86fa0dec3685203a1d2088a900c0ab05a147fe23183d0a3fb121c29f422183ca43648748220a3f70b5c17551f981fe0b3a8fbc3f707a147d603181c101b947ce0bf8096a3e31c1c33c51ef8bca180a8e3d1c70eed46060319180a3db170c0f151eb8aea1c8a8f4c2f306b1479e1ab835905be0cfa8f2c2a5038a45d28f1c1c520e5478634e91df8bd61a1a288c511091a43528eec36b077546760e080632339476e0e88795812e1d643ca51d986ee0eaa8ebc473236141ce1599072a3ab179434351d38ede1d6a8e8c5eb0c85473e89181d0a37711bc1e744dd89ba46ea8e6c125239746dc08c51c98e9a471e3ac8096a38b0bcc1a8506781f2419a8e1c5750969470601b806ea1df118c1e74227824e43bc11351bf81de0c728ded11f10d146ee0f78216a373049c8dbc7750ed546d6262812ca1e31fe487851b3894a046a8d8c2b30d39439e87381d0a35f0dc41eb51ad85b20cfa8c2c1e921ea1ec4110918504ad46ae238837107a146a62e481e2a34f1f8c38f51a58d1220c28d1c2b306ad46861b883f70755467e30083aaa30b0bcc8bbc32706a1458e38f915d8fc60d82892c57103c50dde1bb83750da1444613480aca21b01bc87590f6a2170acc1ac5109905e16c287ec40322f1437e3a7806ea0fb1a2c13e431d8b92120218bc3170d920c72830d11107791cde0d787368f3f020c3cf485180ba2142807c05d21f921e6033907c90eb0224884473380be1cca274c4e909d521ce02f912490db115c885486b8c92422a433c0fb20c121960d4918490bb019c8bb485583524572412c1a91049214e0419162909b0a6c886407380b201ca037c05900dd01d602c807480e30164038407780b201da2fec6d50bf90576042815c8443017411040998106026204dc08301350956043825482bf02140af4161810a05821dfc05f077d0ef602f83bc812b020c04a4425811210921ddc05f07750f0e02f83c28783017c1e0422780ba089a111c05d0445089602e8224825b016c096412780b6049a094c05b025104ae02d812a824b016c09244278112109a04bc083012d12b636b84ac89571b5c2554257810e095a214c08908511bf636986fc8e031b4c38044a98dae12a2421c347201d17fe36a85fe8bf31b542fc45fb8daa17ea420c85d10a520fe42e883e9013217440447c790ba1f1a3d6c85d0f5920de42e8836906321b443547bb90da1eea3c5c86d0f151ce642a87388f3b21543ce476f90aa1dba3fcc86521bd1cc643287308fcb21943fc47e38fca1f8a3eac7e50fa91f063f287c08f231f943c8482f906220ba40ec83110392036418880c900b20c4402478f90621e3a41ec84d10811fde42687f69073213441c482790f220f23ebc7d7104d204e3eb88128fd31f5c3f448239086208a408c84310211e6642187988e6b219c39a47e790ce1f9a3cdc8670f351c7e43a871e90e321cc38f486b90d61c7a434c8690e3d21be438871e8e7b21bc38f40158e7a005239cc73900291cd639a80148e631cc400a50f78212016c87b519b834e466a85ac57721694276047909ca0a3019c828504f81f2413a832c0fd20c940d6032903484570194115423380ca08ca117c065045d08b6032822c846301941184267811e099a822c08f20890f4603383d0826f018c09b40ad811602b203fc06100fd4096046902482eb02340ba4173811a05ca1e9c06707a50f5603383d4879f019c1e7507786f241da82dc04d20b5441e07c9106a02f019480b519d856644a28cdc085020e05f40ae51998be200ca8cbc72f0e45465601c911d81d2455488e47bd909a1ef28c9c0e92239464628e86ef0e1d463e063869ca31b09ac10143d780ce0f5a8c5c5a10b46462624a8554a30f2c3c583c583160d1ffe3eb87fe8f0321943c05185820a04928c1c08d037e45d28c0c1b501b945fe0f58216a2fb04c4276517b879613b28bcc061009a01fa3b2c651213102fe3b280bea1f7)) (q (ReplayFast.packedGroup 6 0xca954c5ed0dea1b42953c29503ce09ac12a529981b60324116801d00fd493e0dd810b026d353e2348d4ea20306a4880812a93f30cd484e44ad85460b32168c5610b6220ac416880110b612b425583dd0d721bea165c2d1018e0b2a3a4c749204126e62bc80ab034526be34886530d5126a627a8f76933b14cc38b499393f20d245b949818bbe17ea4b7c48509ea12aa4add02b225d24ce2c1912f0b6623e6417888091b314cc2b985d6915b15bc259427d892a15420c2c185137209f44ad88ad0e5a26044d448ad84fa20743c788f911b222b404280830322071c499896f130226a492784790bb526063c79298926723e413e80850112207449989a924d6428c4ce4933830a14cc4dc427d91f209f44c086d71266256c43849339102264c4b789330d124ac44d74933830a26e43368932a533236494c88aca5131b248564993830a26e4944818513721484897899284fb06144dc852d04fa15d495489338d1226ba13ec8f912b621c43df87d304f923e646c88ad030a26e42b285630abe26044d4899d0a4a123c86a896e84fb256c0428083010e1b5435a89af065e24cc16c82ef03fe084413e88f892b72364456834912b54a1e2b992a491b323644d48573254d2366943896f030a26e446c89af256719b4958c5e524bb0e6c30148d98d1249744c086d70112021446c899d0ab649ac40a8185137221a44ad8341215e24ca92ed2870aee4972954c96f030a26e41cf866d253712cc3658602a5270e6425d528791b226740c289b9250e4a2629989a8a50f13cc04280890ab615fc9358fd9902e49d27b0c48f21a93cc615583589e5f123c2594d878a26495a46cc185137223646c389a90ac2260429692569b0f15b495348d98ada021404387231b0e256c0d081a302d6071c4998341065a1f343ed88d906c5361e6c380ab11f1362e1a0832c9b0f06144dc895b0e5a26a404180870d164a6c161827b0f721f0440a871f0daa1b5c4d79293130135ee239869c9a9f0de41e8496f9b0e25bc9438981255226a46c58501251202240438d4f1e5e113c1418f6112b6236616288d89a9f25bc943898125124aa44d485011b1635ec1c289af01063cc4228846112b6120407e81a31a9e072c4564f31887606144dc80871e620a14391860b0e120bc26bdc96f250e260495489a90a0202240418fd91af610ec7ed4d8b92de4a1c4c092a91352158436b88f91b1626bc346895b068e0b0c32c92ad90de3fee3a286ae9b1725bc943898111f24a2495685e51b16361c3014d8b8106021c32488d90d160b0435782790f76211a6c3c96f250e260495489a90a02020c6c3843f0872362a6c3c0890106361c2228ffaa55b07fc95692af8bca1812956c1ff030a26e417887090e454aa6954896ea557201443852a9a50e260494492a7830a26e4952c72d0e454a26944857113514a8e1928712a5130214044928924764a8a944d289254715ac4ce5289902e20ac28085590afe16c2943c57524bb495c4ce84b5091a49744c9881d0dc61614942c8810e5149b62bf92598ab616ca92bc569091e12d2445c433242d06160c28859226a222c94289ae900705ac8d64185902e021404481850ab2493c4d4856b24d9061644589af0cae1a2440b88350db21be40419259135206144c0925d097212d41c184f30bf21bec2ee885f07321d1433786a70d1e1a0421f84391b1d061644589af0cae1a2440b86d90da6021404485610a0648ec41886fb133a4a6c430843311f220bc92b88ad0b6216d42bd81851006153a934c801106a17e435e84a8a4b3222c4d786570d12205c41a8085011249644c0925d097212d41c1850f0bf2264c2ee86bd0a8e267421986870d02153c15685930d39497604280890906123c246899d1326151e2c28546a4b3222c4d78817010a022491d899d086649641c18385250d496644589af0cae1b640448817010a48ec4ce9217132613e437d885720561a2441a85f90bba1a04929c68f0e4d222e929885910ae1eec3e68801102e40ac92c89a9249e222c92e899d24d226042f2928d0866120c24a91d50d02264c156869d09f2119c2548383213549a69349288a4bb0214044923b0a8a26042419288a497123c25c488b8e3a0214043895b254623e4445832d1265222e4458081010a020c043925d04c222b48ea855f24954a8e38c871d0106021c92852a184220bba92cc08924a6216440b80852526260491d899d0ac2140c430882f0ad6496494d88f924ae22b41a28933253f084494ec2d905dd495e0559256a5370d1c4ad5259a4a6216440b929313021584369883124b21a2c47c52598112494c42c8817010a4a4c4c0923b133a15ac2b08861105e1e2c94c88ad0156496294cd24112b54a5e0b581a0a51b15ac36c85e50866153c9468680a52b08443025293810a0224949926924d626742b49288a52715642ad899d091e4a261d184b8a4a7494c4b786d9251226a428386fea4a71b64929928913521b6437f850309fa26044c9839f2523123425b528f8cc644d2946c68f0af61c92945c48d09694a262b8926109e64a244b7850513020e8c25d5289873647bc3249134a50f25bc23c909aa50b197446c528387461822940c261067d49fe43d8728a4fb1794340527b8ad610cc2a752798ada49ca401c803133a120c24a84ab132649de400858324eb20ac2d8527382d6) (q (ReplayFast.packedGroup 6 0xf649ebd38518f14e960318061274a146c0a753d580c2019463780d301860a5c1678c70a74b170c63c4c7b80c231f40318c6918e60b449d28c6b029231ec2618c790b86262a9d2c06118fa018c0e3814f274a16de2db93d38b7a1c8a9d2c061274a31f2168c3d901aa030c03085a705a2120463c53d18fe2444c83f91150012049a9e7c3dd19bd4f362f18604998b1b2c36284ec996b331465a53cb915e072c4ae50fb8cf219dc2f186089e3b021487d464584460bcc78e42d187b2035406182d10c8a0f949e4c4811be919161ec80d50186019c9e446418c8a1b1432042d187b20354061806705a24f262408de4a76715d494542d187b20c5c1ef93851bc24ecc1f183d907be4e146f080651b820c5c8cf8db3046e0b427c4cf8907da0f8c7c94f899f1e0f947d34f7f9efe0fac1ef8f929eff3dfc1f28f88a78f3e341ef8f82a78300ec9e053c587b24e128cfc025002e467a9c5cec927150b4646d82d111914f0e0418037012e1d6c3ab874f0ef21fe4037821d0249474e0c191d29c9b4f0c72681811a954f0e0c1817d1a714f060f2823721b21d343cd8206a77f1b6439253bd88661a029ddc4bd0b454ee62a585a0a76f02ac22853b58c1a19da9d9c3a30cf14ec628a85a2884702241b78422a75f15dc25c53ad86de10a2979c1ad25e54eae0688021209205d28e9c09723a6046a9d4c5610b6548be0098005245d4e9e0e3814ca6731a3499c53a581aa03442d1497f92fe23229d1c48509514e860318061064a054a9cfc6f106424e229cec2c506cd3d4e1b58f52a01b0b144a24ec380ca01846598ec304823b9a7c8cf9109ea14044b14f9192d213dc4c54f1d81a2019c7f386151f86442c8014f1b81aa034403380630b463c6c2d0497f92fe087c48548d78c2a08d446b4e238fce0e2218bc325062e3c747cf8fa500ce3e440318e23098613bc069894523f223341628f3e9e3b0354068806700c6168c2d086ef1e3712542764f0ba01a3c6c785860f1e3940368068ff50c223fda806c6130c2a40329cdcf910c2a3eb218bc325062e034406a85210b46034c1ac8f78862f034c068806500c60c5c378831b05be0d5a9ccd0b3272f0d7c9cac7e31105331611a8cc4a72715b40b5819ca723110c391538f81a6030c167538d8ada1c8a9c5c06500c232c477082411d813b2611d82371d914e26032806305ae0c6a9c3c5e30c854d5e9ab9274a18b121486285b1100e20a29c2c0d5018612029c1c29710a11cce3998222a7031b2c36781fca6ff15b40d1537d86d60f6c1dd537b83ca4de614f8222a6ef11c41e853758c5a4bf29b9c6990bd618f29b8c1070302057a2a4c54920614dbe869822aa6db14f40b0536b81de064c05653698a7205ec193815902ee325a2cbc56b0856165a9b3c0ed00fd4d960ab832aa6c70194116802901b94d86246935f8dee1b429aec52921a94d6e18f90c2a6b306dc96153578d1215842808659070a49a29aac433089d4cee2f1933aa6a7179412d8682a6a30b74177534f8ab615fc29f43a181560a321c8c391074200ca9a6c68d068e080415f827ea697149c92b51df8122023c8ef534983fe0bc29a3c2b50d514d162c18f78a68732c477783df1de14d0641b8848a67f02440478686a67b0e7c20e5203a40601ca99dc6690c054ce610085fea66f0244046856d0aa54c4e3768710819f033c060809101164c4a99ac51926154ca681587268033024404791d5011600ac00c9328a66715e42265331838e0542997c091011e4752996c83110b21c026d3c51f09d5367e6d38d9f02fe344a995c5dd0d0d4ca6227844d08f20eaa98bd3170e3d4c0e045808f26054c9e045808d0aee068296bc56f25ad358e91f873c84df09bc1358d62a61f033c0658091011a4c3c2d185529aa7354c1368ecaa2771b4c89d93258cc61bf2991c48f0aa94c863e3931f82420be298ec61d0da13a9e0e58ea6a6371d14353484b909621ba98cc86f107217e298ac0cd01820b3a981c211051d392e43b87269b4321bc3a286aa9a9335246d04da98dbe4c526a4d3031b5206046a44da19b42392a98bc7d522554c5617c86ff0e8f1d1c43151bd82b246f4195531389021132988c57f0a814c3e048808d23114c3601b807122a6214a985c6ef0e254c2606780cd0122023c983d1e10d094c163a2886ea5574aac25452498da649226d0cda1030634da981c17d02fe3452980c2a903e608b297fc2a325f907e60fc81fb0da14bf60f5822ca5f716fc2d1473180ba079439851f786e247da97cc0fb05914bde22c836f0c2a0f0a97ac61507814bce08487eea5e3022422b87f8a5df091c77d52ed846e079410152eb837a0cd40b952e98dc21c9a973c0fb036e0372972c1b901b94b8e23883d4a5c30a8414092df83da099a96ec6891301410632b85ff20821bf296dc34706c14b2e03192caa4e7125493952d98ae64b5e287928aa5ab0d1c161904ca5a71aa4968c74510bd4b3e7a783baa59b44cc2a0476d82321db403852cb80ce13ba17dc0fd01de347217ac2f50d760bea964c77b0eba025a963c2a506b121c64178870a58b038401b91ed02f6025a8d9c04723654b0e04782ab01b94b062528508a57f0ccc1a952bd820a042468352bb822240c295cc7350e991fbe02d87ee82bb04140c081ad02ba45640935161a2c2094a95bc26d256b07a412952b180aa) (ReplayFast.packedGroup 6 0x3440b9832700ce01947838f571bca464c3a58fb90f624bac95a8f2a9bcf15ac2264de580ce008414b829b1e8a4bac78f4db380c601840a64d998b76053a65bc3d901aa030c65b848099db1de4082886504361ce2673d1532325337606980c3059132de2b8806300c2483c0a74c6380ce01841688db318c633ac6cc8d9b19d132260c18c88993b0a140564735810e07a439a4c95807e3226071809698c7034406184f318c614146448de5224a1c8c83485c50e5a4b2c4ca4c8987b2318c0338061094a337428285010af232240d184f30e4632542bd92cb03ba3e4264ac06700c233b42e293a1135532260338061088a33a2631c06100ce018c27980d10042378464e8c63191232540ba8193029d3226030806700c632246f08c9d18c613cc08280d5035a049c3bb8783196e37946f38ded1faa25e44c384bb02b210fc673936d0e4633b42e2906e9fab019c03184ef0e4617148344ded80ce01842238ce89bcf227c9d9889c9bcb018403184f3029d32de030806700c6322408281ad024e1ddc8718783193a318c279817b0236057c0238cdd087e339c29e8ced029e035406881990e4617142d04c9d80c2019c0318c89020a327464a81ad2372373a64ec03f00c2019c0318c89020a034c068802102ea40c40bd811b0ed61dbc3ba875b024e335405781a9066a025464e8cb704d209b497c8cbe9bc313cc033806324ae25e4277857b0b220c5c6ecc97b0a0e260a6e7c03f0302046a6e6c76f0f0936ce03080671b6633a26e4c18323b536ce03080631b3236cc6cd814e9b8700fc07191d29b8301846dec063029d36ce030806700c632242e185cd19da13046754d9987b2035406184811b3136c63018daf8d9612e26ccc06100ce33a2638c4c109f613fc18b89aa85a3035463880c307b212041688fd498f3018464f4c7580ce018467493cf19f531c663a82d118f231c26cac06700ca1bcc3214c798b8e3f5263bc06300c23232638c2d118ea1c8c2e58fd485a331d41688d9b01aa0b4406183d909010b4616880671bc931be8e7806e98db09cc04c4c6b8b9a4e121dac5e30c050b4616883d918ea0ed41ef8c6b00ca36f4636851b271e4f0c6e44c6da70a3782635c0631b2931a63a287e30d521e7e38d835e876b0b446e18c750f3e15c46cc83b518d20f949078df498d3116c032806100ae31e46378c7f0872184c63b886d06de10f63f683f18ff610921dac2d11b8631d421e879f1b32131422d838309e60f6403086490e1a0ed463c8c7107e211142e687f718c231ac42f80e30e02265463492d7233e31b21dacc75087a0b446e1879f1b3213140d8845b00ca4e3c1da8daf088a10fc6e08dcf1b6637b26d7c06500ae34746868d110872346c04493d8876b116c6cc81b10e1a4e3c1da843901c2020c26281b108b60f6433c86770c0218346d8806500ae4f646d782410a3623326d8c06500ae36e46e68db110da45bc86c43b5876a373a6ccc57100c6483c6cc479f9b860f6416880630f3e13149c28d988f3f0b446e1845b07b201940318dd907ca379c9c28d991b8206c43cf8d1d087e37b49c78dcf1b67022402b93d88f3f0f649c283b5271e373a1dac0e1006e01946e08057002e008c11d8297076a1e7c6d982691be3180410b4de781aa030c9e44dd980c24f5a6ebc149034531c6041808918c210fc63b4c6980c2019463781e527aa018c63481b11bae214411a938f18e1375e06a80d300c21834348869d1901370e0338dc31bc9185e34886169ba31a449744dc398ea36fe9e28d9b8b8e483a21ecdd907b210f463a8c73a41e4e1221ec06718e610f46eb4c7380c231ca21ec3d918ea12c4390856b275610f422182d10af6019c03183e51c423e5c72e8fa1098a14f48cf82eb130e1b3c36484f09b2f1b7437f4c7580c631d46cb83e31b360b446cb84c51be231d41f18dbf0af64b2c9e08dd09b7f01946e14d9780ce01946df806700c6365c6f880671b9631d411d82d10af64b2c9d880671bcd4f6e06980d106b14f66074823b052e1fe43f7874b000601ba9e1c4c5278308ec46653b1898223329d2c3e107ce337263acdf105a215ec965806700c601846388c7518d21314806d00d119937c66f8908b81a647e26f8c0671faa37941f18df09fab018463c4cef80ce33bc7c683e31f393f4e03380611be6422a6fdcdfb1fa60fb47ea4dfb87d20fac7f84df787be0f941f18fde9be70f8c1f290009bdf07a44284de98536445a6f1c2c311813716161893e9b6b094480d4dad86b20bcc1104daba4c644d2677c0611991338e67783db19c50ed614b81e504e61e7c04c83b50eb61e8c1114da5846a4e0a6cecf830b763e1a63ec06700ca3c1a63dcfe707da3faa168c2d100ce3794030806705a237a40318c7d27890b461ec80d5018631ec1f283e305a237e46fa8dfb095f16ec24042d198f60b441ec84af270a37cc1ec83df07c637846f880d501a236746d993b1233d36760328dc1046e233a257c3d918f60f7c1f18065004a005c25793a51b8237846f885bf1b56039c293919f075636cc2fa93c0895f019403180571bee37cc6e28d9d1bc617342e385cb1b5a039c21c93c31bde369422a836f275614e42a78429095e1ff48cf874f21b236d29e1c1090352039c21c84451bde348422a817f27854e96030806318fb16ec2e1814e98f7018463e8c7b274a)))) (q (q (ReplayFast.packedGroup 6 0x353404180e1002e39d405cc1e5017243641d792b8802f038401c8017004618046f882170ede09a43ad8852840b019473f8039040a39d46f88771271e1d448c98e88840b019473f803900ae079421f938f1d663a24044836f2572464a05cc1e5046e020c07090d90e961dd487a8731024e0ec405c8222804b15c429385a707b20f7c1f2814904424e3c01c80c300ca009400b8e891ece3d4477380e703520eac8cf85f51d9a08dc86c81e518de1d340bd81830f36359488882048443149c1f283df07b20884322c2b500ca08ec78a8ec3233e3c12110c149020a03a401c806f0e961dd4636806504424f4c789422198da4f4c75a8fc5104a0bcc9ed409b85a2041410383d900ca026c1f1803907be1f5c7e98f111fb64e3c7b180e9232608ec14b874b0e9a43d48718df11db608840f286448faf018c030814f0b92081c04d83e305a200e408280d1018601940318061029e4f1478881e302f64e3c88e8f6282bb4b2c4c540e580c6019c27780d501a2235a04dc2070136130c0ae80e51316141c3eb48d7a4ae16823ebc5cd09610576103809b07b601843eb8cdf1fa6130c1ec80d30ae2057464c872d0bb6235c4a288cd058a415c66048d780ca018465980d501a6009400b92d7233e0eac655866720ae1a7466088d719f932662b8806100ce018c4ca814f09de1714391415d840e026c1ed80610fae337c16883e10986019c03185051bc20574277857b1b550576068806300c200844c3814f03ba227c0ba9369192e0574632843f19e614f481d85c519f11f5e04d820707c2130c2588dc1038e1f5c2e181dd2596251444f8349064a2654635c3610fba319e42d91348faf03944c585070b9b0c944ca40e580ce018c27793b30af60c5c6ec85010a0a26aa04dc06300c2053c2e680c305a2081c3eb8061020a034c06881e302f631ac633803f193212f467687770eb2026c04b826901ca0b246614ced80c2034c068812923d2336264cc061040e034406182d10fae078c06a8c6b18ce05ec64c85a319fd3266168803f020a081c8e58c6c98fb20bc3f04c6b87b239ca3ebc10501a2018401085a70b864b2c67f81b108b61314636877f03ba1f5c44f858f0a7205d464c81810a7a319c21d8cf48b9b018467b44b180c212c463e8cc8896312c407380e901c20f649c78f3b1ac239cc74244b1840e0f941ec806700ca17346358cef278e3bd47d090d91da6467c30084b123e21c8a635c2d10b9a081c1ef80d300ca31ac777919323f23cda635c2d10072173403783d901aa030c635908b27161804221872321121202635c20707ca31ac21c8f9a98d7081c1f285cd05a2019477d91931e82436476a80631c4a04140338f89007201bc1ec8057011211541b78d6b0eee31ac74d8865035233b410e91149ad7019477d80d30186015c39a8f251a970a0416445cd840e0f94033874b0fca17347bf8fa108723e6c694c455196f0dbc21245cd8e961dd43a6820705a2018c2e68db318fa33bc7108105196e34a42df8c6d1f3d34a61688759007210fc6b5809702f641a265bc2d1040e018c710810500ca3bd43a690e30e9600e41ec8f9701120dbc3988df11da531f66d983d901aa030c8af8c7180c2018c0a94c6d8362318e26281268b9b1d2c3ba820707be0f8c16880631f0a3e0c70e810518c617346ce8e91098a2152631c20707be4f147c1420798c6019c1038c7107b231ac7c64c6380c6081c0308152840f31c41ec8067271e081c6f28f56840f39341ec8d4b18e20b44631803900ce009400b8d29020a31b465b8e7318fa08ec14b91930e961d3487a90e30f3637c476c81e5044618346bf83ab0bea081a6bfc3a30ce532de0338cb698db34a407480d100ce019402b8c6d18f635fc21c8d8107da3c347f2829723261d2c3a68759258a38147fa4d8181d20344033806500ae3c247f1829723261d2c3a68759258a38147f74d7f9b060fb46c04c6d9a520414074803907b2019c6f28c7d23261d343ac90e31be235fc0338023012e02640c08c6d04d209b46f68e5113f23b1a702c1b125e137c68cf849f023934a6074803900ce0f640328063002e008c7068e3504760fb4719806f1c6e1d343ac8e731a52026413482731be23812739c0d5237d39360a48c709c0309cc04a4ded80ce3b5a6a5cc7118c6019c6f681491a9537b61ec8de581aa030c18e4dad9fa20fac7f54d4b9fce0fa47e84cb798f611146fd4c7180ce31c465b8e8700ce3a7c9118eac996f0b440338c7100ca39f463180d10042464c14b874b0f623a7c65b817b1b5a352c72692eb02e63a0c19392b69b5b0b446318c7100ce3a4c65b817b00ca39f48c9874b1d3e43d414b823b01d20f640618017015a36b475783eb1d5a11147544dad80ca019c73e806100c636b473982851d06053c88b870d276936b606980d11b5932de03380631c02041403291951cf931c60338063196e37949c78c71035238ca638cc6305a2039c01c83d900ce01940318f071c663d5c082919304760a5c3a58c6f0eea169c42a8c711fce221c6f64e67820a06a48734ded83520414073803900ae1d2c3a687510eea1fe4871879910aa046c0e884bd093e169c2c083170a6d379665b8c6305a2039c06880c300ce0194010801702f6060c0be8f071afe399c056817304d20c9c6f2911905063b6479590d903ca0a6c8b04de58042) (ReplayFast.packedGroup 6 0x15a46bc4887837e221a1d7c1bf075d039696b80e4991300fc6444df18af24eda00cc571003112b607b84ac9bdb192c96e4de5838a442a4b7c56112dd37862b692729bb306e48f6486580b62192429c0e110a515260df85489b931cb499a404b80964d9a6dfc1bf243d369615490449b3b18543994d8f82d6154a6c6c16b0aa21b3c19f4d8388e6360615680dc9aff11bc26892309af7216c37e4d7982d631ca6b5c1eb0455359681e827a9ac31eec13d4d5b8a3e13ba4c0c64d04021a344c04d55854608c26a6c4a502391d8e3b18001001a4b3a695c1eb045d34a6366864299ff1abc968870099eb03a4399431b8d9e0c6a679c10500722154677d0eb00e133b616c833a99cf0dac1df4733a45e1cca66ec473038a16824c9c99306820d145044cc386820d145054cb98ade12d2647c659191d327e32c86510cc2312a63dcc7b1933193c3318a9298f72a543298c0a90d731ec4354c9781ee0b3a64accfb18f737cc63d4c91991e30243318a90991f19943308ab8991b192c32c86571815322e604864f180d321e34485ff19074d0435445498226152263cc06101da41ca63bc04b082a4d9a63ac1ed042d31ce2478550831f157c0c74c6f8bde00ca632c37121dd261e19f835a92f718949bb48fb8c0219e4383939091af044c2a6903091130c14896488788d64ee2438c5f108621a0218ac6410c7a0c5437981368faf07041ac473584c20a2a322c6910e4e21f43e3883f05ee1afc30c461da2b20582258c05301590b46168897b09fa25e2168c50309f2262a103c61526f1005e06a80c300c60f64103801705a212c41f18e3d09020b4400b820700c601840a784b107c6018c2e48e3c8963018c0308c8f07b63234643843919164f142b885b92596324425f84b1254a2652258c06300c2323c06880210a0a37844c3814f0a7a07740ba8c8285a3005c258864505a20f6406a80c30902018c0a48e0285a319140318017040e0b441ec80650e6a00e430e93851c1e34ac9c78c8919ce384a30ec3d901aa030c24080e700c60354068806500ae1874707843f271e38ec709808908aa0dbc14b91930e961f943fc8429035614e42d08e3e8ee315e40d1473580c2005c0318645278a3232398c1831c0119166cd801718ee0f6410380170c3a018c25882d100ca00e41f28e411c1e052470180e70a4e467c70390d90e961d343f28759191234ac21f8d291c7518760318c7707be38c22e3c575097116de093877721c60472278c55d090e12a2102c03f1b91026e0f28da4804b1c3433c401781360b442588207002e009410244cd937223ea1d9c7430e010ec643885b4840b36fc0a48061193e08149c78cc0840b06a40308cf308aa02240328cb3020a015c07582970e7e0bcc9ed8cd6804b4e3c012843f0872005c030820501063192102c025013610e400b84b10292018464f8025087e10e400b8061040a31921d7c54b02e908160d4801705a20414103806500c2015c0c180e3192a1d641028cb3052e3302143c4f10a6d08862dd85a2843706a407587ee804b026c6df8024840b1ddc10d9156804b081c00b8061271e330404d84b105a200941028297029231e4075806119be011c1b58c75029231e41028cd7035204140308057111208840e981cf0b4e0ebc1438cb90e6a455a012c061002e081c63a809b0962009422d8cd719f216dc143402580c2005c9c782071982026c258802505a10bfe179912c804b052463c8205052e03ac63a870d035204141ec806100ae337c66b836b008e0bfc11091570e6a32e41d781d10b4e00921d7c061004205ec0be92eb192d0bfe1628886804b04143f787f9097a1dac012428780c2035406980d108ba116c67e8cf91af6442c311861d05fe168c26686d084431e5c3c987790ff2086e1d98126840b01940308cb28173366c2404017802e026c1ec80d5018602e42e384808173005c04d83d918e50096637811a802f081c1f283df05a200e404d84b1029204141ec80d501a20194012820501ce005c05c8f151e0a086c037938f1dce3b0c3228df10a2a1dac3ba8c6d0b463c4a10dc3df00ca3c1408280d501a21d2c3ba87e518da215478984bd075e0ecc21f859d1e1e14e421440b981ce0f7c02b821b01720a1c110938f1ea10a1e86c83b08443015c10d8039020a1d2c3ba8855075e10fc9c78f5f1d9a022439840b980ae086c1f280b91ece0a1c66e421b8352039c082919304760a5c3a5874f0eea43d442a83b7076648da05cc1a901ce0f7c082805701724e3c7a8919304760a5c3a5874f110e44543ba83b310a902e607383d90072041402b8df10ed61dc49c787750ea210fc03791931ebe022410d401787b20f7c1f28039020a019405c80171af2356c6c78df10ee21d449c791931ac9005e1f283df020a0f6403282211e2a005c78242218306020c0738039020a015c110806f2396086e0d480e7007204144328855043a086c1d783b321e502e607383e500720414032805711ae1f5c78a80b91db9235e07380d501a201946ad8d5521b21d2c3ba8c6d10aa4eec6c647d78e1a039c1ec8039020a060c3eb88d700de1d2c3a6877521c6215408d84bd18df127c29b48d7a71e3b0a3ebc0e70072041402b80b90442464c1d8d38f1d9908860c18039020a455205cc083017108161ec83df07ca00e4082806500ae3aac73f8eb7040a)) (q (ReplayFast.packedGroup 6 0x51b61c2865f267151ae0ee8770a8d311f423b80dca8cf0d1c95b546589fa303aa31d35b16d951862ae8b5ca8bf1bcc3688c6f8bda31baa2ec16b0675516e2c29262a8b30e4c25c54578062085a898d131099151563608540a8a7158454c4ff5a25e3fd443e545182d637842cc8f30a7ff0d1c9ff544f8cb62ac2a26c7bb0fb5512e24b85ed25d151262b0857f262244cc859544781264d32994d3291089208e05f88230b1d511637184890b0a510e9668728a883029c3b84c0d89ea3032a1fc15703394d5e2809356a32319ac8c8543d90f644ba9dbc577276d50e61629438a877147438a54398cb61aa2a1bc56118292c1e2bf8b06a86b14b425a53c18afe4f0241dc7c1107535961618d64a86715842ad8c16a2db45b4357543185864074a17d42106bd50b69a086aea857087c30c542987324f0aa13cbd1068e2c427cbc4751f2d4c8e2bb816b26450bf602e82fd12095096158936ea84703242d1502fa05e1bfaa10c7450fbd507e24b904aa83b0b0c1608a7aa8370b1456e53f38d16193c34893f2a83340ac9294da185860d1c6d0541785860b0453f541585821aa2a09c4970da133fe33182c119fd504693187008e571cac35452678afe499aa07d0e30fd9212e161884aa81b0c84861540b902a1502a04c21505dd49de28092772119501e2c18ed6a80b0b145285403858a295a798c33f1e620ceaa00c2c30d51209e413884495030b0c54053ff857e4e629fec1eb0c852a061608a808e572114815872aa2cf20c48b353fb892a4ec29fac6f327e94fe6158822aa7ef178c30353f58796190a849d0930dfd4c462439310a7e70b049dc53f1858209da9f7c6f30b42136423986468c8b1b9432253ed96d214045a453e9a7d22ef29f5c2bf06bd4fa62838baaa7cf2d342828b42a7cb15842ae8bcea7c7012c0a653dd88ca10ac2244e3788d6168a606c48523a52f8e6068e3717c64f72618c2e70671303660693e3186130366068c2109fe2f9a9f1c4f90a0a2fc29f0c3cf0c814f7e07e90ca9fb3156c7ec4c31980a13dc61853dd982613ec5f64fd9a2a215f47ec53db836e06729ebc2a127ab03c416653d386760cf404782e69f8b0234047833c9d433f142d68ea085cf0b941738032a40f023490341db83b6068c076814ea79f0ce433d86d0a1cb046c87281d0a7930b942f486d0a72315dc9c850158afa3f6480a53c78cce1c529e2c58309fa41cc9df53c38aee14ac25d53c18b062f129cbd3970e4d4eee2c293bea7734b4c89a53b7891a144c25953b58d22193c35353b18c8618fc9d5c471079d4e860ab8544a123122484853918a5a12ea9c5c7bd0fbe0d7a9c2c1c703394de629a906ca6db0edc30b50458afe41129b4c57f21654d9e620855b188d4d562c2857f18614cd699a8c3d0abe28fa99ac55b0ac628e297dca0d0ab6283a616c58518594be689b86fea5eb13fc61652ed870612e2974c6f30da142f63c790bca5cf14ac25a52dd8b5e16a4967c361272a42ca962c569091e015425c52b98afe21f486452b7857e413295acb4b0ab62d3260acafd0ab62bfa513cc150ab6157c5134c15982a158c51252aba1261c027c8cf9109cd49ce34688309467159451950cb8af2432a519c55d0ac228ca937c8370fb949ae02a83aaa47f03bc05652378dde1b42917c5830e4948ae2b089eea453182c30283a724dd487e0e58366a41f4e5c7c151f18b06411a8f6c54d0da1474e36b92aaa39f141481051bf8de60f2c27351b98d1e3e0a6c6c56d1b19469e27c85031859467e00b8906a32b072c8b15193856a0a2a8b0c49d02e215428accc4709ea30d28aac2df255144968ae8882a23b0ce40de8174a22f005c4b441f183e217ea888c461090144063768646a1e71bcc32350e782b2287a848c5850a7d422e3718585208d41ce47c85b0a0af03641ac50458b06309a81ec575074a12e27fac6d9247d3fbe00b89729277005c49d4fe585563f8e0de83569fab03e403f4fd3a2861ca27cdc02d20613e5e23d80dc9f231b2c31e4f89838e26e27c1c6e50e4d3dfe0ab81a09ebf22043924f2ba14248ea792c1fb03da181278fc64f1dae3c56633887c9e2712640194f0f87364cea786c6910c9e435a784c1bb021605d2782c6490e013b7607e84809d9b199c2f18ecc876b199c1da4ed78dc21a443924ed39bda1aa411a86189d9b1bb431e4be389fa141c5f14ec7890e4d3a761c03305ce325624c86d090d721ac64a4eb58b0a30ba1b1d1a706c53ace2da90910e013abe323863f0cd60f3a2e9c4790a5e174a756c66b0c7d3aae1cd860888a301542284ea988f63a7e1ce84509d2345048104e83874e084c3044e7f8366037273ec8311ceb216489a4e7380b64402728c7cd20350ec60e583b09c9b1a2438f4e418a02140c6044e3f858a4ab271ec2a1059d226e00b889a9c77005c4b04e378a02140c27a8bf69c6b06cc0f14e33a256358e8a187269aa71b646b147498dca1d226a6c0471a991cc60758730840b038c10246178dc2185a137c26f1aa538c607381d09c4b06c49154c79811631e20c7c345031d373e0838dce9bf70f949e74df79bee37ea710c1af26d938762b5935491b3077446c4e0f80764bb2706c45d25e9381e15292e69c0b06e497d4e0381fe0b32700c03f2451151e24485469be7156c9354873853a21ca436c05f10d9363e2b68d8e9af3) (q (ReplayFast.packedGroup 6 0x4272aa3c039020e05f4073815f2a2a01c2aa2c1b10982507aaa1c45b26f945ce07c8061038a45caaa0c08f05520372a9fc45506de0eeaa9ec3f3242554ee08381a702bd07ee13381fb0d0154e62d681ab1c6154de08583aeaa6b06b409351b5836246d2a99c36b07b612941c455318bca1a0a639c56918e554be0748072aa4f1d4403854a78bd649329f4d07f024d4e26367833aa6cb4e54a73531b82ba257418b86ef0b06251297cc5610b694b9e0338063121a356c48352d185aa4d9294ac1c7029d122e082848b099145467be86151ee1445e2108680a1ab05648a84f6d8aee4b9a7aed12300e13d161ef8fdc9da71f3419449ab8ac2140c97c49a3a5a21bf2467c6911c7105760ae88ce92d30b5417b494f90b2244640093a291e31a3c1aa415d92d23b4c033806502ba26ac168c6ed23a105760ae8f45122105764b488f113463b4c0ae868f00ce01949cf93e91356253c168952692d33b4c0ae862312d2244418f938892d33b4c00b89690cd626ac7a2c8f113461b7c0ae868f0d12196c992931b10bd23c676988f10cd2445a478ced31e8626ac2f1815d0d1e269c94a88f09e87178c0338065294d3b4e0ae80d501a61a7241fc5df0d1221ec43e887f106a20fc3a28ed2934f198c160868b2771262e7fd885e82bb034c061894f059e0b140ae806500ce190400b89690cd626ac324913510ae40ac4c585eb12221bd432342d1802e25a4365806700c613cc66290d505a105764a780c301a60b3c4d3815d1356386636d932510ae40ac6e8415d858a194c7a2806700c60c5c2bd86911eba3d0c70c84c50e1a05727a2c06700ca3db47ad86151dd5262e17980d301a2019c03280630bd643cc4c5835921663d142628e10aa4f1a243319527058a4b4aa7dc4bd05a2260c27a89aa8ba715c42e94731807e1cc228cc6ef0a31528e2b694faa90302aca5154358ada5202519c5772869289e5198a2698f3071463c48d98e5a2362700c0e31c0154262b39508a92b15b4a4a4f2f8ad23cba814c6f1205123ee20388faa35303cc8d4473f80b61cfa900c0f32401461614d91848e6f021439b53d180b64f42830c61520c2081aa96c1a9283d54ae3d2875100de001411152f3810a4bca85dc04d217549ce36a9272aa5316c447c8728aa4f197438055258daa20c228cc5190e1d548e162904caa4303f4894551f83fe17faa8ec527197145068a086fcaa37072c2b185b2aa331a0c6d286469a03022c048844e99d70234048855499c337dc6708ceb1a01545e6a791ff089149de2b09276a99f531ca6741158d8e1b2408a55158f061d32a3fc6d928fd18de31b86d0a7d31bd432153e7a7ce4fa2a5cc3a92971544e92f81b7037a067aa88c5e904161812a5ec1b320610b8e1719030a6ab4d54a5e8c3caa1f00cc0b393d2a19b0b7c86654138dee504aa86c21529b5542e67681b71e61522ea4584f90a0a2eb2a84c59104f940562ad9014aa0f1aec3944c958de63252a76c25129d93e6e7cd8266a9df0244a775505838a0ceaa81c167034154061288d8aa9ff2b7c2b08ae4a9fb11942d154fb82d206829fdc6c727f553e6320948720ed52560b49494a7c3521c9f054f785420a9c34154f5843e2f4aa79c0550c0553c61a39396a9df0dcc01954d1a9a22e1c2828b90a9a3140ca6854dd9536087c60f541f820a049a9f3d3e70a0e53729afd41f26bd534e1a394d2a83f533ca0f53eb868e4faa665cccb1e7a08ec77b546f818a51baa76c68f0d0551fe371947ea9d711bc1e854e9898a4bca996c6d32659539e1a08360a9cb0d04895535f85ae4d7aa71c3432255538621784489ea333047a883df1ead33ae1ee8ceaa9bf05942a854dd967a2d0c2818b48a9b7533417654d98dea531c36854d7a99a1b42a6ac10503521fbaa55c37129993b26a558ca71d923b02a69c2bf04e953462838b80a99f1bdc64a54cd85b60b740194d538da6354aa63c2e1298d532e57c8b190a022c12a64c495294152d658c857f162952aea5a94aaa98f0b8c01954c59dca131470454c3997e131464254c19c2e13147ad54bf856208b2817c6d9205d4f6602e93d8a97b160c61554bb86821ca48a1832ca9730e5ca5bd35105de0b6c01954b5848208d465854b3999e3d0411d8efaa9631bdc24c82e30da152be2bb901f096907560d181a103aa40c29f6c57b1e29433637b90cca66702ac9994d638682358c19653e9a7da2d4a5edd3e9176e2f0c2808bdaa7d34fa42828503176152b60ee85d4a9573b847648cba8ec7017c3b1419983321c8aa54cb770b0a2dd2a39c6d928e5529e33386ed0c85375e2bb8dd7096952960dc85a286af06dc1ab5493a9263b8411f8cbaa94715e422754a18ada153aa4fc2d5043e423aa4ec21f1e01526e1629398a93304342765497858a2312a4ac49d0aa1524e11e8247196152462f282610d0e024434180ab0af23a0c1d08431051e0a9c10582cf018603ec0198167033d3c5678a93bea91f0774a46c4790bb1522e5d584ff177152268158f82a90f1bcc31f5485a49e0672a41c5732525239600b88e4a90305ac2aa547f8dc230daa3ec0c7018a0d621e9c37107a551ee1008842a8f31964357540ba81621a2a3bc6e322621c92a3ac2c3272d51ce37186e516b551c69ca8726a1a31bb4396852f21a14b36371858509124b34392546f8192169243bc8771ba1) (ReplayFast.packedGroup 6 0x4ac2b20cd1306123412b1fc0c701921a72abfc293052a0a5c14c8d0f1a1a55fc692563d826e3412b1dc1f303d6559414441f583d607d417756399a1e342c688828904d6090c52a517388b645cc6905637855e3452b1ac3091a2558ce6b58d0aac63559cb17c3031a2543de87b8d06ac5b0fe4b054def810e37bab15c1a5035606a46908d0508ca16ec26985a2a01f089480790f500025702b14c1451a25589e88396258d46348aa9bc23d046a08ec6918d0b18c2441c68e52bf9a3e48760a58d12a4070f7c7a751e1838a119403080f925860acc8f1809123c145ce22a8d1b1a3a02448b94f4f8872345a3afc6110ebe000400592029db30acc68a4e0d8ee254da444c2411a1521ce3c38d148cf704fc0a18c6107c6347a271c2b30cf50cceb1281a5034e06ac6838d211a2a493c26d84e306663b646864333a49e13844448d0f1a3204fc63081431a3e0f8c25e84db09c6023403188731a4a0acc8f1835b06664874368487390e638340038f4e90e7117430a81e9010e0a7c031805d20c20ef411b87f322261fd468590e10eaa21cc1799627222a04ec7a980711a12345c01a81a70356341c6908d15011a042c92784e309b607bc95f83770065589e073962582763422b11c01f20cd588609f8d12a63b18541b5845d078546360f3918c8c47188c98e561f8cd243eab0ec3f712f5586e04f81a29c933f6c1ef8cf69b3f39246cf561989aa133c36850d389b2137c869561795be2b942818aeaa9bf15b4a6f56158af21122b09c01f07a11d7e14f823f0ebd0ec61a483b09dab1fbc9e88ccf80220eea653cca71daa3bec11b8cce994f584c11f8239194d584e7608245196152ce19f81bd0671524e0ec85d49d7f524ca59467b8d9a19ec4c34cad8bd64402652c5610ac62712651ccad2c263afc6518cad2c263afc6525613995a090c1228239195d328e11e8ca2ac230d241a089f6ac1f2bb42b289d6ac1b0d1c1a489d6ac17013c03f5609803a00c41d54cf999f20f947f456078ae24a92b02c31f23f5580e1e7863cac030234048856b0aa6022c8328de6abff121427c84aaabfb15d41d18d00abf714549d955f9864a50eaafbc5670e4542868508544abeb1b24366863ca5ab1a2c96a4dad8c920f946d655f3819a0304045808f059e0a3275fc23f048e091475f43638ac60d140e58362a61b038498643b18ac60ec2694c6c91a5117de68585f71a2d57c62d195ef8ace1552af6c17f03a157ae23c841ea35b023c04691aca52714a494955e99a9e47fc2264daf8aea0e8c6d79282abcf00bc24d8173a46605cc2a755e59ba2284aaf1cbbd0ac62822af0c283054a0cfc0de80dc947f28ac2b08a3eabbf577c5cd856313f9577e2af855b13fd4bee97d85630abe2f3aaeec42b0b26153aaedc5e904164a0aaecc5ad06c951c6a3894e6abaf0d2c2b18830abab0a0c3a055d385661a0a8a9c46d2361214e8a98852aba315ec93d55cf820a06c409355cdaace521a837c54b20dd572e0828128a0831a2482055c98fd6203aae3d16f2a7d571614b8222ab8706ac10255c18e9601baadfc6df228156f6025814eaa67011ca995487a90e43cc1e58678ab7717ac341542b8dd250aaadcc3371b7e4f3a8c9c34120360d7c1289192ab6f0d0482655b589a241da76cc2af26dd32ae65583e31db156ce1a3835eab630b6c17555058596533e10893cc896715d41d184b29d9f533c0194d8fa85a17fa65ac4331b1d1d1e36f8655196a1d1c89a4ec5837e541265ac21f12d132b67628cb519593b16762823b046e3b3a762cec504823baaad7c2c5149956b66e88ae8a77f15fc9df5131890a1b8c897858309ea44c2ad5c5270975439608281a921c9569616a8328a3db47b419f558b8dbe4c921d7c261067a0ce43668111075e1a1a724d5a51c92562aad4c7a10f36080aad3c64b0d221b8484c5521811e0ab4a9055a58306562aad1c18302fa34baad0cf710c263bb26cec45d1b39567e23183d4ab3b42e480d559b8aea12eaaccc6d70aca20c2acbc1c30b49565630986151bf947468e8869cab2743bcac8c01f00fd563622e958cab1f345c6868d1908ba0794ac6c36b07b64182ac5cd4702fa34d2724c1811c915626ac595891572192c55d49a393461abaac5c6630cae193c55b55898cb6194c6255579807655e2ac3c24700ed561611d952a861708c4116830b21a5025601b8094ab07042409341f983f2099aac0c1bd066a4842abfc1f30c4e08b2abec53902e955ee31086d0aaf30904037557787e63192abac03700e155ce345868915e955c6087813682e706fc0b9556f810e0214698556d943a15fc50d45db8e5a176a750cea11f8555ae4f789cb043e28f2ab4c5e30cce1812ab3c1f3055208aaab2c0f705460b3a8b2c46906f20f5a009c00d00262142634c6911ba2194c162887f18d2220a2e8c2a722ca1742ab1c433246555861588230a4b315f492c45198e5a1462a1dc6ef28753fd627e8ff4aabf0b6436852498cae1a2436a92490d6e07c225bc52b096d55761a48360aab7163c0af878310415566348864f06a9555e41e887eaaab10dc2a755539ba2446c6f655518a6252b2aa7c55f2a9b0d14418554b80aa53ba2a0d0a10a81253e27c894f24c1552629e8e529f2718543088f9299eb0a5c67a51038366023407e9102809306cc0b9401586da012400a509da14a))))) (q (q (q (ReplayFast.packedGroup 6 0x342468281a92ca21e92007c00f1a39004604380892cd6343a007c0111a1a03140078c610046348c18182391a1645e41ff81611a321fc483f84ac8607003c63084090efe12b468c83ff060512b66318d1488131fd418181618046348c0078c61002234341ec841307fe102468f8d191a2e184c67384bf098605846904303801e3184062807f003e006c8bc80231a4641542fb8d1701b20344065848124522a441f38c8f0a66347a011c00f18c258a468480111a1a0c0c688829701d6008a181c0d723f1008e0078c61082a59c46908073095a008a0b0c1c31a0901ce22d81611a31008e0078c610022343402e81a5017e41fcb108d052ce6008c18192bc8047003c63081a5024e130495f400f8022343402e81a5001e348c68a81b7038206f40e28d091a0a341c95e8d2101ce021431780231a320584039907f10aa12f49118c651a22345c14b823b0ebf00f487c4073801e348c68a81c51a42070468281bd257a06dc68480e70c5e008c68c81611a0e02140088d0d00ba06943a890d91a1601cc05f416188be115c69281611a3501ce0088d0d01ae0a6c14b8072804734540de8d07010a06dc68480e7038a34840e08d05257a004468681a501ae116c2628c6d27b253a483f8d1105361d4468790d90046342a317c3d9080e0ff468b8d19007a33bc636416186f225ea039cd0f1a22008e1408e02801f003c0739630801f0044686823f001e34641f28d1518c643ac03b400f9e9e01cc68d80890022343411f96711a42003c0d280d901a2032cb1d8d250ebe347c01187a721b201bc68b8d0b006a001491883710b3e1bcc267860d0c5e1b44428938305ce0a6c68892e11a1d008e0088d0d00ba069406c80c50e961d443ba878125e21e6414d82971a2a06dc0e081bd004634246828d0709024af429e85a702c2074ca9ac3412b391d7e0088d0d047e59c469083ed0ebd3d3e0088d0d047e59c469083d907f6347c3afc0770e961dd468a81c1037a341468384c1257a54d2039c0111a1a08fc00781a500e60f641f98d17007a1d7c6928f4f053619f46874f4f8022343402e81a521f212b604284ac8ebf08fc14f875e80e70de40088d0d047e192406c8d4f2106183421c8d17007a0fac039874b21ea37a468780bd8bd619f431f400f8022343411f96711a42115c68d800f07d63d3a007c0bd1a4a02ccb388d2108b6346400796698e9601da05ec45f2ce5003e87a8775017a004468696690c1a37a41118d0f001e59d46828d15036e07146848d2110aa115c25e84c11a3641dc1fd8d1eaceb070c69084572cd719f468d56698eea34540db81c1037a07146848d05257a348442a8457097a459468d50f781d603a4684962918c1318e0d281c1037a071468292bd18c634820fac0e92af1008e0e081bd21ee3412008c0112c6a07d2008c0231a0a0044b184023a43a008ab18cd09036e3452008cc61002200ecb348d0a80230044073966b221a12b66838303837a3452011c1f52c520c0c0a840118782035c115801103d6342c11880230c4e348c1218d1101ae08acab381eb051e12b2011c0d7045603140088231004634521e0c31f1a2504ae22e8d248023035c0089653046100460088d0503823452008d6751a46189c692862d1a321174630812b002259ca095cc61018a035c11581eb1a1609041678d10802334642628d250c1a0694179812b0efe1fd41e083c300da0034008873f053a58c468a567598c2035c1228d0b1a260c0c6b556739a4259c60e28d14acdf15bc25c566d88ba117c22c8d191a42347468d83fb2b690f0626283c0a2bf10448af566b85e607d606b81f5045539ce9e88e73010e003468783c30c1a4c02b34c0d72ccf4d6c6b556658eea43dab31d5791a155986179822aac77016414f86112b832144303c7f9000a570218ac0672612037415282c98d463442011c1f303d60abc2f7801d00fe008c68c862d07f2348c30385f72c760b24b1c4023803a01fc1ec81f31a1e349414e8229055e17bc016860d075a117401183c12cc234140e08315082a3472b30d6291a120abc0d493d101d634448fc8d1c804700b425e96591a0a008c26281c51a41008e68284c51a4200a4011965f81ba119468e565d852a596e8bb8d10acb3070409b5631ac62343ab2bd6532acd5956ab38d0eaca7344c181c3031a2958f62018d22844f0ffcac89052801700240058226ac47021c0f4809b2706342c11d917918c157c60d49640a6f703e468e517781fe3472129c29504d645dc129518d897a1314b1e5061838a19f4af885a48fe70db421247a5897a03e483087f31a32118c3d2937b0c1a184482996231a451e9603087a10f4a1e6c83f812700064af468a808d22f206f49618d0b01ba343c152918d1a214dee9bd91791a151fce25e829f0c2a1fcc97bd2f7263a3d3c68d47f38fe21fcc83f90e1024e4fa60078222a0c30f641ff84091a32345c1b5845d263a41843f8800f27d1594603093092c9610541ff84131a4613bc11e964f9a2259368f28d14ac9703e48bc8d0b046a59266889647a4463452b22c4030c5a4a641e8516b80c203dc06e430f861e45acb22813b1a2545ae0a18d1286270a5c14d8d1122d6343a110c46704410c3e0998d1d1a2a0c3c18996471a3211748b982b31a49591e1be9050ac8b0554b21c3051a2943a68748076a5630de4828437786ee) (ReplayFast.packedGroup 6 0x444089921880fb01f463082070c1a04a4179810f1a0a0c4c0178021004e0c0c6868d15024e02bc0d881a9035a34846848d0708de0444089912d1c0e343c68881e90476088c87a874b00ee0f641e7887909a254bc691412782520c0c6868d1500fa318409382070c1a0bcc189800f06b20cce15282ab1a22343c87b823b1bdd0c0e09482f3005a58dc115407d9a2a0c0c1038021004e003c1e4840300fa348c06e82b3054a0b246924303821e00bc00d830300fe03241e790830932487427541279a2a049c6308453040e0084013800f26f6037496182b32b75049e0938453040e04a41798027005a003c19980c70c3e348c123823f1a2245a4686461f8c5a343411d8d151a22488c68e4333801e08ac686823f0476348c68886251e9e3492093c333016602ec22982070c1a043c6828313020600bc03b83d9079e12f4093907f2a56343431c862d1a4a348cb36952e866734740178453020602ec0878d050e961dd409384bd079e003c1fd83fd1a3e348c2608d2106123444123833308fe168a199c74b21ea114c0108027001e037419996371a190cce103860d0042003c6f48d152586343a184c021004e5932103c10f1a0a040c017812d07ae0f4425e8d1d07fe318410380bb0166049c8758606840f00bc09683d11a3a0ffc63083f31a2e00f408783fd1a460f641eb84bd1a0a040c0108027001e0c2469081b1024e081c83f80df01d21d4406e8d1100ea0a8c11f8d0c8613347401080272c9e00bc09683d11a3a0ffc63083fd1a46043c6828021004e003c87b82070352342468a82fb23c60c546924207805e04b41e883d907ae12f40878d050626040c09387ef20fe0004a934129825204b62318d1c8253006c1038d1d02523f546304129861234440178207079e126425e83d1021e3414081812909a234840d8812d20fe43dc306810f1a0a0c4cac28d0d243218e40888d251a0e117c97941298612344487b802f040e0f4430683cf0626347c094907f0ea25614686862d1a460fb4ac343099a3a00bc10383d10042009c00780ff0f4a43fcadd4207861241fc3a8833318c2081c68890f71a3a181e1fe83f31a461e9c68b433387fe3472184c10f1a0a00bc0078d15061206a40d68d091a0e0444089812907ae482c68e82fb1a4a0ff418a8d228253043c6828103097a04a2184c10f1a0a040c092420798c6009c007885d1a3906be179822e821f0ccc08781359db23492087c333021e318c688410f8666036c087810d005e00b41038d0d035e346490c83d7026a08ba0d7c2071a1a43dcb108c6108ba00b4086810f0c0e344c0858d07035e0214189802d061208bc306867b0e75181e1238d231a260c24117862b2af5081ea9b90f7035e0ccc06d810b1a0e0214189802f0c3e348422f820718c2026c68c86070c1a1844b1e83d08c0f43dc6f78d0f0556345204dd0f70c2a026c68596271a39081e0d7805d0216341c04283130ece4384a758d190c0e081aa75c1af00ba042c6838085062644543a7833301b653aaa97c3ed1a3d53ae017812f00ee0f641e7461f805e187c22e8d1d1a32138489496248c3f017487b81af0666042c6838085021e0434189802f0ece438468a80db018e0aac68781e9040e187c68c41af8666036c063810b1a0e043c0868313005e008401380af035e069c6908d091a2a478cb148e07055e34946308d111a1a08ec30f8d191b3a0f8c1ef8d1d1a3e345c26984392466565a30fc00f062a1384691861f07ad32de17d8d088667009c010800f0666037431bcd151a260c14a3e43338666345431b8d0d0216043ca748d1d08ca11842ab8cb729d631840749648a9d7341c68e84611a361194690853d08c63494b148d0901d63444a7588510c8153ae6868d1d08c6346430a8aae996f54dc9118d108667345465b8d13060a0cca65bccb708c2347265bc10b1a0e18dc6868d1b08a60214189805d0ed21ffca75853d1a4211bc65b8d18a9d7114c21354e98042009c00780df01ba4afe2338d1c8c6f58d431b52198c6618ec3684637805a08aa189c313052600b431b822a9c43388468d4637aca60c4a318c6310c6d4186830849d0b490c4e0108d0d1a3a0a7c692800f08ce0c4a8f0d643066545ae0fb81f30d0544a61fe90ee9e9f117422c8d1d1a32346c048885c9dab08eca974cef98c645aa673c00f06b1214620a80ff001e018498487a51a4a486468b91071a16559468681e510a2346442e8c63854a3452428c1611a42592cac682071a3e1ea40a087f51a0a131498e47a5854e44a2256c235047a342c8838d228813039c03843e1853a09520b0d2bf060634642568d2307c210240b08d110c5f348c3518d248813018423280f9001e348c98480dd1a3245a41538d0d2b2a19042048a92895b01842568d1126125932256d055220e03e423283031a3201840078d1706d60f6c3178d1b01220374689957f2c52342407582b51a1604fc68281a909861e9422e8d2505620ab46868d0f051208d425647a5a7a20eea317c3031a32345c1ed957f2c523424075808908aa344c09f8d050352130c76a44ad84d6292a181c30306f20dc4225830301f25642181c46f29d60c0c686862d1a3a348c9848061001e03e482a91792a8245a49fb85f72c710c0e1818d1c881308e411e8d0b20b63442181c46f079e13840118d2502c3478468a4023ac52)) (q (ReplayFast.packedGroup 6 0x6140118d1908ba007c6918d1d20aa345c1ee836b077a1fd407c805f2c5234249808d0f053a09acaf8876921ee344415192ff045a013ca8882cc84d74c04687801f1a4635546958d110512342c121826b14ad0586011801f0d1e4c24030800b0c82058402681eb006617b431e86f5035f436c68a41618d1e007c01186411a3a41549fb9657009d04b614c9114809f007c6918d1d20aa17dc68580231a32117468b83dd06d60ef43f687b301f2343cb1c81e705460b3413483e0804704b400f8d2305924c240078cee803f347400f88511a21007e027864900223494b10841501f201fc00f90ef2c8a008a027d57f21ee19240088d25082a588468296291a120584690845f0352346483384c5003a013c9e88d17263a0dac68683c30c1a06bc739430983563422011c0231a1901ce2f2860880230c4407c8c612c8e344469184671a260c241898d0d04760a5c87b83c90c1a189468c80111a3e1044386867900e61ccc1ef8d170c02342c0f2822321ea1d2cabc407380e63484006861c8023348c3128d190c1a0c4407c8c612c8e344423383131a1a08ec14b90f7066601dc67a874b00e643d4690801104490f261888467231d0c4e06386270d390c462338d23001e0c4cb238d11052e348c1888d130612342487b84670792347c208870d090219dc2dd860d0c4a348468c80730356004c262861d828634121e4cd231a26591c688831107920c242798ed91b7a119c00784e3a6120372256ced901b90f26833814b082a416400f8d1f027e345c4bd8d0502c2346427783db09862a2a188c467001e0c44686823b095a3182184c467001e58a407e8c61061208ec189cd0d06230ac431393628613138c68f80fd21ee119c18883c91a1e1d2c3d883131a1a0ac418444e381fa119c8af43c9ac523184233807706670fa41f18d171a3218948fb4313801e34541599184862358a463080fd08ce003c04782ad2a42460403380171a0a34640a48d1f098601dc8b7953f2cd50c2600780650c4e550497e8d0f254e342a153c3712c3908ce0a48d12840f1a3c15782071a3218b48b5822c840f0dbc3f28459084904a68188d06821f06ac978409ba612019c0078f9680e7116c68c83fd00e501f6090814e804303fc3d2400d9a12318400680212c910036984800f001a0a9c8ba402180ca0084686400d9a2234546848c6100423434229800f1db201f42d1800d110e346c22a8d190c72434c116400d801e3b6495e8d07001a0c9cb17835a80fb04846cc4021904a00461798de51a29003605d84530b46337425e85390c3a2152005c00f004e008403e8d190136341c005845d08b611546928d211a3634744438ed928d1002e04d8d07021e341418981030042009c007800b1a4204a4119800d1a4a004423980dd1a3a0bec8c18d0904363442006c00b1a4208cc04d8d070042003468891831a39003603e8d19040e343430a800b1a4208cc0068129021e34141898021004e54dc00981a906223422119c129040e343403e8d191db2349430a8d15054a0aac6888d0f2a6e37a468e87a90fea4bda094c00b1a4204a487b8d1d06123442094c07d1a32043c68284c31a3e12f40058d210042009c09481a91a1208cc188d22d1a3908ce06d8e048253081c686807d1a32345409482a505560acc6888d0f1a4a021c0f486152a6e4e0a094c12905e6339c68a4129897a04a40878d050626040c39f800b1a42026c6838021004e003c0448d1b08d6152ca3780dc8253002c690809b1a0e003c06d81290112346c2a585a48253043c0948d04826b11ac837400d8042009c00780df2cbd002e016800b1a1a345415796610016343468a82af021e34140d8807d1a32131404d8d07022604441898103005a46d43bf87f5026a44840438089001a343c68d83c30c1a08cc33f83110da104d601683c90c1a08b2005c00b09c63452005c1351a2201f468c83331a4a1854631810f1a0a06c4262831302060f24005912089c704d46888c63001e47a2199c1351a22043c68281b100fa3464262831302060a9ca748332826b043c68281b100fa34642628313020643dc09a8d25066700443f74135a1ee043c68281b100fa34642628313022b1854a9b8013a472004c1e1409b822a026c6928021004e003c153813522ee037209ac09b257e349208ac09b1a4a4afc1998d1505e604d40ab802f00360084013800f0c3e043c682800f02ae045404d8d251a2204d419982f31a2a138c69090f7035a0c4c042805b0cf6455c3c18103001e0d6c33e83271c41138e0138021005e006c01684e306b60b9c7619061067d19ee1998d1505e604d404d8d2502ae01f468c802f00360084013800f08aa346c33e861f86b60b9c4c343339a2204d41038d0d00fa34640878d050042009c0078d150666114c8b980dd05f631844128d088667344468a90f7013634940878d05035a021403e8d190626040c0108027001e448425e84c50986348468f847323c60884702921d020104d609a809b840e34340878d05035a021403e8d190626185422e861f0cf6344404d8c610666345233dcc630c3f3454673807d1a3211741038d0d0c2a043c68281ad010a0c4c08182f30e7e0f2603e8d19021e34140818021004e003c06f80dd1a3a11942308d211c4a346a181c4650b761672103c02d1a2a0abcb17822a8253040c189873e824f) (q (ReplayFast.packedGroup 6 0x140118d05003e318405a800701be002c00781f300ee341c886803b1a161e1c140909c80ef0cd497589f9206215b4b0d400d803e318400380df001a342c86c874d0f36000414b8d11059609a4707400d80020a5c688829b001a343a002c001003e31840028d0d052e0a6c11b8d111a1e342c006c281059500160928d148007000468a82951a1e0a6469282971a1a58bc81a4001800e000c17d80008007056c688801f18c208ec0028d0c8003000400f815b000e04040068d1b1a1204ac68c80231a0a031c63080771a1a000c3a5877521ea026c83b8d4f097a18349f48854801b008c682801f08b2115c00640039a1201dc68680231a0a007c630815b000e040468880010256346406f806f022a181c0018d170b3e319430684bd2b0a41fc42a40778782001c0639633003e31840ad8d110782001c06f80c7001e55e43a587b1026a343c03b8d14826b056c68883c1000204ac68c9017206a18b4317400582b63444000801f18c20014444412b80463414003801f08ba116c68e82fb001b34940068d20800b07ac00380c7003e3184116815b1a22091c69193750c4e04ac68c40019a2a00146868001024b58bc003801f18c2436c68582412cb502d617d80068003088c000407783ce094a000cd15000a343400080231a0a001c06f801f18c2016487c800300761cfc68582f3035d00060118d05000e037c063801f18c2003c0438085016a00040048d0f1a0e01bc19a874b0eea47140924005826a34540118d05000e081c03b80048447001c0118d0500ef06a465b400582b6344409a80231a0a001c06f80c9003e318402c87f9222a43e49ec874b0f46001425e807704460f641db860d07aa3462103c0231a0a001c06f801f18c2021c04280b51a1e341c17f875282b745dc0034135800e007c630823b2cb504a6063822a822b007c630803d000e037c00f806f18c1013e2df8134804718dc003401386e20f3a003cd1d0026001c68c806708c6003c98484ac8027001c68c801f18c20a240278d0d047643dc094860d0b3e345c01e801321be1ff2009c115000e346423181290c1a0f441b480231a36004c21241298046346c0038d1908c6003c03382071a2a4b0c687804f1a1a07a40098289052e007c630823b001637a43d087b30ff6095c19384270a72056c09442078046346c04482070512013c686829721ee008c68d8089003e318402c8013000e346411d860d0b3e1d7c68b420780260a240278d0d052e007c630823b21ee0164ae041159a4a001c68c8463001e0ff469183151a29008e6928d15000e34641bc84630026019c00f8c610512013c686823b21ee003c96183151a1e348c1fe91291a9e183421c8de92c46345c87a803d0e963b541f48d1f09ae56d468281b11a41004e0038d1900ce0a240278d0d003e318411d90f7001e114c68a92c31a1e347400980231a4a167c22c8d171a3600f46a7806f07fa1d2c69190f50c2237a2011c00f000e3464033801308a6345496195ba8027004c6908d15000e3464033930923c5004e68a80071a32019c007845f08ae34746928d1b05664412003c00b001e001c05d8023002612f41878136800f013c6868d1d022a0a2414b801f18c208ec87b800b001e1ccc1f18d1f040e001c17982251a0a04dc269813d06123482112c207003e3184144804f1a1a08ec14b8d1d022a43dc39983e31a3e06a41198d08800f013c6868d1d022a007c630828904760a5c11290f50e961ea43fa820721ee1ccc1f18d1f00de001cb1583c31a1212f409e8d0503623484113c4651c09081e0278d0d1a3a04541448297003e318411d90f70016003c0118013097a04dc179900e822b185411340138046018c0098455040e346a009cd1d0512013c6868297003e318411d90f700260454113c61300223492103cd1d003e3184007910524063474144804f1a1a0a5c00f8c61047643dc6ce8d2500220ab43098d0f1bd21ea487a87f50e960efc0038ed4804734741d68289009e343414b801f18c208ec87b800f1a0a344c103860d044e349400884670c924c24011845b1a4200342e18d1523c6168c0a48cc51b29089e00f8c610512013c6868d051a3a0a5c11d90f7001e367422e811507c612f42628d1f1a4216eca7e42078512013c6868297003e318411d90f700b2081c692861508ba0614ae042079a3a0a240278d0d052e007c630823b21ee004430983e510ea346c33e8d0f21d237a2027d63700ca0a2400f8c61001e34748828d1b040e3464113804e840f3474032800f08c6138a027cd1d00ca003c0278d2108ca138a027cd1d0512007c630820707ca0f8c0088d1f1a4a08e414c836f08aa022487b801f18c20164005800f222a444c164886d009e0f0a164c29921ee007c6308059246a1d2c30692fd2cc5081e68e8065051243dc1648d230022349400f8c611a2a081cb3442c9851243dc00f8c61001e4c2406e84671a4a183c14c88750592344a113c241044d0b268f081b11a090a266888c63059d09ae1508d4a847306ac0d88d09027a3412113cd0b10e6344a027d6412319008e1f28732803f4dec00f8d25261201840078d1d08ce12b200fc01f1a46008c306860f1a32013c68e416180fe4a64b09404f81f2089a011c01f1a46008c68e9055243a347c0278d0d02c2342c11c958e82c33474b138d111a2a0a9464b404f82c2) (ReplayFast.packedGroup 6 0x1a24aa650d984a20cb211cc513047140ce3e6881706561b0481950d3a9ee47e25fcc55f17f1063e85e818ea17703d48bc50b78db6195437e4fd5903e20743ea88811fa942a600b92cf120d427632b8c90a12b1a244c5506f8d36489a2a0c56502b2121c2a0912aa0c3019c20f893a8ea705642af8752a0b3015430091a0a06b03848e05017891a22b2807c56323293f56a838d209fa3072caae4f918396539a7afce890d463ae213ec49504f93d3eaf185650ac2283a76cc7cd25a109f613e854e9dab19fc368427d892a09f491084e89d671b242764d13834e344a757c68b2801185e32586168c0f1bcc3034ea9834e551a31bc03d0c6d08860e282209cfb1b8c9174e73885e579a724c6892b4d348e3658d229c6f148ca414e2584764bba23fc455275909ce07f8272862311fc18843c186460f02141c28327ad0cce37983329c430a1485b4e0f8aea5162703c5672bb938162ba92929bdf0384aba4de9897e550a6dec17d2a75174e39685d29b4315a492a4d99810655ba0bcc1bb02f1360603090ba85fb12549f7405b80b60bf26a9c3472861352e3458da09a4b1bb47574d2389364fea67fc68b19fd34861a0832a9a3f15aca704d1d8b4e50da68dc56b27b934662ae9310813b02747544bef97de160c5fc4c65a0ee31942264d178d021a1c2388d809a2b4dc46e68dce9a27038caf64d11835a560a04ac26d01290c6e363831a9a1f343c72483e307b6337a687cfe71fa20fa46744d0d8ae211e41cd84489a1710542078df09a1344fc2ff435d86ba3aca683c5832a5134163e382f699eb160c4444cef880225ea673d1371b2d33763478f149113072c4444229845207f265bc56126ad325e370883f8d2220fc76b4c8b8dc645149ca87289907149c8544c638abe0564a054c61a5a61bf2614c6f307963e42355c727212a1aaa581c6d31cf92bee350835e947f177ca154a1b86961a2c39e49d385aa46f24c5c3492a45261e1a4873c901b1b8c24284c7101a3d7a444d0b3272a557243ac66b26f121ce34593f080a70eac029907090db15ac2178395089d09ce2338480808308d40f28273008256a22ccc59929bd114e160845290ab1b5436b8be88c2f177c76b95570c2d21463438681055a1a72412d3290d4d0a0634882808fe7178c97446198d223744aab8618855f559c921833f055e06f41ac47b3864247ea3d8c2eb0d921c4a38bc5250e2d1e9638387228ec30b5c9af43bf8f620efc19282cb281a3cd48578352877f1ec432483bf0a061d8452686d913164c923b0c3bf0a062b7c36c87a515da1ec4324871b0d122c043348b03149a1a449928f1510c616b43b043bf8b4e585c58284f5161a158436b94cb0f620efc3348b1f18d229621dfd35b0c92169c58e86892b6e4ab456d834905b22784a2894b50ce21cac37983cb0d1e0efa3d8c7a50b4e1ecc3d896168d870b5436147b18f62140c3d287b3058a29623d9c7b30cd62b741628a4a8f671ecca018ae88f671ecc1628a4b0cda295419293492aa51ece3248add0cda2b9c52486e10d2220fcad647b1ab5e2b7a3d4c6bf05ed1e962808adf2b5e14042d3850707b2532c27d8afb15be192419287a51606199c5808a4d05961a243578849108a213c3d6902b0fc61ea45608649228a2b4c86682190c5a09341f18f388f53576485947a58dc21a4499486ac8f47177435b92530d051e8604d86cb2ac51e6e6a9926124ca218c2d587e329cd1e0e290930a8ed313f46cb47678352074201dc5e5013601cc70e8051050a00ea3afc6272ac11d4e864887b0f9a205ca2a832a8e7f1cfc4ea834113a51cfe1a3834313e91cee1a5834915c91cce03394aa8cf711643f9465186fa0f3a31cc02d006248a41d5426b80a6476207bc0f704d50eee22d85ad097e0eecae4850881671fb43a683bb016601c208fc4a5023d163e22b85ad0b1d18de1f4953922461022317c0510341187ea5c80728c3b127424d904a8c0f147c8bd45f78d0e10fc14745ed8bda192c3288a908bdb2a4c32c8ab6800f327c00345c38062099c156887089c717cc04d44ad8cae0d52021c04301c605fc964815e88db00b400d821688a7196c345869119062602213c261051d0f8610a929c8793198c99282c522910f0629a86f10e290efe2f586472ace1a0a1dec4f327650cce2f683cd0c790c56a1786a88627083c94e431183c21762187c349068227f2184c2c32b650c1e2b28a1a85ff024423592e485f711e483542e3a00a0b363518f64859330a42c18c3a853706fc818429785be0b8a144d4bf0d050a06344864b0bbe1a9c9a085f884a70a6c6f74239891a12ca119c2dd254108961cc959a84471a3ca9842078cf253e20d7c2f9098242ca0adc6c90d8e4ebc17781358706547a096d5bb05161a3c9a3412ba4f250d47628e36824b0d1c939411584c21a1a080c30706b102d601985f304ca026e219868680ef083c177403b815a03cc84d4023947e15942b18c20803f030c9ef80fd2a961132008c0f30159003e9aa8724801b03ac096400b8e42068a003cc8d1915001634e846d0d0d000e21692268003000c179800d1a1a0004003965d2ca9000e0068d0d0046341400f8c61016a000400380df0016003c0028d1102020a6414a80031a4a343c68a8d19002207cc1f2958700ee59943a540058002001c002965d1a1d001668a800d1a1a)))) (q (q (ReplayFast.packedGroup 6 0x233e9ad88ce927f31f49d4493b8aca253a467c8cf18e10b4616892cb0af642a2467c01701aa3fbc48386df09e61bfc42b902b119e149c28a815d225e258a467cdb3038e03547f78017120e1b7c27986ff10b2200471d88cf0a6e258c0ee93a30aca226a467c0d51fde005c48386df09e61bfc430882f0a364be40ae48c1a75e078a168c2d10a0a13fc4bc42d192c613e44b040d5a73e035446788c105a2192418c801712d61a2449d8f8310fe1d14a4b86a89277019c032868f0d2232b44b642bd8d1e209206ac0d301a20d6418c80d501863d0c167869d002e0af2467d19f11830c64168866b01a603441ac80d50d3a030c16783d9057b019c03280611e6a3df47b88cc71dda0b1415e82c71b390b46168806300c214d40a942d181a603441ac801705a2019c032896b1e863decad0896c85a30b4400b896d0c963dea168c06700ca0b4228cd3bd0d9649ea20ec4f927450c6649d8319083a353428f8944883b057420e8d3b128910760338063259633142bd8f1b1bb64c6a18cc93b0632251428b8518863324ec298841d1182257406a80d300ce018c467894b06321834348869d1fe6131472243198db2256449f868f0631252e49d80610c9211e4830493f80ce018c49f8e43098a3fc249fc9590dfe217c3a2893b0cd2254c34486a6863315ec06980d100ce019403185eb0c8e1bd41ac83191c55233e20e88c124ca2572460c93b01aa034c033806500c6434429789590d3a14643708691128a3fcc7228f19098a184c64b900a883b24ec06a80d300ce018c2798519128a10744ae90d11182256434e84bf0982233a20ec4f30a32251449d806700c213e449f894b0c92195c20e839f12a5252e2798519128a13e449f86e30dfa215c8158ddd0b0a4d2c4a54ddd80ce019478a8ed70d1e25642f586470d8e5472460c4f30a32251449d80d501a643444ac869d1bba194c4604ddd8d221b8c0338063192e3fe42618e46992f19b44a9883f1181146649d806700c64b2c662857b1bb6257428c872d2322192433688c112b2325c4a94ddb99ba3c7c4ac4cdd80ce01946ca90f30c9233726d8c5df0c9617e26a6c15d1a77160c18b8ff512b9342e132833e99231b7436f890c991f33ec7a28fea945b1b3436486cf0c865094afa478780aa48523bec6810d0e0ab40fc463b874615d46d84633a0ee49f2294c66d073e14a43878721253518ae2bb84ba8c431b1493845e9a7923b0a223c5e903d6181220cc08d1cfd105e36782ee882b42746478c910cb62a52206cc410afe311a094c45f08b23ff2086c04d021a07ac9ad812887f3020c0448d3a87170564a22410d821a3d22186c7770fce0e2a166c6d50dae308a0b0c5230ade12ea093d01f097104360868479061a0c7c086804d2ace44e41928f0f22fe0a342239196821b018402681eb07f20584186831f0456033408681211e260ac406d877d2272052c1748787083218ec319812722be3f0c2d2840d09824014166900682c34d6c0b043c7a8263b3a0b0c30d03d6013417486210c56058420a8787021a04841fc80612ace08ac3be9243019a036c789915f0b4a105c1e3840d098613047f4440d881a1ddc8718ddb020a35347d944179cbe40c21e3c62b061a1e1c3be81eb0456036c030804d021a04840668f130cd20ba4310915f0b4a10540a285d922fe058420b84151a160f1c7518ea11bba39840be8a2c861b0c3420a935b226d0f1e7f384c51ffd0c6618c84c509823eea18ccfbd09863f2a186c1eb009a018417682d7045603341588318821b07ac02680611c520c3409f8f4905da043416b822b2612536c06b82b1066604da186c30d1e910c66afa83c729990c36714830d063244e47998e108fdb388c3f64e119c5a38bc3518e10861b1e1c86d830d05d90c6637a8318a31b12941dd431985ae0c627a4d35b1a5538a69ad8e289c3f12fc70f4e299e92436c20a8e28a2bf1b447e4c49d1f913c4e30384971e253f2624d80329e93105409f915e824f0f1c09380329cbf00bc08994d687f3103c1fc4df58692458a206cd111cbd0fe682a83f926b6436c6ed43f9881a37d41fc905503d64d6c89c822b1a560ac4afa82ed028a3d7a794ca5905862a1a206d35b231a10341fc905503d6559c89c822b21b60a4c1588e29020a38a47a48fb91f923ca47e181a901d6117404384c30fdd46361fc81eb027e430c176822b1a560ac4afa4df59e6637d27b3c4730b4937d69ad8df51a563d9c1fc95f505d93d9e86d813f1c593cce15896669beb37d49ad90db1d4a05147bd4df5835210341fc905503d637d48008feb020a130c9ad9567227208ac7998f6705260ac404380eb0fde11748045121a3f2036c89051858bca46068378850a2f747b48124f659b7a54540374f579eca13147ab51778be6097c341517584c20a3289ec6d32279058620196450c5a00c40b080c70459360e0478d82a2e716142a0516f818a0364240502da04240b47c14faf9f5e3ada094c12900fd3ebe2d690009f273ebc7c98efaa2d310d48b44f63a0061a8c7b1516b86a60b9c79851698ace164c2a95125a24a066a8afcf7522934294861835280df00e4073806ea26f436c7ba5125a6fe05e2890c0ff090144361309530a1ff44946e850f7889a12c422441fd84be07f287ac433244d43ae2958224a1d314ac7b050e1a55e0e6c33b50df8daa) (ReplayFast.packedGroup 6 0x19c030852b2679030e36f913c8047008c004828701aa0c64061889d11920344162834902bb1d0cac5406380c60184295814e80af03541928057121903461928982818714ac01180d10186018c030814f03c6105ca8e402380120354011832505de260c3678f6c8047008c004828706324a7417786cf1eda2324493958b06821d0a091cdc511cd008e011800906320bbc3678f6d11920afc4734023856a034a004c2870012048c011806700c64a7417786cf0d92057427984f909da40320aec6df0dfe0c6416288630fc621643e683191bc622ec8c988b28047048c004802302ba140c2b081ff06320b0c16288b30422234c32b835d2491008e3b480228247015c00440d381560a4202bc0d506320c9440240098046035418c80d301860bf4004832511b60b3c27c83170292015c1a389b91165015e18c87431b2d002617e8023050e034c06182cf090a1bac0bd80170632015c09184f9062e4084298885910ae2184431815d1002201c41787e30ac257fc254804706a2087420e81c9001207342da4009801201c20e4c1c906c91076375806700c60184a61909280131d2c3a690e30232002424585810ff10d46033806500c65314849412381aa0c9406980c3059e05ec00b806500c6018418b853102920d447048caf1cf236e4091803901ce1db21a8c4f301a6030c167806300c20d44642823f1c2e1044709435182ba034c06182cf02f6005c18c806700c2048c1a88e871b9632fc0e680390ed90d460ae8319098a0d449f584cc86a3158488487e0862f0354192849f0632019c0318061029e071c0ee815d29f63d6470a84c5275231f41b242fd80460344033806500c6018418b8351083a356c66288cf083e26dc303814f03ba0bf220fc31706a2233c14380d30186236c10f8653059e01946dc8ee91dd6129477184071dcd10762e680d486a314d428f8994862f008c14380d5062e13cc28f81492042216442f874506a226443278319203a26e4475435186a23c3c4c743518f760c644dc8771119a511c4754317850e1b7c011831706a22644787898f0d12195c4d14351850e1b7c18c864f0dfa217c43187450fc61e7c35743178dbe019c03180611ab60c5c2bd806300c2057494a89aa80470a1c033806300460d4420e841f113e147c6ad8cc50af6337478f88aa883f0184033888d09e60c6436f834911260d9c3ee885b0dfa192420f8063029e37646ad958b1199224e279806300c24a52446c31906921d0c810441d86a20c64011828709f2408443187e3083a05744468349243d2236834806100c613e4810815d029e1584430882f0dbe4e3c44684112126019c031857b1eae384a446c15d00ce018c2d894c10cae193c4538f0f1155107601184f906a214c49c780d301a20d647a5435180460a1c18c806300c210741a89295050e008c18c841d069231ac1b087d920561a8c7c1435186320d241a8441d858a2232011c28701aa008c192841c815f02bc038441d81aa0c6445783491126242c0e38149083a24364ca80d30186019c032806311b60b3c10f8e091dca130c774490b91260c6445780d301860194031806111b60b3c10f8e7903960574460c531029d224e18c8805858a236a20ec31900ce018c6ad857b259d008e06a8023064a26da011c6d7004619ac33488af1362236c2b2868913160c62011c06700c2008c20f847900c60184834814e80471b5c24f85350a6222bc0ae80232796107478789b0883b0c643448df486a313cc298902102ba218c0e5915c850f03541a88017112615ec97382870a62019c03088050839224e143853100ce018440288c1121a233c48d841dabd61b7444986490dfa11e442c880100ce018420d8383083a0e64485441d8aca1072467c32501a92306143853101aa0d440338063198a337478f8918900b0a1c3b4c53100c2018c18bc1dd029d0a1e18c815d062e12f414384f30a6a14ac48d890b0ed21b742b08485100a216442b88611002201c41793a3008e233c46084c92a36122c0e491cc919f160c0ae4287850e3702402c31702ba035427a896f100a21846cb8350862f0a1c0318061121a147c0a7428782ba035400b806700c6071c0a48287121a4b9c66280e50af6242c18b891b1356140c36d93a9123220b46ca885b1e090a1e06a8149038e05741438351864a246a143c76909fa21844179259121e495c97c890a81ab0d4418c80d5128a233c143806300c205340ae89790ed2218c3f181c7214a539c493428792960a1a467c8cf050d03561a8828701aa260c467c52b18e10d46143892b06320354467828701a60344033806300c205749ad814d02a642940e384f30a3e24d41a889950682386c7b88361098a24fa467c8cf02ba2516143892b8a6231c2467d35b0a060c6414388cf128a252c64886ff10c61f8c85294e71255252e28f8c70928b071c6d948cf80c601849d385610a06365c430882f0b69230664889aa91373d740e845bf8b7e4e4a18dc2d928b90a1e1438db285a340dc9d74287a6b60c6c0e380d51fde005c18c8907050e077444d83491d2213cc168428781aa3fbc36f831b1c76071c033806302ba26ac2bd82ed18e21b3c36482868637071c467838301aa3fbc00b831b120e31c427985270a2a40840ae896311822184247882f24b2259a18dc8cf07060194031831b2cde230606880c31181)) (q (ReplayFast.packedGroup 6 0x1a24786959917cb43d451049f78f9a2d14446d12b2b4a1e860ab85af84a21e82129cb89170227dc34485652659042620a8108835f0b5436c902d20423a4442c885710c61d240d587cd0f861f8c22f95a505ee45140758252821336e46a6817b13a60cac29c8be50db2223459e8bab05aa1a24adf80c306aa44d46d585af0356117c42c88570f9a40ac3e1912b035e042417c488d865636e427c8d3b0a06274c6a68c672256055c6e2888d226937162b68dc183ba0672633cc670f9d360e3478d829a7713cc9f38d3b167d2f962798be912fe201c27c8dab038e2fcc2bd8be49b73353419589d30e02435c786885910ae218c34787cd0f861f8c36c8d831b6656941af8969058a0b0c4264db3a1ea2d1a6a6c32b17021da46a68a1693a7274c44f4d978d1e36562bd851893a7274c5c68bdb86822eda4e9c4150656274c1a08d9509e6522c69d8bda9b2b50442bd90d70d1e14626c1d0f51769274e5c48b8113a6353627984f929a22e0c69dc1dd0b222f9690b9225087617524e9c71d0e361c0442c92690706274a50bd0d71e1a1a3c87a8b8a93a715a40558e1c8edb1a24581432b882a0caa29bd0e717f50cae29b889f13a60c1c44f8855226a2164418868906550c1e1838be5142d0cae42a8be917662e245a28bfb0eda0b5419549d390aa2fb46048b49171a2ffc51183070d12274a68bca190d124cb229bc53709e633766488cf28a6f0d4c20a86790a6e12f47e68cdd1ef533ce397904899bb05240a1814b1d4a38b466d8ddf01ce33ca084c1092ab5226e59e855d168114de33c84151136227c29b89791a2e33745a44d1789e6227c1a9948b0db21bf443187e306c2339e0e38ddf030605f46ba8e63009648840a745378cf210541a98fcd0a6e15c439185cb1f8d226e1a9889b1f9a32445f14cdd97da2e345ff917317ed33165ff908b17ed32be5a0908b167d25e64bc8a16995b2d246358b2c97cb15942af8be4992f1a6434d80dc992315cc0ee9225033a012c0bc814e913705ec1a985370b4e15cc0ee9225033a012c0bc8cdb1bbe38b475280e7007206a444d4c858d324dcc234922698fb161493248a7914e489a638c6d5263121e61be8878915f13f44574c6f9686156c5a04c3187064102568c89f1766287c60081cb12fd28664f3855f168126de4fb855f1709227eb08889f16e126c65038b712a9e2eba4d5c0c720bd26562bb9257096a124c0ea488d90c61f8c42c87cd170e2ec44468b4293232e241a08bb2931f02ac0ea498381e20b3a2b4c56916e20d1c56847698ed22e324bfcc09176656fc5a2497d837a4f6a0bac17508da4a724bcca2309f22862093c6dd22790026004812692e700246c14419801210624b6c00922bd25ae0048fc8878f00241e345e9801217a24b3c00922d5258e0048d168c3b002430e42ff80120bfa31cc0090c7125860048c6e92bb0024a2f461f8012187a4adc00929ad2566004910486ef00241bb49538012552a010c0090041253e00495e092970024a6c494580123b0a49fc009186124d6004910292570024a6d49278012543a491c00929dd246e004950c8ec300243b04919801252ba487c00929992436004946892170024a5b49078012531a475c0091f2d0b9e00482e691cf0024914439180120e42472c00926b1236e00492c283bf00240ef48d38012478a467c00923c9233600491829193002482540dd80120372019c00900652316004901e9177002481148b3862e4932457c57d19cd22aeb068a0706962b72453d0770c8d227e1a08345140d227690885529127002405589b91be2520488181a0911b406c1af8251056a0b0c1d08af2900f39046004805815652040d0842127411f262f59518860f1574183479f84a21a0a3b6cbfb17662bd42ae92d48ed3195c5c4464181560a3a303c6571691173632b8bb686570d0442c88630f9a1f8c195832906be056412882b50742287a2dfc1ff0f6515a61a1834115b912e61c983a501690ea6004848f0ad217941d484b923aa49f42aa826504c656e4239817100661a7431a8397070112e6004816b264610dc9e943a9875212e22dac05125391606a7b93d480a7014c84d4541899a0cd4ab144ed88e6462a266c43301361a142f591d6883b49ec65a86cb083912a6247848b82d6558a20fc5bf24ad10762b58433013656042a9435d83fe4a721a8c0091f92555401940b58012558c0b880b486331b4418bc00923310bf61618a4a839b0c4c0e64287a5b65084757422384a2088a0e6c0091b1a49e412e8fc883930e4c3e440fb81f638f20b0cf8f1dee18547d441238d9e3aca072c95b10ad035617786cf096903461a2854080cf087c329864480cb0b5410e82f680c71b3c65c40618ad2492a02bc7e327d5008e0ab94e4802f3f3c78186131f81002606a831f01aa005c0048023064a25ca011c009002e241c36f8319004625ac344865703922312011c319002e002448388c52b160b1443187e300464a748a2892280470c6410893eb11c900261438009004607fc0e680570dbe0844030839f02c2018a030c31900ce019446488e70246198c1e4868b18c225fc34786690c81015e00480d501a20734143852b00c219a433689b701ca015a0e6c00901aa0c940e690eb1305073687581cc82c34f0c0b09068839b0a1c36f8319001225f446486890cc6072616289a280c3) (q (ReplayFast.packedGroup 6 0x156c2b08c188e7f1cfc449834506962b3a4d8cc2d1871166624a859883f707ec3424995818a508a4c8c34913f52446488887a930f519460e434d869a0d3c06e497f868e2b5a4bcc055253925762ba84b5121315d446284bb874a12ea482c5a3037e1552459d60b029d22be4fd858513f909ae224826b0899224e1a4873e900f15742b08b9a900b118c328479d8ab622ba3a9c3450ea51da615f91448df715942ae8a348d2f51bc188469586821a522e6c5830da6173234ad26110c61f8c81786378d460d7a303c68f205d173693a88310d3e4f12274c6631565107e33189cc84a70d24acc4203892e25720adc579112504ae352869f241d0096012803502b62ecc2e68689140e04ac4558b030abe2ebc89a885720560d546e88d8282b7105401a802502b644d443187e31b5615ec1aa868f10b6216436986890d22107c38e835f05860b14274820304a6275c2af8af084a7094c2af94a717f913a638e960f04a65664544441fa5aa261c4eb8253a94e28820adca1f0692105489a835510c61a3c34887e3180e0d7ca5382c315e904ae89a885720560d546e8868f294e2ed2012c03505b20cac20a8035226a215c81582d9083e0bbc0ff90a50256094c36f90b3208200941c184bd0c56149c2744025a26a215c3e1902b10b220d40ff86df0d123744820815b20860e0c2ee86bf0c564ebc8478025091a124410c93b117e9107e20a803505b204ac0bd8253226a216442f8835102e1ebc20f8baf17561a24243855d24ce3424931945b17620e0c5d68573253a20140ff8add0cf229e416582c10a3607741278f690c6e3a2a20fd13510ae40ac7c1868f10c61f8c6e8841f17fa529c1848af0883f215c8158dd10d123e0c34788630fc6216440b91ad26d2107c1af80c3058a1574544441f868e0b1c5768af315ee15cc2f592270d06108421682632476077ca1f42c785b20c4c9408167116504ae01a841f02562fec16384151b550b1e2bf8585058e300220fc03505b22ecc5f4841f17f60cae0b5832a883f1b4c2ae92d515ea1054548835518d21a3ca538c0686570c6c79881c51969094e01a8b450c0e1a241298b2d13ce0d2489a8b0310be28643a28695157e3abc34786911b65094e5a28607006a094c195812b891e35e416c841f28a204aa195c6890d2e1b6416c82ef160607fc63790410706149c3154253968a181c01a825302d615b416c9451100e0caa0e6c16b05b20c6c0e681c51e61094e01a8b450c0e1a241298697965a0d1c55f869586aa1a3c34894a7168d17861a293690afe0564819887a8b53143c80b453b868649ca29bc4370d0113a65f7857f0b0a2fc2163d2d917e5042627784e9079a353a06ac0ab033500d6084803518122d245c686d50d120b1c511834501aa2ffc29b88690ac64d2c6024537a056447c859857b0a6e44aa163c035176e04245c68bdb0aee302434486d516921b94163848f275e14ec0e381a3033a10fc0ab8da1225615ec7e9453ba59e1f2c2bd853782ae31ca163cbff215633142ad8c050a4e32420d7c17d225500d620a803481ab05642af9316806b14ec16380350212035427981af0d1213cc92b85371b562c0c2d48bf92ad914de2b78cb909761b3c1c186df227e41020d7c353143e25fc33c8ce681ab14ec36f82c701aa00d408486fb10b2218c3e687e32256055c29b94110af631cc36986891e1a26c486781ae8a6f2b449a585368a770b1c06a803502122d1434486070a7613cc4f386d324ae2d0450c87530afe32bc96b8b428a770cac68b42c7882a0b1c084803501aa178429d84f324ae337229dc6df0aee1bec42c87cd2256055c0ce81c71d225044344857b265a31cc29d8bae858f042401a80d50bc2181c34a8689058d1a562bb84f324ae4a2c6489010858f1c0443187e321ae1a5c34a9411165a2424482817b195a1e6c8a281ab058e43c22f0c4150aee2d144bf9135038e216476c819c81ab00d40848b890ed203543448b23018636ac4db82558af6080e247927a81ab1da40848b230dbe274c5c44035806a227a02dc0ab132900d6084857712f21b7c38d899113ee0d041a1803509e6035201ac2d5264e15dc36f86571e1a1c0486b941110b2215c34786970af620d43e6902b0f86056c02d8a17143a123c92b8c731b424ebc0ab8373087e0e0c19881a30bfe17e4684808703ce09540a385e1121e1ed401a879d0e72080c6d482f7046e041433c8c7e943b28745fe4a17a6d2161450b8c03143b56ec2f59567224d285e96c8bac93ef04244bc89910dbe1da44e9c9f709e6274c50b8b8493ef15dc06ac0d50c5607fc61849d38e02215c815941126d216145c392d9170525e659183411659226e12887a286573c3486b868f1b65094e44d8b0282130cac4e9810916922e3437282530faa2232403cdc117c5094e44187271ba21a3c87a8c0a8213105408489d30656094c36c8b81100e2cf444687d511061c9c6e8868f21ea2faa403c32b0212274c1298b8110aa13e440389f70db21a244bc87d511061c7c3938dd10aca1a3c5f249798a0644ac0ab89790aca2c0a4bcc9792a1228724fbc4f327ce27dc59f480789e60cac4038bf313ef159c4fb4b8189e62e04a6884f90ace2e0c4fbd5090b22485c13e922106f213ba129c2530e0221643e689f718ce2cf4ad28f0d04a22fac2f5809a98cf435c347870110b2) (ReplayFast.packedGroup 6 0x3c6c34044b58a5a12d47e4c7210e253f1e2b391609f7b0d2c1a38a149f77031c0564fb78e5a1c4a031c06305d93c4e16c890f0b863c4a0f8c6d503e10f461e893771a9e036c0fd4cd999b20f7c7dd4f138d9a3c4a133c26700093e5e21886869f1f0bc4107892a9bef37dc66f4ee988624752771d1df1ed91cce77187329bef3ba41d54cfba5420844366860499ef01547814cdf99f633dc1f683e719bd338e2f2896299c333846fb93a519c53e367d98cd707be3ee27b6c5eb04053d8eb0c86428407325410180329ec3353c9bb927c8b6f04142db4cfb99ee3f741f48cfa9ebb11246a78c029eb300bc1d54f57804a2a527a5c583151d3d2605084809e8b0e1493b4cf79fb633dc1f590009e8741dc971927c9e73559c3af95309e6f3cdc30886131f293cde778860f1df93cce63a8f18800b00143414f2fa0ee189493e4f1b855a099a78cc6830d0a024418b4f138d0e10c44874f0d850a0cfa4f3cab513ce2a7a1bed59f06fa44a26a3c0e101ce351a783c6011e0532ce65983e31e0d32ee79c8f3707be32ea782cb4312553c0ea2b83aa98c70d146314ee986e221aa314c6290ba93b968d682d912d918a62b3946e86fb18a41be4c8f826e0532000c039006e0002601cc03191d3b8e02a82f099c737dc6714c6f8d961b1c6374ed9986a16146204bf997f23e82769cf6320013b3e2b2855d14711bae37591f09d871b5c4378839070a17e435e91d29d6b2efc27c8bc89a1327242ae89c4941328242af8bba945334245dc46fb8df6305c2af8a28947b28f42af8c3a9c6f178c379955e9bb34b5c71b81da9b972b042b08ac696bb27bc2af8b5c93c7278c6e549d193a23762011c023033930b6afe8c2c9d671a241294ea59c7a00ca751c5272a3a378c71e89089d172b946794e87809632c273fc21105de39fc36690ec9cff084498182ef12161b347414e478aca391a4bfd21b05d9145628a929087230e441a0897e9cf3087c61f48b383ba48940ce924f116656f2662d0b3198a31aa739c2ef1cc71b3416e82db0c120e541d380329a2f345ca19855d1871259e49389670065076e2b781dd290a076a730c5750746083410a8008947730e42af8a3a9cbf14c4787839b1a1a11e417d91650e82106a723c55d141912ceafe95db121212ca722c55f17a539068b2841a9c7b08244854c2d874636bc6f18c2d0b8d32461ca890e91cf2d0c46488e6916715cc0ee819d1a1a11e42ec854b037e443a0edc57303ba149c31581db11652b960ee89b88c1743ec305439199222b92119d303042208cc95086cd05b60e443044e3b8746566a717c34713b538b61ca8d1e8f0f0b443c34135826a0bc2715c2111b5d38a61d18f2e9c2f0834177497d85822b821cbc0d301f61902168c2d1264e0e5c48d496782ce25f44b34e15a1b6559c9214e1384763cd2708cdf112464cca3c3c2f10f0e0b42707c72f2145278e1a4834113c527461a4834713a1009637c8024858f46b4163483f8dc220fa04ac0e1012918e6014863891cf2d0c4734db18d1236c2704c56d252d188633686209bf715ac7394b438bce2d0a1fcc08507f10b3636982cc9bc712447074dc18ab616c26cec05921f1007e050801e929f022c4a7483f8cb620fa08fc047023d18e600e86388b1f06ac2c74cc3853e367200ac089002924fe7e2893e9237246c1784991998626446e04ddd9bba2b7c1a18b729bbb0d1c1a08ad29bb72c041a38bbe9bb327941a58abc941f1cec5074dcb96420d144f24dc5941e0d145bc4dc199862dd26dcd0770891336e7df8cdb07be3eda6d6c6f30d9a36b44874db383be067209ac13505a136b61e686469b5307fc97685fe9b07156c2b18a3493d327a42b2855d13d927a65a5855f13d134ee3678e0f1a7535e64f8855f16bd356e508855f17a135365a7856116c934ee81e890e971f2e3c2ad8b909a3b4ad42b094609a2f50cc60e4d098aca282a674c66314c928066748a0106922dea674c341068a2842673d35b14c932be28b8cae99bb05ac7984c63891216146314cc9a9321b42662c1c70af61762657c4950b2246fa36ec6dd0dbe2d5a656d24329660d624d8d045136132960b3803298ff33b49218b9b82c6098c06e4a4982de29242a986cf1d8929260b78554938307642ec451f8796147c63f86cf02623b146ad49b7973626da4c3d1a7130d0b26164857f1d6926f652489c1068e26f24efcca513be0d1c5094ca586920d2c5744c9996ce140c5a84c9186862de263fc6f3079645f25f2cbe5169a158c4f44c738da61b647254c6fa7fa22ea633c5231ec12fa65f48ca5153530c6017892a985b124c4644c1590d240ac85985ad22c5300e6d68dfb19d12fe666483e51f192c8e2f18b2297e33b4c43d4bef8db21c9a5f4c5650ac2272a524c34b069229225f2c56524552f6e4b5816d24652e6e1a0834715b12e1651683cd121d2e0668e8c150aba2c3a5a1c3950c051136051844c968301440d14b3d8bc64e1c1b893b095a3198c5684b238746180a2e6c5630b992bd6a50922095e725ac2a74aed918a547225bc20d042a231425b4ad18c9e2a1250ec661193127de95789f70bca52c2144d30105112866571834b1419285e1cf93c293f706f48d149f79192179c3b049e7a4ee2a9a4eecd1b0b45275e324863a83c7032406c81e293a70d1c1a489dc936f2b9c1a18b7a9127)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be41a985710b4e57cc36c86fd10b217d433889e312120d546d58c6b07571a3c2bd81c7035621c48bb8ddf040a35d40548aed291a1be4338802500960eaca8b83dc92131b545998b2113ca1a24aa746dba2b243ca0fbc6f90db21bf442f883d03ee1cbc39185590e7e26f437c81f70e5e1c8c2ac91eb0d121b6a39fc9d10ed907de2fa8f0103ee11e439f82d90a623b3c0ba8f308e7f07dc23c8a3f0db21bf442b902b0e7e331451f86d90dfa218c3f1885720560c246e88aca83ef3c042b886f90db21bf442b902b10b220d42fa8671004a07dc82b872307a23e0c3478871253a31d47108055009a57a483585cb19c10f462fa905704ca27443b68719121227a20fbc5f5147e169c37c86d90dfa218c3f18857205619c439f83530b860f44567835f21663e0cadf8fbf08b61a3c14c81ab01d6017c0fb822f0d12061406190f1030e377a567c73f147e1b6437e88630fc61db438c83091f8a2b2a51fcf010df21b6437e885f107a216441a85f50ce23f4c59c8acf20ae09944848a09227a26f64de8a3f13bd24268d68571253a149c4848da8959f0b2c37e885720561cfc1a9913d159e457c7a6855f282d3c062b891591e7127fe4f1834906820c3c9b489fe845f3efc30a8f0083ef08bc98081f70d052ce659c8abd1302296a277c7a109de4ef205acde3091e40f405a494f84c21cd42138491011602a4173893f1fb6253a8afc6df0dfa215c81589f522be5792567cacf2b5a457e2f58e2ea2bb28349b489e4a2b336ac36595d0a27f3e0c6cb90b29c83098465644b984ca24fa226c48f0972426a065c5eb0ad610745ae84331bf641bc913809b04be00cc0658c9711d61132030c575091e10cc0308173070600b472085f8a26f096406e50df8aca437a5aec0a9073a38724eec2c10d5d144634794a685c34efc170934e813b15ac04e44cd96ba158c89b43998866123c28883991b42558c0df89dc883b098492284cd0839027679c809b224e4ef4132896b013a325a4edd13f0ab6157c4ed513f961e158c4ec51378ab627b2894c48f224f4ef493d868f27d938be89a88590f9a0d54a7695a4941f0984a53869b19591cee507873b1c5d226e44d95a4a22f09843d144ef8d1e1f544418f828263146c2778311026203727f3c66314e516a62d48fe726c12c26128947a824f049c58451118d1e56ea4a5c5eb129528fe3488a3ea21f094480c4fefaace56ea7e2d13510be3e5e3a293b49c7b177c9b64a3f8c9a28fa671c56d1fdd18869978ce28be3007471e40cb8036032a2f7c6672c3d08a62f78228892317c47cb41c989220722294c6210a510ea67e283a8831f0d140c74bdb8ae636ca0bac17502ed07368d681cc931f15e44c7479b86821e6a00fc579003d032e0658bdaa2131c7496e412b8e3604aa1a8caf306a115062a0841ca20b036c8c24d078dc6341a021c1a70085253e078894ea2073b142d150fb805e242a002c261249a52cc64b8004a1f32b243a38ad89807300c0a58fa095e702340488552952f248c57942e18d1e445a114c2e1045104ce099815089ff2a2427f8a96a1e710cc9de856b022a214423980d9113917de13085f690a7214c81a50ed8de62512873c15502a606d409b4f3988664ef4428963f08ce43da0fecf3903f9027e04f80a5192e14da86bce7f21ad438615282cea1b71c8c0d181dd0e5d435e94e932f0b863f8c17750a98c924aba84ec5670aa13cbe529856114993ca67978f28a1274cbc46480729a03340418b508fa04a3c2427550698692403a830c0511c39229e2f588a69e5f0b14797505f868e09dca2693ea98c31a2c630505785b20cfca5981749c2f0b6c70b504b8412083c174896c8f970d043e546dba65a1b6c89e50458dae21ba797c2c115d519a63348f2ea08308040f85023845e34acad8501fa2b2308a80bc6cb0d01404e8708072a023311c52181cb17bd3426684855f0aca2a62806cfd325f644f2799c46d1e6531861608c609b0719248f74a3b9b0628ea761c6591d853ffe7ff8a15068a2dfa805c0c70901212e345884aa00f2434838477d85de15e436786c90d9a0b74789877d014e10cc0ea4c139826306c86a8c209fc71b3448783a70c110d5e7f18357033d400636b8bbe9fff0d241a08a049fcf177492d45379e32023c18b8537006539062ee8f1a993311cc4284c0f9c82112229fc53f2026121c60747a1a9ca1e8480d440b8822102c84d46db8db61b7c64c4b7396f215845b94893912630ee61d855d183d3f4e345868915cd3f3e5e1834716093ef67de8aeb1f7a3f3a6dad4e728e21f6c34787cd1b6a54c27d8c56d2575165e2cb843310a1212e1a3884a99b711142e4922484fb159c13e4cd58d161a2458e4cd39fce3f4a1eeccdb07ba334c1f28fb087bb0fac1ee8cd49f6b265444e4cd99f6a3ffc66c4fb59f62334c1f18fb49fff0fa41ed8cd49ffb17ac83792df0d0d32461d38c909ff3078c76e4ff1a222113a7d9cfc31f660f6c7dc4fefa66e3fae4b585509fd30e3c21884792c293f9e1a1834716fd3f760b5856d093610dc2aa4fdb81b6415a24bc497246d3f4e56d834115d53bfe308860f1dfd170e2f885c31f2d341637287271a0a21f267eccfd07c63fb22fec5df0bf93f3e1a489e09d9f3b14a494e479d9e306c2af8a2a9413391c5044fcb8a3609f62c8827c80c7149c0314f1b8d0e) (ReplayFast.packedGroup 6 0x475c747423f9d2e08fc27f8a950dda3eda11fcdc902663d5c5448a5d0bc61bcc6e48a950db2231c6278a791b6a29b44458a8d0aba4b54525894f022a3a0c1058431128903de74d8e9d199e326c07b8d46847b559c9f040f7a3de49f4957953103da01a402a85e5261203dc749823d227208fc2cf8e94847f49f48f785e529f20fd40aa423d86e600cca5890771e1e459207bd5311d3a4abc8f7935b1d36330cab38e7b047e08f464d80f71d09330e74d8cc3193603dc6a3c6a31d09330e1f286a31d0a3a5489c84451cf6351c6614ccfa3de415474a4cbd8eea1fac262845b199e31b2654c53527c5091616282c115bd090e1218cbd048a3b2a4eac2c513a925f64be8a4f058629f24bec2c512f9091e15f905e8487090c1238ca89e9329e487f8a929e07006c7ac4f0186720a94656428794f20a1c5254ecf88ce1a72761cef108b63be275dd25f229a0a3275bc6670e213a7e16282c314a939167af8eb69c870e2c5d3446b88d6168207dc28f01f60a42717c4fd2555186637086189bf315cc1d195aa9b7336e47a843d3a2ca567c1e996149bbf179479c4bf197e21c9a6ecc68b14b137162b5843302e536a6028923e99f333e48024d7580aa00ca68cc68f19d717949de4cc58d16194c3488cc499c319b41e04cdb8d163316982941491f3160c47c4c7191e20b0c5c048f98b6223e476b47658d221d92144c1eb051131962bf8bfa98070e541d38906824f15fc09381591fa92df65be8a9b0aba2aaa5bec55b28a52ce632080d307060a848fc8df0964313d42808a8a8d7b474c35e8c70960f1a241d84acf8bba1a0a565d47f0e5129ae2169614913b164c215889c88ef0324216847721ed28fe1ce80a71c391b9e36a86890dcd12ee25d891894334ca475749f58d123b0a488c9111cf907ee70e81fb1e92426a373c6e70d2227d2008c0510021280e83b8c65089d27fe88d8db093eb160c8b34973a4f64ef404d9563132a06fc4b949e98866426c70e8f1b003a00424e8c383138123c69f288f089ff13fc27c850515152706219909b08ea2144365956324f606fca7e4993992e1a0a4b1c25f0e7d1db6054839d05f50e4e2ba8491072610c4142844e8b9715c46758e0701b91396218838f2c2911462bc876c80ff02744c98ae500fd076e85581da80ff01fc4c98dd901390e1e2bc80a708a101fe4c98019070e13cc04e85790df217d40ee89c108f211f401286792882436c66d819d00fe10ec670814f021606ec18b896289bb15e40538e9e870f02741c38ae513250e1e4c9809d1bb2172c4c9809d03ba0b2c2d3857902f61be42fa8019138211e423e80250cf2195c7d38f691d7603aca20819d19b601fc7898387029e0bbc92784e509b927062e58993013a077437c85f5288227042188fe920e2009433c804b1bed270604e89930b96077400c85d5288227042bc85f51e26067417781bf08da3ccc818910b0755172e4c9809d13a2172c82449d1932614c432b85f50df219e401285270032146c04e81dd13a251047898f0305dd279683886810d0e02844b940538866014a4f1cfdd0b850e1e6708fdf027e0e1c1c28e4321ca37e24e8d61520ee300a4e0c4330b26165483880a101ba4604365831702d2558a4decc990d01264e04e86f919e50e5e1cb89b89213059c78c48f19776156c5de43dd89161b2c1ee48af829226e23b6d4410e7612e239fc56d06a352541a8447b88f6432a0fdc0db085a1b6c0fd473b82ce067236dc42d08ce5852276c66f1eb90c664628318897321c4341826500650f762bc8433277a32d40b58a4909d90d6e0e2835b0556574a1e8c7a30bf50eae25c892686231b644d141f78d1a4102093c1591a31027632b809c824b0b6450740c3840240fa04ec6f903ee030c16c8a0f0bd617d489a885910ae40ac04e90572ace0c4439787230ab21cfc1d58f83216604943479487160e1cec3448126875744d442d86d9201a1cec95c8a1886231be40fb85f501860b64507809d20ae098cab3913510ae40ac42c88350bd6477c1e88f8321661a3c2bd9227040e0c4421684791382037204ec5eb23be1be42b58433224e428c8378a490d8e123c397809d121a09aa0fbc0c30bd61be489a885910ae205c81583ab03ee1cbc39191eb0ab21db44ff89931b8a45741a28b77090e0b820fbc3ab226a215c81580c30bd61be42fa81f713c60f741a483411f0642cc457868f1fde521a1eec1f70756030c2f586f90bea0d546d5868f2b76559ca4394a913220d142c28a0c83ef0eac89a885720561b6406185eb0df217d436d8e2f03ee3e0c85983dd2b7d07de5bb8a6b03ee27d236dc3ab226a216437c80c30bd617d44848c6b06aa36ac1eec1c70d1e15ec91395bb2ace523410343ab818617ac47893bc83ef1a242af913a81871be40fb83ab0e5e1c8c06182d9248a09847208fdb23621a14152844122e9030e37c83ab0e5e1c8c2ac90a30db21bf442b902b0db60f744ff868901850f761d586f90e5e428c39185590db61b6437e885720560f744de46db93c61db21d5c1f70db21bf442b902b0756253c88b81ff0d12410a1d5c6d90dfa215c81583ab07ba0d241a08dd114050f76af28dd1068a2df21d5c3dd03ee1b6c37c83530ae2169caf986d90dfa215c81585f50ce226f48598f83075656fa4dec6d922be0d5434486911c8a44f21eec1f70db6)) (q (ReplayFast.packedGroup 6 0x18f483b922689bf1a2433186a9058a2eb2264c6cf2159124e74f84c8874b124c365959b074a12e226cccab1db5132654182c115cd0d9e9ce82fd06cd084e109820b006500060008070898f160c645430b94f222244e143018da207bc088895285630ac418586310c4e0c0451641e580be022422a91148083079402082352b89113699084ea833f23940cf43b1999a14f4649427798862d8c10f8ab0825b058c07bc62f18e90186030812d13e609dc24580f684ef018409689f307ba03de13b8b3a80c310cc2f2807300c200ec304948101ee122c38a4061967601844f98277066f122c1ee406196760e8c5a986d7086601cc030860f16d24f9c566868b076104b65b6806116d210cc096817b09b2113426f956324f6131c2bd8383099236c48968b6f0bd6489c4b986f30a2a0cdc9e74515923e37ec6e2801b12b5137e34486d5025a20e441b886f14360d14566841d165513268ea868716da17ac5b789ff1dad131eab1927b037e15ec219891f1a3600ec84d8e1d16da03cc06e906f1c922dba226c48f092a2d4c5ad858309ea07f68398e7c80c310cc2b5891f03fa17ac04d806103da11342a786c70d9e12744b5837720c111360fe843300c207fc2f5809b04a2489c347906f123e165428a8c97200e21ec04980a30f762b341a5907c83fb05ec19686cb0bca49ec0fe8b6c865b15ac8798f3883fb1a2436a84d9111651cc096857b22ce0d2459d412d8aca158c26484c716a62da45b18b490866123c4458e0724f62d6c2bd812d16de0edc5b7861710a217945b6412d8ac62da42648b630aca2d4c247927b0b2a10cc48f922720de325c486900700c211340518ffc80c305ec2f5891f025a1c642b284c9098e2d4c5b18b49250610cc24793bd24f62db4837868f0b2a145432c85cb121a401c43d844d014620d4030412d865a07f45b686d50d122cec1a4871f0faa21bc3a2894f165629a426f865b16c604b40ac9500865b2b342f6868b069617ac59d832d16da1b542e8903f04a21a0c347884b0cb629a2196c17b03fa15c423b8acd06962cec161872505962d8c2af832d05b20bbc16c8b630abe3c3c5a48a690cca17ac0ff8215041a3b8c5ad85850772315c76285a487731a2c1a583b90b7353b481f432d85962b3459d82c30d1617ac48f8b2b0b860d4c19688c918aa422c16e8c9516b516be35f910f0f4509de59585af04ee2b32245c56d0866122c65a8a490d9616e44f247258e4a2cac13484330e2a0cb2392c5e50e4a159c48f877d1f8e026c01d8265074e2a5a3bec2d90bca1c9448f85951e62152c0b88dbf24fa26f431188e68e4b2cec13b8b2b05b233742ca8cb4865b17949418b530e4a13242b28b63065a27ca392c6d70d160c9c134891f0efa29a459d898b13e51c568ea910525bd17b61608a68898f13245b185650ac62d4c6338b6887730d2c66d4073873601cc2f28f0f10a2475493e80c908ea1b6c225805119390c3624286e10ac2160c27a8e7d122251dc43d887d11022004404882f12de131c2d9804710ca0ee418645af8b5e17b45b645af8ada1c8c26f872e865b09dc59d42d384a221ca13bca6906864fac3ed87d90f761f3481585af203209dc19682d30d762db40ab82ef0e52385c10a857b19c516be53493eb0fb240ac3ed87cd0b5e055c69086bb0ceb1c9c6cb872884ef1744346834304ee0afc534460f83fa17b44f945ef8bca44341308e83092224fc17382b31c8107f659d82111b5e2d4c2b281fd253e2caa0fec2111b5e2d4c53482c5123e451463487db16de20042f18f0f279a17bc7418b4907060e54846890f16b607f477145ed84220e5a2e8c20114d114562bd859128e61c92264c55b09922da226fc4d916761a24534865b058a1aa4422902b111651cc39344d98d1e1a4487a8b6e899315742af8b5313e60fd6a3583f50af2320c29394ad03ba56ac0ce86cb087e06fc4f243f58af21114ad543738a460892170c4df09b207ba11fc85910ae205c81582e083f71bbc38a40638c4a4b8a003c23f000e19dc33c8649152a44d4430882f00c62a3c86b860101ee2a34936879d0a062a2c28a8a8881ef10cc01d83dd290207ea031c23f152a018c27980070c921c0443187e30bc603dc52e86f514f20dcca738a6d29220b7c13081150da24a04a59917a81ef08fc54a86d900c613cc00386490e02215c8158a7906e63e0c6da868f221a29b2003c23f152a3a6c00384f3082a181c07b4007847e2a5474d8e9700c6001c5478503082a2c8c544423f847e3a6c1fa8a8f0992270c2e88e9720da1c5437785ed1642275c54445d18ac613cc29089331515132611f84c9151213fe2968a330d8e1c52264c3f5151e08fc74d84c91d2e1c543778b208993158427985211516160c37184850b6620b44148809205613242638e7d0242183c6548a9300164c4a11fc23f07eb14cc031423f847e2a4454783730d120fd44dc89c287eb29e46279068847f08fc333864907e90dce1b98a7887eb29e454986e10d223a7414394710ba21cd453643738596292c1618e84847f199c3248a930d22084414340079526018c5478e97152a13f42818a8b1512001c74d867521ae180494840078c924d6c00390a91a5603dc8f78e7b23560fd2031c063047e0dca1fac6131d250dce1b9867718f63a6a1b9ca931d2e372454586911d3a4b8c74984bf1d32) (q (ReplayFast.packedGroup 6 0xf4225dd13518d6216443181c70f9a1f8c06a835f056a055c86c83a0851f14dca7f935b1b963cbc38e83d1051e0f7425d90cf0fb61f343d0416982d21274ab14537851e15641e8930f1cfe156c0e685af0ade19042b085371725190673f8537174115be2d783d10ab24c3c2ad81cd0ade19042b0853714e119061e88559261e156c0e6856f0b5e14dc537463d864a3e3a2b7c5af07a21564987855b039a1c6432d863d058a15ba31ec3d116e614de05594a3072e0f4c10782090d1e14da2d7c3d10ab24c3c2ad8e7f0b7a35342d785bf965e158459a45bd94be158453145af87a21c64162865b0adf02ac1cb8e1d03fe0e0c6c7455b8156528c37887b305ae0c8410483771f1e10bca4045238bf617e40ff8b3886af0a4414580a512c50a3e5c088f1051e0f4473f8d1701561c6438e842704c245d40ff82b506be1f6c3ec883520561e8c2fd8e7f1a2e196c5be428f8ab20f445c087231cfe345c05588f10e321c745be828f0ac2156c162865b219e31a43ef8c190e8a1aa4347839706ae56ea147c8f117020f445be85590e4639fc68b80ab072e0b1432d8c6906ae30ec888828e86af096c1ab92e11e6a1c247a6428f97020f4473f8d1701560a3c1d081ff2aa630ec2f594f7056a0f4473f8d1716fa47e432d8df10706321a287c807171d12ee569856115ad0f4e372871d0e4e21ec3e6888c87a33d3c9ad8be5144e1c745f490cf077b1f64815913e86531bc41da8f0f0bc60e9c60186d112da111c691426f8dda1c3a119d38112d507c62bc9333119a153a061d4910b7d02d6061823317524a7c05a40c398961a245f080c3148a07c461285650dae0d24a918aba83e309bc62586d503e109be71580b483e3312c1198ba9016a07c43448be1018629141a4841d1886157c96b908b186d07c61198ba9016a2f840618a45069231240e5841d18860d843ec87e1205620bc13783bd24d902d60618a4503e21594612855f188608cc5d489bb016909c62b795aa83e32c7c0f88c4b17c22aec15f80c3148a0d24165868b04e207fc6d78c2506371b5c826427183e2312c5f08abb057e26ec96a86d718a2398461241f1818629142fa86d503e1030e0618cf284b30c4c16c81672a063c3487d40c384662ea416c80c325422f8455d80c3163e1a2c12c8251202607fc123425984662ea406182d913760cfc0b388e70cee0e6c68684312125030e6258abb17c2562434480c304b22c7c10093eb048e1f6c3ec8251106a40ac1e8425984662ea416c857313760c4c055950304b219041d094b304120a9431e4259846609845d440c384662ea46258abb17c226ec18d924319da310c128826502ce058c1388c250aba030c58f831304b218f2061c689058a1b541a380c284e315cc4dd84bb0a1e30dc2c28c4b2092148c6cd85bd181632341e9866f19f2052c7d5426f986e16145654233957609bc0ff8233163e08048098c4a846709bc0ff8233072e2912119cabb17c20d04867823318961b540bd826f03fe0c9c3ed8271184a4d44344954f1886123c6e242718fb608cc86f8c4a846709c41198b1e84e309bc0ff8abb17c20d043b482010fb61f6462587cd205636bc612959904e2362c19481590d76310c68c872684df16bc13749658afe056481945af95762f841a090cf0fb61f6441a87cd205608cc62595890d1216bc2fd423399f608cc33b426f963e2f8455d82bf0ed21f6c3dd87d920560d044dd82cb10861a2c128827f012625942f2953123aa1a3c8a993971f0609bca3f876116dd25965f08abb0ed21f6c3dd884304a21a2c3ef8745106a312cac486310bf61a3c567494f98aa56da4a2c17111cd07c655d82c10d160d2c6259589040207c42ee83b8927f390492382b3058d24ce54e90eb1521247e07390f09223477c64b48e59ef23dc425f8f76914f42ec0a282f090cb0b6416b882986a63f0c4148cd690a30b64656483985b23c02416c71b15f640b20fec58303f920a61f18fb8901332cc788479d99aa459a1d2c3a523851df629081fa896b132425a47258e5a409a35fc6ed278d1ade34594148d574abc8f78055041a2e14771463d921a3842319d5672a61189e2c280048b7f1794741841d04c2493408a8ee9127e0b9c8a992812966283c812894a8a2b1bb433941338a4204ca26fc6ed1d6d015e9b2912e800b2eb4545800518d22fd2002cbad000a137c59f4005800a2e0c1a085150d1e3e0c44187e3219e2a2a002c005248a015a002c51509be015c4b2947d056617ac16c800489bf2a2c26f862717e61a2428a868f0cb60b143548847108a20d481587270d6e16fc2fd44df8c4e137a02bc05715dd18c6346865b2829015e3138bf30d1a14543478a8b175a196c02b94148c4f14543478627151639fc577940d134e2fda313ce7f15de2a2c1608b3f0a2a1a3c34586e50d55015e02b884e8c2f198c63045edab76559c45345158bda2eb428a8aef068e2a2c15f86170bd617445f9868d04021e7c123461795162eb459f815d17ed183e3ee885b2b1517b65d68a8b0dea17b45fb84df21ae1b6445381ff04320f222f6c2d70dea17ac3688321206d17463198ecc8a2b17acadd92272ace41dca7c910117ee2eb4324913510b21f3428a8b3f2b76529c128901b1705145637c96050422137e5fb8a8b17e619740128679226a217c3a284df0d1e1a445fa85eb0dea) (ReplayFast.packedGroup 6 0x3bcc0c58ef483df36ec0da81bb03de39ea0c5cef71962062c6dd8039012a10ec21c8d571dde0fa4223817b0306060473d8e351ca5062e77b8dbb196200e42d38479087610e4acd8d571dde0fa42528071088e4c343a687510306062c34587e710222eac1c6850d0586195c8b647319b7600e423084631de63bc41f184bf08ff571c03842059dea11fc26a41a98352081223fcdbb007e111a22ec1391c1510162688ef9238e0c0e6dd84bd09ae573c705417f880a3bd208dcdbb030600fc70581050352025c0bf876f0236322410287570b4e13d43f28fd908fe413c77840979b7604140c1803f239654b2021cdbb084210e421d815f1dde355c3ad875d0eb2020c07187790f32010c729830302824ac470584bd2a59010e6dd84f3020e344c02190151a22025a181cdbb08ba06fc2a58303097a134c2ced52d1c151176778805f1b76025477c8ec3035619bc8ab941f0526382c0dd8958854b36ec0be81071dee46cc398415f9b7610ec6448d56801b02544ac800d1dc20a94776400d9b76041c0d3878502be14e404a89590ece3bf407581d11dda0aac2ce8ef7001a3bc41bc83fb0d0617ac8ff400d834e021402f845d001916762d384391dde36ec08384610e1e46cc2d6876b1df21fac2ce9085097a3bc422e937c8ecf0acc776473188723bba387c1c709e6054235dcde9281e46ca337c4bf098a025c77b45bf828e32c22d7c6c90e4900f601e84088a1f10e477a44d5a0aa32c2267c7950ecd111e6f780e12391100614980dc82073bc40738f5302063cda1e9ccb100ea37bc75f8ca72232355a1b4c7e508510a9e2228d5684db12f426083cf08de3be20fac3e32b8e37ba0f7cea91ca505fe3ad817e81fb100426a84cf10f103cea9f857d0851025604a8ef4812f0504705409581be03fc07980f91dc2355c6588037012e3bf404a81f500e240d476082211c4a332c07e88fb268503f604b8efd01fe3b8407c8cb101e6355c04a90351c4a00dc06f80710442332c07e8e7b03de0f6413680630c4a25ec77c84bd09ae353c1b48e0b1de6115c2128dbb0ffa1de4a0f426d84423bdc1ec8d7f09a23bbc03183eb1df508861f483ed07c63bbc77d82a71de107be0d581a903de3be47058ef707d20f8c777953d1de102563a687590e961e0407c8cb101fa39ec0798d5701fe3b840638dbb03061cc470080951d8209a476f92df03da3bb419389f92336394a0f7c1ab03523be47768e0b09a60882081c2211dd9025e07c8cb101e6355c01b80df020607bc9a1807103de3bc422e826d1df203fc770829901f232c402c80f31aae020c07e8e7b01be1d2c04b87f9034e394a0f7c1ef1dee09b477c85bb09a22652136c0ff1dc20a6407c8cb100b203cc6ab8037010603f473d80df08be06ac8ab87f90eb21e4c6ce8dbb0306380415f81ce83df040c77780ff1dc20a6407c8cb100b203cc6ab8037010603f473d80df07d210243a581ef1df2117c0d587f883df037c07c80f31aae03f473d81031dde32c401b83e908121d343ac809723e6394a04bc74d0eb21d2c07f8ee1053203e4658805901e6355c01b808301fa39ec06f81ef0ff23bb40d48e0b0216025a04cc3351dbd025e04c809704da05ec9758ede83df031406380c108b23bcc2a5890d210d040e08180f901fa0552081c1031de2117407f8ee1053203e4658805901e6355c04180fd1cf6037c0f783d322ae1d640bf43d381fa39ec0d58ef90b7626520f7c0fd1cf607bc0d581a91df20b862698e0a83df040c778845d01fe3b8414c80f9196201640798d570106037c8ab875901e6355c07e8e7b02ff32246dd410381fe3b8414c80f9196203cc6ab8037010603f473d80df019203041f983712aee420c25e817f1afe135c2678ef91c16117c0d58d9d04363b2408181ef1ae905feabb83f301920dc484180ff1dc20a6407c8cb101e6355c01b808301fa39ec0bf92131c160b8422c84391de50b860d484bd06e2037c0608d9d04363b2408182e11ae905fe07c8cb101fa39ec77b84bd01fe3b8414c805901e6355c04180df018a3be42d6845f035643c4411817b02fe14e48478e5287a3111c9fc43bd8daa1a24434437785960c9479a428f8b5e0a3c13483d10e3a0ddc1ee88f10dca0ef468b8c710ab60d7c9cb88930fb61a3c2f58b7d0f762c2434143bd8b5e0f44147826906ee0f7437288f1235a1c742f290490e5e31c42ad92b3272e224c3478667076a21c4a9885d11e4a0e9c87643778b5e0ddc1de85af051e1c74478850f1a2e1b945be82bf2a6a088c9cb43bd8b5e0bcc1a983bd11e2143c1e994e502ae16bc47886e50bea0a3c13483d10ab21c745be82bf04020b2c9cb8ecb0d1e18bc79943d391e20a3c3e687db27d62df21dec5af06ef0ddc219871d07a61a3c28c86850af6094485991432b490dde2d7828f16e60ddc1de93ea8b7b42e43d045af851e09a41e8935b1a3a0f742df82c30b7a0b2c2d78d4d04021aec33784331ffa0d4c76545af87a215649ad9207051e09a468e83dd209233cc4f185af0e12246a35dc28f0b7e0b0c38c8ded0c9650b22dfd35b0b7d19be9ad8b510ac22d9a320c7e3219d16be29b92ae8adf1da493789808653199c194455b8dd21a449cb453788661c521bbca710ac229ba0f8c0ab1c3a05a421993bd22ee1a1436586cd0d8a096cab181f106ee0a42147c28f19e6)))) (q (q (ReplayFast.packedGroup 6 0x13a046c0011de606ecaa481ee802b02c46dd80631dde011c0008ef30122382c00a8cb1011a023c04c8ef1268611fa04cc293012a118c26b90ef005647d4776408f838e0552046cdbb00c63bbc02380011de6003422b83d900e21d2c3a887eb1022477477883fb1dee16b4960401580023bcc0318eef06da00346dd801507b20ffc2098ef1231a3bda00ac0911c16025c770829300c63bbc006857b000236ec00a81071ca602340dd809910ba05e49108ef1299200141ed80be802b024470580971dc2416c76080b70162018c777800d035600047798dbb012a023c76f829d03ce3bb477e8015233a09cc3cc808d0116169cad181d0811f024470580971dc20a4c0318eef001a36ec0478eed0382217477880bb0d7602fe0a08ef6817736ec0bd81832baa355a04bc095052a0a647768edf1dfa023c8ce409180c63bbc6dd800d2a5a01bc65880971aae012c6dd810500023bcc22b83d907fe062c778406fa0fe1d443bc879701620a4c6dd80631dde011c00681ab012a01a4038806f26860f6423184810b4e02ec0e94063838e018c82a814c80c702441ec806300023bcc00684570356022482a8cb100b2039c05f8e53011a06ec0798efb02363bdc070810f1de214e41b78f0902f2026448f81e50afa444c1e1860d0cee1c1c8244099811a025414980dd08ce3bf414e80991dd9046e073805900023bcc00684570356022404a85ad0e62100448f410f81c23bc482a80bf1ca6071c08780011de6415465880e700b2003422b81ab0845043e08581bb011a025414980dd08ce3bf414c829d1dc23bb476f833525d60a0c89240f387da0f9477b8ef101c3135cabb40bf9962039c6dd805900c60004779800d08ae06ac044853d1eca36f43bd8781017e1e4c14981cf01770ae48fc8ee08123018c05d8ef702be394c04680e1037602440008ef3001a115c0d58dbb012a016401c80e700e21d2c3a887eb0fca043c3cc829303a203742318ef106de03ca070c00d1b76382c08d8cb10072039c038874b0eea32f4070411b82be0004779811b054d057e05d8ef7001a00047798dbb020e14f47548dbd19621e143bc81411c1631b4070d52d1de212f4abb40bb80c600340d58dbb0b5a135401c8409224638c2031cdbb03060a9a006c1c700023bcc6dd8ef9001a3bdc070845508b23bc477a8efd00c602ec658803908121d2c3ba815f1dde0fcc90983711c1609b4a96415f838e3be400680011de6038422a8ef108b23bf40318ef71b7602ec658803908121d343f384a506da0e2205dcef9001a000477980e108aa3bc477a83ff2662070c27090ef005e4d6c09b40639dee0f6405d8eef07ce3bec03184e102a1040e3f4877281c754cc77740e181c23bb201ec05907d2039c86e803c81c300340e381551b76003477b80e11dde129477c809501c63bf463c88d31aae02346e181071ca5038e6dd80e11dde011c77c81c5012a3bd423288db1dbe071c14e80e3119e02340458e530336367c6ab88851e39038e0008ef31dbe3bbc77080e3220e3b0495387b70ffe19ea071cee10d463bea070cef509aa3be40e280951dea119446d8edf001a3bdc0008ef3011236ec07380e107c608847788efd2aee54f414e84bd29aa382a070cdbb1dea11146ab8183040902ee9098150801b3bd477c800d012a1194257404f8d263bf2021c0e301ce3a1c6ab400d801a3bc40008ef31b760f640bf8043097a134ca9f804f1c15010e0008ef3001a3bc422a8eef1dea104c2088cb102063bea006c095001a3bd201fc9050b35003623785bb07f61202000c00d1dea00041fd80bb2b6a3be2000c03f1aae000473d8dbb03063bd42878eef008e0034021836b196102ee0008e7b1dea00340d683030eee1d640af4091828232c2027d0812a590006048800d028e013c25e80930106143c777800d1b76025465880e1054a0604729800108d20de426884d708323be47058293060604140d8907f0fde1d4422f87a71dfa33bc77d4001996212f42878eef001a36ec778934300021d2c3f5877523ba02ec761941f05c10a9665880e11b76143c7778047054a0dae9a18446854b013c6dd850f1dde011c202800c809f143c0068147009e0f6483b9342809f00342878dbb009e394c0c0814719623bbc0238446809f020c0068dbb027a382c082804f1df206c477a8935052606b47788ec3098a14343f741ad801a108483b85bf0719062e63684c50efe1fd48ee40919aae00fe21d8ef4801b3bd4006843b1aad003677b8dbb012600fc0488e7b01c6060c2a58ef51df2003472984391dde12947068e0b21ca169c443400d812239ec2a58ef91b76060c77a8ef70e1e070c006876f054900363cb800c812310840c58ef71b7602541b583790b6e3bbc2528ef507fe414482981ad027212f470580911ca6373c8db8d10812317ac04881b3126a1d5c4c9826329791d5e6a79077012200b400d81111ed916de04a962c86d70dac2878eee86d73bc477b81391c160f6c778836b1b76129401f84c30eae4df405d85b68eaf129401f87ec8a9736ec01f8ef701c606ac0c185ad23b506b66dd8ef7012a10e477784a508d241dc0d68ef90902169c2e495c31cf5062e65880e1031506b629c8dbb09c2152c7058e53035a34522dfc3fb20ee0c0c3bb87590b7e057c73d45bf8876355c286c0e10b7d0e361fd83ff0317) (ReplayFast.packedGroup 6 0x581c600426d86824a1c6008a91058a526c2de8c64847f31a4548422786924502111c159008508863589396840b05648508d8a83f71a3c39541f58d121a4484b41ef8dd21a4450c41e785963d6a0e9c5eb0cce046c37685d12a6218fc19990ed1b49074637e885910be1eec3a281cf9086088c7574009874615d400441bb88f217520d6c4331ffa15ac87a82151e26187431189450aa9062e9f583471ac21f6a0aec2fd14f1010e5bc935b00862e840c58ba502ba29c20c5c04300c62e82021d35b14e206b473f8ad70d1629c415f83910316010c294831b0089062e021828f142e0e64aef404383a62b5c3458a71058207440e781bb008a1b5c147818b0722010c66d41e58cce533a0e9ce7f031507465c3866514e1073e0ff90d70315071619282f0837730b40c5d35b14e206b45388ba1281a05760c581bb17422c9c5bc8689058a196c0ae868f03831aa4a44884482bb05742f5892f0d061a04ab3910106f218f20aec391037605745d041bb8cce533c56b839105961a2c5bc82bf06a631547a6904d0cca47bc147839f170d06b65bc8b27174a06b45d08e7f15ae183c9f541ad80fe2e920aecb2716f20b140d6815d174906d63a19324835b1bb40d681b1864a12d20d6cb79058a1a2436a804e8317196c5938ba3043e177c30c4183864a41b20c0c6910c9e4ee20bfc39f1b0505f647c87190ec9057e32c86890d2238f441386a6829b0b14adb41478cda57e208ec66704dd046ea798604821f33f47f941078bce1822079c5950aa5039e7098cc681cb3cdc7c940e3816a2aa41db8a9481c3279c54940bf85220a2c054825d006502ee16e88c91fc502e62f5879e80c301845b140b7992e529a059c51303f502c69a49078815f1534812409981ca1c0204bc487047d02562478169225240f418b409188fa432a038c21f000101160388044811b1a24a9280758fb6433a037c68f272d017e8118000808b2d3402f804515fe01d460e82112ad201ba03ac28f177a2a6c16286890daa56dc5c890a5064a017a038d40d00bd01be54d8c1f0ca65374322405f80be30746108063a6b601fa02fc0451cfe2bfa022cbbd0d162a6c15f804518421b4c1a3804f851e4132022c28f064a00e2021c223207d00e616182690596314c96a402b868e0afc9cb402189b655c200acfaf2009003678b86131fd90006006801500023bbc1f98ef4800300341ec8dbb004232c401c80151dea0ff4000874d1bde01d41e98d5724023afa000cdbb00563bdc252802119620004779836d001a00e41ec8e228057003400a83fb1de9003677a8095002a118c006831d1cf5008677a800d1cf6051c82a800d1cf6117477b8eef002a0ffc6dd84a5008e04140068e7b023a1dac3ba954520ca3be200acef50042003473d801500023bcc778836f1b7604e4658813d00723bdc0fa83e31aae02cc22287e701c500860068e7b002a04f401084bd0056006c86190e6805712f40068e7b002a06d48618137004e30c2010c00d1cf604e400acef1001a39ec70580150042130c0a38ef6804300047798ef106de115402180011de63bc470580212a7e0f641b78455002a36ec082805f01120254ae58d1105e6394c77691791d82011421287fd0e72079c8968ede80430004779836f08aa10f200ace0b1de200047798dbb196200e4010802b002a54fa015cdbb1c1604140008ef31de20dbc22a83d91dea00ac77c8c6d00870fc43bb402b801a419473d40219c163bc425e84c509863be477b8ef5001a089c73d40158fe21fd483f8755015e507a006cef5001a06ac0008ef31b76018c7778047002a008401583d908260fec6588ef101ce01c43a781e48057008400a8063001a06ac0008ef31b7601bc778804303ca013c3bc802a80df01bc010404f802a36ec0318eef008e00340d580011de6010c0f291130e9e01c4a9f804f196101be04a8463017100ae9a181410cde1672010c01500023bcc0318eef06da003422b81ab011236ec77b84a5007a32c40108e53005614e403793310376023478481790c5602441ed8ef1209e3bdc0318eef00023bcc1b68dbb094a00340108e5300de022422b81ab002a00f465893310376023401585391e1205e4315809107ce3bec0e38c77244902460068ef70b5a000404a800507762f9c8668ef11b922fb4310802480df0004779808900c63bbc00684570356005401e8cb11b7612941b683d907fe0eec778402b80023bcc04480631dde003422b81ab002a3bdc01e8cb11b7612942d6806f101e02441ec802b0a11024677b8dbb00023bcc00680631dde0084729845706da4cc4046858f10421fec214408d837615ec00084bd097e493c778846321de0f541bd92a922aa2bd414b406f80023bcc0318eef001a115c1b683688043041c0be853d236637346de4015801a025400a84bd004232c4015804f2b263bc2027c66f001900ae1ff84131de212fc77b4021802a02c41498dbb00c63bbc02380011de6003422b806f00560f64038874b009e3bc47a984bf197a3bdc7058411012e023477d8ee12612008479b404f87b236ec04a83fb08c63bdcaa293091c16023406e402b80d2005425e80631dde000401583eb26863bec23183d50c4a489a015c06300d2005425e82931dde00340e38095009e3bc423190ef00560374046814c809f02c414980011de6115c7a9860d1d9e)) (q (ReplayFast.packedGroup 6 0xb86629904c81f703ec53142a9800e0b04a0d4297a14a4b8213dc21105d509be333950484d72a0452941fd88da07520d7c6d5200105f61928874807f00fc18583450ac606bc0be826f04d612f42d390e913820e0c5ee8bc10d1230320bec26f02fa06bc33586ed23be17ac18583450ac605ec19381fd0866032c87a809b1b4a27a434782510c860fcc73e8de710f6024c3dd83031fa62b9c249827a83fb05f40d7866b000617ac18583450ac6160c25e85a70b3607f40ac90d5259a207c40a868f0faa21c43418d2504a20aa419786b510d21a8434f8f6b23f240120fec66b07822f441a285630daa1a243758b32835f05f41a285630b061b8c25e81af03fa1bb414b86d50d12459c347940d0bd90a5e1858563047e13ec68341fd83fa50f2135cbdd0daa1a246318bd283fb00fc18583450ac6205c18190d5187d06be0be830b02f60c9c25e85a70ad610cc0d7832d0d9649ec6e28297132a418c23990f71bce1a141429350835f10cc2b585eb00061bb44b986cf091e09ac240916f1f6905f601f830b068a0b842b184bd0b4e02d42f5817d035e43d44b9868f091e2f8c0fe41af8b061b8c0d7417d807e0d1417080b50616158c0bd85830dc605f40d7d27f068a0b842b1881706064354620417da3be43d487480cb0d1e0b343ce403f86160d141708563097a183434894070dce05f443d8881047e1f344008817105e43540d7803f184643a4620403f864e00fc7028c16807f05ec2d3856b086643a419686cb24f6558c01f89951c6a11cc8608ea7177d0c2e18592b306163c3c1cd83d90bea0d1417084bd0b4e02d4348940710f621fc44087cd1002205c3a2882f21aa06bc4e091ef18261924558852b09661adc58a430b8ac6341c89788830fc60d1443d896509e613d427d8f91175e38a45d542e18ac6160c1708e2e835f0d142b1858309ea121418684ab035e16ca0bec4fb02f90c1e4ce85150e490c0e36a91a483eb07d46e84297886600fc93d428995be1a2c53d824505962eac33285e50606199c5e08289052e3b9c10f8b2f06423cea14bc5e515be1a2c53d824517561994181866717820a5c10a82cb1286441c7899607008a1abc422902b06160c1c1db8bb90ec2165c597936917750c2e2f28f43092e3d82183ccbf1b121c3465d430386222f0a152c6c7254505f6371858302f903ee52d81cb137d002e07d800a84b34d6c152402b8dca00aa01bc037088d009e013825885fb1d7c1e84133864604ca171c57108ed0a761a3829c83b74d6c0ed41c38aba47f2079c56701e500a601485f08043070c01040038d32000a170c4fd0b990b461d48da08573159c7e542a787b237da152c57311650a763459250852f01547834295a35a31fa04ac72d1b92267429990290bb6175c0aa906702a2006c0e18136800f02541928095000e07fc059823f14f24d6caa98a930dda29743448295036242bc392914914da2a3c14783410dd6305400281d38a423dda003c1d314960e5c00341d3812a1ecc52e86e514f20a541a382c325aa156c9cb855915261a3c37685eb0d061c8c91382f12ace1c2405e40b3812a0c941788095000e074c53c8295118e08541088a4b016624ac14b8649250e0a3c425868f10e10a5e463821501663c1214ac007012a1b5436b823f1512074e19282d0800f074c52e80070f6602520e9ca7913860a5454781cb012a1b9414b8a89053a00143778513091a074c185955d20d215ec3ee86b508990a764e18295151e29e47a58888852f29e44e18295151e072c2b186d71bea074e53c82f313860a5454781cb069202547a4868903a608fa14ac0950a661cb400381e3864a1ec2003c00703c60a1e344823e83c708443458a4a81670c9404a4007938602541438649052a0a5c544832514f2270c1a4809501661c5c0038005151e219c7fc81e3294a1b8c7a5856305c631748b3429594f202540e58295151d0a5e53c89c30aca1b5c6fa4295864a2672143ca791386025414381cb151e40a41928a5d133a1c9436386c90d8a1bb482e8a93042207bc5254287938607fc1438211047e1b5453c8349012a403c8b18a8f0ab24a92143ca7913860d24525828706ce1a3c34887db15261eec2f5879f10850576a7c927c812b2a5414a89c3012a0a5c89a885f0e8a216c5258a790da60574757868b14360604347855f152643d45464297812a292c14a8a79152a1b4c463935b00fe08fc6c190a918f60e8c0d6830725a907ae73f823e812b29e414a89c3069207ac5478e7f012a08fa14aca9514f207ac54782951cfe292c345834702ba37e454486d3118e435c0c0904d152615740d68a8c83d7169c67981ea852b4d6c7ab41eb951e2a5453c89c30396158c1a486d303d64d6c52e812b182a3a420f5ca7913860d246354095952a17d420a868916060254544855d0aca2a344e181eb091629b204ac5f5082a2a543448b030cf23d5c04a89c30abe4d2c5464095a26a215c8158859106a1a2446381eb14da0b7c2d48005012a2a349dd868f0d2221c454986f50bd63214b0141eb94f244d443187e3097605748a241d3aad2297437281d3042229e40ae94f11495074e37685e30cce231c347863f1ad607ac9a981d284e71f34887426f8396015a11fcbb326b6009460490af047d09b619090a4847f4d6c5c48035168a09b450f823f180e17ac2778bfb0bc2) (q (ReplayFast.packedGroup 6 0x4cc0cb819912a1065e20e8133032e06640214197810a021c6c587cd0fb60d04099819703331cb4afb4197a19e23420cac00d010a021c44b8d8b113105e60e590bd248104ce099817911f904ce099800d1162065c2b28985091e1c644af8083010e0b0c14e87b90f82447c4278195126e1504874843312ea0b44a3c89b2832f04cc4af800d11620d24041808702f223f4345829d0f7e1ef43c79241135a4d2c822898482f304cc4af800d11620d2420e8937032a1f3403a88dc8267257c00688b1133e157c099817911f904ce0418087053a04cc40a87b882f30034458895f010a267c2af8179248226b40408089010e065c4c292d70a4e54744cb8483040a4b3449b868f0749065e00688b112be02142af83490102022491d881f102a1f541de935b032a26cc2f7893682f30034458855f010a02243c48815247615144c284890722265c96b89ac801b0034044808503321ee440a81b3133e065c00681b3133e06643dc88150112021491d898525b205e2099c085011204cc3598544836706643dc911f001a257c0bc8085010e362c2458936833300340cc88fd01ca257a0ccc1b3001a05e44af80ab1cfe26cc0eb899f0332206440d88370e8a109c0ff88dd0d1237b4a1c85110309075e055808102d6427c06a83f91b32075c2159136836700340408089010624dc0ca87d3103a06644cf80ab086607c46b789fb07f106660bc800d010a022491d898525ae065e2a38996832b257c0c9c085010e362a099c3470106021c0994179801a05e49ad891c82f300344af89ad010e237405e899f02f223f415f93ff2a6a15ec2c189371bc2265a0bcc00d12be02f44cf82f3010a073449b81659f121f2a006d287001904ce3458d64817b02140448df322664da2006d0af0019005616c832a801b503400681650112020c0438353017a00544708f271ade0b0c9eb8f46802b059400680bd010a020c0438d8b0fa21ef4099829d002904ce2bd8085010e362c3ea88830fa620743e887bd011203944798df3225e23bca6488ec81cb020c043829c817b021404488e312422544481834322561f4c3ea881d110637cc859912f129a15eca648946801b0594042800d0af6503405e88e31242240c1a1912b228642ca05ed40d001a15ec0b280850106021c00a822d06e10056042808707122382006c00d281a0c941a980871e4500360cc8fe502ca19f46d2867f001a02f41d08015032603940998179030a3c2c8b2851d1d4104cea7c81851a9e3c2a072c1970e4619f433f87070e1204ca00ac00d002a066205ec00d033210ec00ac0831fca35ca006c67f02ca19f46d28199001a005405e80e522de05e4348818482f31bb475640e588c219fc33e8da511ae0394376863f0cd6402c0fc40e591ae19fc7f2867d277a05e495d86d10dde45941dd40bd802a06647f280831ae10056006867f02ca19f40cc8197032610ec39183a10b0202f40728e8902661c2435180148267064c0a893bd02f103963838e44817b19fc33e85811b4a16b409981950e0e1c2c3818535017a41dc0728184832b3b4c3848f9c826716b4290813306a63f0a006c1650cfa06641d0800d032e064c21d87231d7216b4801870b1f45003633e80831b22066400686ef010605941d0867f0cfa11840ca8d510366235c76e93bd02f2369a0cac4610cfe19f404185ad1b261474240916f018e4ef47cd400d810605941d0867d001a31340ca8d510b56160c4768d4b128d0656006867d01060654a898d76801b05941d0867d1b4a065c0c9843b0e463ae42d690030e0e1c0c80480bd030a45940064199875219f404280830332350421d8e6c83330ea40b28199071a0a84701438d871a10ec04280831a8a350c3518d32871b0214041838d087634b41e18d3f0b5a0f021e1c08501061c3469a438d82ca118421d8edd0cd60e320ccc3a90cfe059404280831a7a39c41e085811cae1a8c73783c31c9e066421f8da30e0e18ac7328e6b094a0efc1618940878702142d68e6b0e1a39721e0c16507410ea604280871b3210ec72a43a1810a020c0438951008623cc116cd8b0fa21ef414e41658112059404180ab215e021c6af85792a2635ba0b2c16501563664857822d229e0e82116c0ab0751059611690af02ca02ac1e086ef0de21bb41a99165078605e41dd43c1a15e05941e0925f07864aec46b8ed4878702ac04280831a6d0f060558579034202ac0d987708777020c6b98d6d1a4e13144c6857f131108b611681bf03720352116c165215e02ac235907507f240c495d8549005a1b442d080830112036c239846f0bd608b40c243a98106021c6ae422d9afa08b46ac41658156382405583a902ca3aec0448083086635ba1d4c56d03410e660428089010e25444cc8043008a3cac6c54391810a02246f9438d830a021404180871a620fe46d2867d1a5e351430a86111a720ff46a1438991be1b94a5d4371924224049ff88bc86df0d0480d8969219e21321abc56d06ae2d0439f436d85b224fa04cc4fd01310dae39791ea846b13644048235046e33020fbc5df0c9a07da1b4c3f723750a2eab38d5505150d9e24c8cc886670ccc7f98fe107be340a199c3331fae0f8c672433387b60fa4678432f89ea3e92191cc351c86310218dc23f0a0e0c6a18ed35b01390c6e97a823e8623189c5ff430d858a2842185c8130ee5) (ReplayFast.packedGroup 6 0x1d142f58adf21ae0a2453d941d03fe1adc8a5868f043205720d7ca7b007a2eacb03828f055a2efc32c8689035e0b5c12292ad215e377216bc2ad177e2cbc372803d1756196434482d7055a2efcb038045165e1b9401e8bab0cb21a244a18bbb0afe426434788710c790b5e15e90f485a31cb419284de855b199c376803d128647bc15082fd0d562cf2150c5e30c6618fa01ec2a1007a2f0a150ca7b0542435c1568bc10d22269c1088ade855b3c3c150cbbf007a0a82152cbbf054301fc5e1403d8a6a00f45e081838cd6060a01ecb2f00ce29ea006c00d00790a5e006891e85170034878421b801a086a13cc00d27b1080e10185e3042d09d6695828a84db11cca52424dab7602d2116ce7f0595081606282ed214a3ec486341f9841e0bc20f8cfdb241901ce218807283c741ec14b924283671cb429282a5115902564ce81b3220e14cc6e4872d0f62229c8bc8629012906c694481b0835b03e482a91790c15065e2bf858516a9064661f90d11871062ea0b940515c5061603b88c482f30c943924133864a3cf48908f9c82230c941834101843e0c9402f40fd86f20dfc32340e5860a596205ec08901f23e82044d17905e1021e23180fd06f902163728e32810357f41cf84b70c3d017616085b919b5009e02e8059049900369ad8087004e00340448085010221ec7c1868f221a22d2006c089001a021c01388590dbe1bf432781850cae020443d88f52372529a044c0bd068e062a043c8b9010b00340138859251d02060138859001a020489a8085010e02f400686d91ac6009c3ed80838d464512040c02710f62404859857b1f061a3c42c800d226a022404080831261020632485e524fa54c46c1811b1e4a0202044c02710b2003405e8901226a21ec7c187db112e0d2431b4081804e2164006902109e6020448c89290872473c28189252aa2010a041c65d1179009e00687cd010639fc01380630321009e041935b06da00340418e7f05b2009c507809d02f1020e01387bb017a00340418087053a4a3c45a4027804e039400686f906d5009e088802701ca205c3dd80bd010a02240418087020212a496c829d11de151c4764101820202f40408083010e0a7447a90d7041a08545764101863a0032013c111253a044413082d92966039403b92450102082485281330aee0b1c01382b302020c62099c11101ca082416c80771cfe1e2c9ad8132822303943e6800d0102065c73f8191022222f432e81ad0412083c46281ff0f9a064441a800d01020e4c03f85c712960e0c2fe8184835b003417782d700fd065e0cb87cd03221eec05e8083022223849a688bc832302f404280870321065e3dd80bd0106021c86b81ff02222384a6988bc82231f340884193885a1b6c3404133817a0034040807f11522bb492089a48223064c05e40e5801a02f40888857205603943e68085010e1b646c5892904c204ca088c0e5102e0214044923b032e04440d6899b00c600320d6c00d0df20204104820f214625ac397927b0866022404385c120e2388479641118112021440b923b0f9a02f404381111b164a744964111883a0e5c20b84330ad6558c0b9811105dd065e73f80e5902e02040428089032e179486b81ff03c648ec07288ef0ad633ac04d82ad25be0cdc0d68dde81cb1eec07280bc83c71eec05e8083010e23a41a38275057e232a0cbc7bb017a020c0cb81e311d24d3446541e3832e1eec05e8083010e0a740448085102e48ec3e680bd010e23bc6c588e1066e3acc44841978f7602f40418087053a23d20c8cd8b126105e60c290b711a904ce3938dd10d1e56ec0c240bda6b60034042808712061b7c461932510b21f3405e88e31cfe255404e836d247a248205ec00d12061b7c461932510b21f343dd80850106021c34582c129c609e41ae8920801b065c0f18903001a02f4471834b026602140438325118605e43c687890f7a447ca71892120f607fc4394179832e06440bc89508323065c099832503c6240c00680bd11c60d2c0428083010e169c2b18191038e42bc1a989212b4a17843ea894d110644bc85989470af616b437784950a42139c7e1904f02a9078ea068132832f003405e81330692065c45a81e311be40a4479924103961e3c3f0939c83c702f40cb8133064a003404281e3038e072c4798dc9012a23b42ac8567288a23ba0f1c197017a04cc04287cb215e23820d9c72d0a66078a0cbc00d0692062e041808705864e2c14e400d801a226444780bd11220afc04180870d16062a0cac5af215902f605e8179032e06540d980451332157c4a88133010a0224043852d03e2010c6c58205288a1f3c24186b90d8226343e394bb0dde4d6c2bd84eb263e244a0f8d0af026506ce099849f215e0e620cac00d017a22940bcd607026502f60cb800d010a02240bc88a11be602f440f88950faa0654136813282f3065c099817906922534a0680bd120505e60cb813302f22534a0690af120617844904197826600340408197036622642b1856b083a10cc4908345007e251c3778495231249ec6e28d87022215ec016801b12821b447b686d70bca06144aa86910dc21a248b341b3810a021c0cb81b324821e2488f8d8b20561e442b183490266003404081d7083a44fc49889010bca0ca487941d78daa39320d9c41d001a225c0ca83410f9a1f6c867888e832f))))) (q (q (q (ReplayFast.packedGroup 6 0x4609582f3013a1b7c36981bb1792079475a815d0dfe121442c88570f9a40ac0088a0116f6226c361401185e6027409581bb179207940ae8eb514221b7c37f893b07064a74a2d8bd1083a426c0088e1c83cb079494e802d03d64b1420e821683d70bcc0f2802d025602740dd8bc912ae1b7c5e8945b0dfe13cc4ae41e582560bcc04e81bb179228445bd8ff517ae4d2c5e88d5b071500b62f9802d04ca0b9417e809b223906ee179809d02560bcc37c8a830cc60d54aac868f17ba56ec2f595cc82575564179809d0dbe1be40f5823d0692079409590b3259e2224932887b10fa220c0e387cd0f8e1f8cac4849309d209a411f95bb037637941d7866306de29ca11fc25104c2406c7f3412b85e602740f581e5047a04acaae81c71fa215ec27486a3205e06ee37c841509e606ea095c6df0fb2506409541e585e608f41a486df06be4e649cb868f02570bcc11e809d0af61f6c1a486d30cc604ac0f2423d813a107a0f5d55905e6027436f86d30dfa0d546d5885910c61a3c3f181eb06be274c5008349294e29020f5c1eb061a27320f5c57b0d1e0d2435090cf03cb0ab428c8aac83331b640f28b3713e20d240cc8ac925021b34926868f06aa02cc9cb4199833207964f88d790aca558c2478b4e83332cdc4f8868b0db20d24674913c817317ac0018871047a1a0a059c6a30d4a31ca04fc987203d023e12d94f7051900d62b680ab085e0e3c227402faa16066a005c2d9067e055ca244007800a19dc1018669000e052c6cd8f8c800f33648338fb2800b00d40f580070e5a14cc19287130dda00140cc8bfc800b07ac01a80070e5a0c9429987130dda2ed49ad8b47001628841a48783000a02542c2808f259d002e00392870069001e9ad8035215e00bc5b88007113e002c11f86d51762281c2b18b2d0dca09ec34481d71c961f5401fc68f01725692005c02f1762001c5038b2d127a09ec01a86670bc6046c0058b71007e17840028baf092a2e143f9400b806a09ecab486670bc6046c017893d0016079410682d90405002e01a827b076a55a433386ed1c2a2cf2003c02f016605740178bb104f600d4376826f06a60a1c0038005064a17b42c18f7904da26e2003c03504f6079411f8007005e2cb4372893d17621a2432d800b175e4da443d88171d8e108415e9226801700d42f586ed0ada4e3424a85990da20b6c16e809f00163e3c4388437122208142aa400ba096002a143c03505520dda137d0af0069078e9ce87e303ad00be0038035064a0b14137802f22923cd2017c035064a0b2c98a912122b607e47c792c7006200bc0f18e112c2109be143827b006a06c41928007051e0b14170904d04de2152143c27b050e00d4344868b047e079455f42878e3609ec01a86ed0dca0a1cab98667055201bc150428784f60a1c0f2803484f702cc14781eb176a09ec11f86d5006a001c3449523068242bc5c542d78daa1a34a33427b806a06c40f58bb512e20a3c5f586d725aa2bdc10880351cc609ea0f5c1eb000e4d6c6348b2c83d7001c179860d020200d2061c64b03dd02ce0d8803581861b640f580b30e364d6c00380350ad20b6400a82ef004a502410682a9264a06041888347175e0b5c5da431181661c6c0f58025018600d415481810db2001c992935b0ad20b64177820d281200545788af705af516c7718004806b4d6c0f58e7f06da00d20f5c0b301864d6c455809d03d502ce059802581864d6c01242d38afe3702059c0c326b639fc86b80b303fe0b5c56e8b2d0dbe185cac5868f10b254c43dd82d285af030c0598663226a190443140c3976e4d6c0038b49058a1b9403380b50622288c1a49397219e1a3c3ed85eb0f9a0ca4a98825120362e34061924d15f20b5c1234329800e2edc1888a230692433c3ed823f0daa1a2483482ad04a630145ff934b17d90c469ad8bb706220d1c1a08af906da2e32188d35b1692001c5db8067016a1b941629399272e15ec34785eb065200d416c8cb5055e521c1884329976e4d6c5a48007219e1f6c3e686e5058a4e5c34793990af6019c05a953104a2406c5c682d9196a0994a048ee30621030e061868b15f1030e4bb8689018608fa18cc3850a021af2182c38321190bf61728d0a85872b641618b7a85af07fc86b42ad8abe20c2152c64924ba287205ec0bd17f1073e1348f2904d20b2c33c841526b63d3494e8352835f1794755925d03fe19240e74017835e005a117caf31fd5013e1178c331cfe013a13dc32504f508be553804f17960b141179145172e4d6c867834906da28ba117caa717960b1432d8689045d013e5e58b0b009e30cc34682c3154e196c152822f9ff61f7a027cbcb16160d1c02782c30d1608bc165853317960c940d8825918a6304451785652099013e585804f045f08bc05a42a5954e4fac5e5422fa1ae07fc36c8aa71796198c0e8404f96162a9c16583250d162f2c15f822f145e0d1c62982a50c9213fc02742a597960afc629868b068e4ab4616828e845f2f2c61781cb154e451c3ef8745045e2d6467080050513199480e422f979630bc0e591470fb240ac15f8347273244fc16441af9dfe08ba0aed35b007b00f45e0815d17862cbc0808a7a82bb057437c8e7f0549057601e8bc115be1a2ca0e8180807b06bc5e1803d00fe2efa01ece7f035e2f0c59786df007a2eac33086fd10be) (ReplayFast.packedGroup 6 0x2c5406981a104ca3db461586e30e4e21fc3a280b0834317ac00495bb067e1a1c34d8167124608a465640d38d12003c41a838303fe513c2ff4055801e20d4344800900aa001432c80d3162a06042ff838303230e1460d862b0a4e33ca0c0c5f503fe073a069c00901a602b40044055801e20d43448055162a05fe004944f02b702b4069c1ff072d02b605585fb0bfe17741c1808f02b5015600787bb106a1a24004834320922ac4a27820105824ce413f83830126007617d872e801f513c42386890012003c00e86a7003e096c0ad401d962a211c34489dd1561003e00e8b9f070605fc128800f162a0d0c5588201267220ec439400f82fe094442380ad003a2e7c344800904be003c34880b5072e0024999843101560e0c2bc89a103fe01544a985ff1066447c0698b6305aa3dfc19840d39296044c0d0400f82fe002412d825f108e02b4999867f086210b4055887b0d1215e44d08f830d522d8c15a80d300aa241c1e38c2b03461b8c0ef800e82ff211c344800902fe2c54055828d056a007c354417f908e05fa00ec01d253905fe00f80b081671cbc81c8ca5213d02b61c1868908721a9c140868f244e02d200fc68f0d22093200ec009108e1a242bc80ad003a006c1c38b41014e18bc02a801f02c6113c35389590d1e1a44131824c815b002442385f5134202b458a8c7509220b9c19f81671e321a3c058c631156102b634489a1001202ac130917509220ad417386a925021a3c4844095a0920022046c38500090206369885910ae218c418902b0fc62bec5f740458f3640bc34a86a10765002600483250012011443a808d001202045998a7f02022f4a040c009064a02040048045037602b43708691012a07fc17586cf26ba581c147872720560ef2056c0810d12023436a8009008a06ec5578a3716c20b14a4d904d20d215ec2e98a3c812b554c040408da81a0022040c009008a020451a808d06422f4443a8aad18d230fa046caad16be02340808c3e811b1834335819117a23f4467a88890fb2309c2bd902b0a3a46e4614400980122f540048ab10102310451c81bb011a30f499a81cb03c502360048081188201140dd8531012a02345584095844a391a022c0050012011455880811882197c5ea935b16c628e404a8c1b01624cd40568271162a0e0c9f5926f267102c604a8c1b15620b5c58a80ad9342378c69d95fb005201dc6158aed19ea30f204acab10daa159484a4045800a02040dd81b1064a011404a84f70a0202c40568c271b9230e2058caa31b922aaa056c0050cbe00141c28325060e0a3c34480b0812b0c940d8935b000a02040dd8a99182e057432f86d5015a1bb4392828f0d1238fa022c32503624d6c0408095182e057451280ad0daa1bb43928b07008902b654c8b4b0202306204ac1b1000a06ec04a80ad1a1227d2056c095064a4d6c00281bb015a28344f690cf11461f6c3ec8835205651b47c189d90d1e21c47c740ad8aca001404a81bb13e902561928081037628d45e880ad038e072c61c8533012a0552056cbd126b62d7c556955d0fb61f743ec87cd0f8e40ac7c190af173a5694a4f81eb187d020673f8009037602b40598b15156202047238c1b0dae331478780b481674acc056c009037602cc056817f141206c45ea417f8376002405980ad02fe30b4723417f8376002405980ad0ab24d6c002866502fe4a944ed828f099a07bc11c82c9293505fe33382d103c902ce9ad8ab114c229fc0c5855b0dca4e5c0bf8aae815b001400481bb015a2b8c5ea866503161a2c0d8815d0dae4ab2056c009015a02cc6168c1a81670b2c00280b315fa31a41d183b5162502ce15f866525aa31a462c8c530cce1c3471d8c18815b00249ad86d7015a06ec0598ac5031631a43729397162605fe34786670dda0a82059c6d725a902b658a868b28cd0026004935b013a08f2004d3090166002411f817f0db206ec89d86890d162c4486b8215041a1794787839b04ce2c4c06380671e3e02b456282fb0ec2461a059c009047e06ec528868b26b62c0c04e80b3155a060411e4009863a09b486b820d042a08fc0bf823d265e17940048f0f07360a3c1338fbb05f509b651d86fb06e608f211fd35b1cfe02740088b5e83d70944888417f863a05fa0f2c63b051d060673f8a510d1606047878aae82ff08f436c86d303ca004486b8e7f03fe062c0f58a7f14a2074496a817f1a1107ae00881bb0cc63c3c0f541e5847a08fc0f290a4847f08fc9ad8a60847f08fc9ad8b32847f1b6499288630fc6198c86b81ff0bca39fc8d681bb03a24e744ec8ac503961d8472f8b0e847b1b64002935b0cc208f45af8b3321ae39fc0ff81d1158908f600286610db2004486b8e7f03fe08f453f81d114a108f60088e7f0316435c0ff85e5000a198436c86d303764c9443187e306be283457183b9185a282210bc7a90c3507ae89a88630fc6452c1af94f483cb0c7c5af41bb837607ac1a48bd1063a07940f5834917a907ae0f28a3903760c7451a41e5a6b6085c0f5812503c9085e10b8a3706922f4a10bc217047a31a4506423d842e06ec1a48bd1047a1ecc0ff9552847b019c599421794fe0d244e441e5861e07941a28b7683cb0c3c50641bb837639fc0f289d9068a2b520f2c343069627f20ddd29f03764a7c0f241eb837607961a5834915c506ee4ec83471419)) (q (ReplayFast.packedGroup 6 0x1fc560408fa1ae1874946407f800a141442c880100b6435c10682150bca39fc37c84f128b60e0c56186031dc619da03bc1631221016e03f801581261be420a8095002a01dc047920500b626e42e7872e811f00444f8808f122e072c1aa8b650d1e54748bb86cf030901de8d682d906da4a7403b801113e2023c10481cb15da2d9200ac0950df2105489a88630fc600544db80b6802b025437c8415012646b400a801113e2023c0e58b650a4e00b44ae40158126005485581db063626c493240958df210540498b370022076c8558bd701322f22049c6f9000a1054049809502ba2cdc54185050dbe44d442b87c301620db48178b7b0d1e0b54a4f82f717ba08642f58207244d02c642b87c310b21f342828a83166e40bc34780b116f626dcad2949f04a256ec5ee40b1802a4a74003926717ae15cc0ee8b411e65025600286f9082a025405880b30dbe1bf443187e3016f3a7c1af40b381621be40028415012602547c495be816302c41a386f9000a105404980950dbe1bf442b902b1bb626dc47b8015253a3e0c003846d19ee1a3c9338b170ae60774a208d0108a102c61a086f9000a1054049836d06a62e4c28286791ef622bc7e6409581262d3c53291350a0a218c3f1902f27d602543478ac906820b1c5944095922a05ec932902f06c20d7c9f5857b03561a3c22f81c7056a03ac14c8ac9051645dc2bf8357000d024e00889f1166e2d3c2b28349010244d2047c0110db227c41138b36805700aca768246803b16540b6822e8013179408d92af265e10cc675809b03da25ac64c927a800f0074003809326b62ccc0478005001202545e7872d0a66236408e857b0dca2f4c73f87650d162b8a04ac007003a02c40ae8093011e00142808561012a2f142c190c50b622f4c41583b510020c1204ac01d0126169c04780071cfe02c40ae80050a0214840c58132812700745e880950126023c0038009038a42b485781b1016e33da049c01d178a001c0498bd30dda023c0028009272205747a28179179d0256059801d17a2001c0478005012a05741c28521064a023c002801d000e37247c28501179d02ce0478007012a002478181c5215e263c67b4095800e42d40044093800e023c002801d0012057c0498281178a0e0c9db815c8127023c00283850501023e003940d003a02545e8868916661b940478bd30d22192c412408f816600240558007012619ac2f5839727ea023c6b540c3a1560a3a059c0070126147400e8ae3012a2f4453f845303062f4a04ac007028e024e003809321a200742978bd30e5a42fc53f81011665024e00e80070b362f145e7858303620c9429a832f02b9007600380b302fa024c04a8aad003a2c449f587df0e8a0a24002401d8126025455682c526b62d7c37280b3003a0d04a9a81eb272d02ce9ad8093000e0c9402f80b3012a39e45af4095800e0c949ad90af06a602540e240b3a6b6001c8578353064a07140498aad012b08b4108818b1e69024e9ad8095000e024c8578b2481274d6c04a80b3064e002436a85f514c20d4c562868d057e08043b494670fb615643dd934d0596024c0fe8eca81670c9c05940b785ba263a04ac2f3000e02541a980b703160dda05dc65b1aa502de00390af01670024055857901660b740ea40b3a15a001a058c1b1000d029e1928134812b42bc003401d80120db45ce4007800e4d6c04a8a610dbe29fc00e8e7f21ae062c52881ff03a256cc33087db0fbe00143dd8745035d0256003801d26b6198c04a8b330dbe39fc0c58ae30d16268a04ac2c5000e198c89a88630fc61b641af871b134500769ad8095031602c400e8aac812b4d6c053809481634d6c053c07f000d02569ad800717a22ab45af958b10c61f8c00e942706bd00765af80072b16218c3f188570f8621643e686df17a209a400e8b9d0e8e0dba00ec36d0011003e04781de800f00240078c411cfe2c5434589a10bca001c7558f0f0736497455881ff016a11ec061864905821a443548849109e1eb43f1824904ee01545cf914517a9001e0078c410bca002473f8b150af2268400e860923de064c3248007173e02545ea872f012201545b186e514321a3c10a820d10e2259a02ac2df069a0ce45cd833a800f00240078c411cfe0c9c2e185e5003a18248f789a101760854106891b26b633cc1a98006803b003c62089a11ce6003c62080091cfe00742bc8715087e436a00ec00f188200244d08395074e0b9c1778579041a4d6c4b3400f8d12003c41a8055173e00740028659014e0e0c2fc85ff0bba07fc0c085f71629029e00e8055173e002400788350af226840538b15015637c4213917501fe3fc40ff85c91bda035405a8163016d029e00e80050cb2003c41a8689001206040c885fe803b01545cf80950012003c3dd89a1016211ec06180b301a62c5400e8093014e2f54397829d1fd2094417383ab29660d34885401d803a0252059c009012a02c40598b1501a702ac00e40b3801201545cf80b1018611ec0598294818711d453540b380aa2e7c04a8009016211ec00787bb13420d345b18bd50e5e030c17d80b5012656ec128829c816301545cf80950012003c41a857913420e0c1ce838f1b620b9c1d580b50006034c0d08265066a02c43479227087e02cc0cf40b1873a003c41a83831b6202d44d08055173e0e3c173868902fe) (q (ReplayFast.packedGroup 6 0x360c99d913503a2217c7cb8a84813b0e6c0384099842a435a01ac03504be05a4019408584be138a00ec01b086625ac00e90070146172a041c54f000d01d6162826a80df15740034065a1d601c201ecddd048a0d7c01e40579cfe295a017c28f2ab200bc02b815700de43242bd909d0d960194347879f0dbe406ca9a87cf0d4635ea037c6df10f621f444187cd0f8e1f8c184836e80cb0b54aac871d0dbe1c9c1aa94751a0a21ec331884d1ca100be147802f0dbe01bc1aa84ad261219840028169086628fc23c8d0d062e4ccc032406f8d1e01bc3518d951b5501be38e8d952731019638e82c300de4ef202bc71d0dbe021489587cf0f9a216c3ed80830df900be2ac871d235a05ac017857b270a4b3a017c16b22d236349c9826303bd003e04e8011166d002e5ef80571486019400582d901864a02005c00b00ca015c5218ab9136a2e9c1a090cf18d21f6c05a87cd0bd602bc05580d50006003a005c057148600bc0038c47081a002c61a859b26b61b8c244912f16da21ec43e87cd102e4d3c2108075174e0d4c1a095a505aa317c128932b108101d602b8a4300ca002c61a802f26ce001ca22815726b60b64a8580d480cb2ae40178b1d00ca103404c4065963a015c5218ab9005e01d403280b91db202669ff946280eb015c521802f000e15741fa8c2280cb0d1c66a92b680af00bc02b840d188e2224a31405782f62ae4017805700ca2e9c16c935b141e02b2018c0310051015e55c802f163a335402b82cd26b64b5c5b68ed927fd015e01780070abe0d24058402f8132029c017805714860d249a58ab91846094c03a40b1a56e2ae2053c0572022311c521834906c21f64815912f186a00bc83490a7059902665d38e0f016202ca02bcab917be15b402b82c5014e05ac40182d9013203dc17740a797be2e9c058914481334d6c0e6405797be311c04c800b1f1230d49ad8057039a2e9a04ccc47163a0f740538ba6805f107466a400ba6b62db4005802f174d002e0058c47014e2c7405b80070ada125404c857b0aa2055c0b24099a166026496740b7988e029c58e800b0afe3e24967402f96da002c62380b727324b3c55c82bf1f122c72005cc4706820d1c5d38b1d05b242ac611935b16da073417780072892002c0ab8e21005d030e0b389b504c212441898ea481734b6416640b78b4e15ec2c1840d1bc230d2059d145058a2ae2058c7d9205610cc90b8c350dc619d2032c0650dca518a032c007064e290c2af832325ae308c243815900ca15eca214065864e001c521855f06462f7c96b8c2300ca063c28d81c715720d042ea82c518d240ec23c9397016a42249ad868f017101960ac8ab90abe0e2c1a0811726b62db437282d529ca03443e587cf0f9a161c3e387db00ca0be410d835e8133071c43d87cd013102be5ef815729ca518a056cc690169029e5ef83470b4e2ae415f93eb098e1f6c3ec8c352056029c34583631062030c52140a78d620b34394848d0af649ec2064099a6b6008c5b640979f0e3e0429e8e5a812b343c20d800480b7016c04c809515c20d0c8578b74812b025473f8bc8812b29f402d809516ea26441a18ae10af202649438397178e083c10480970af60d449e0409786862b8404b887b013242cca068b30812b025404c9607178e10749e0883f009e06c4192815d10ea32dc002405b80b62f2404c8a7d015e029c2e990d10af620fc02740a7815e43ac02d8bc914fa196c34486d501320a3c39e8303106e1eb442380a715c225f41008249043202b2053cbc714fa196c05380b1009e20fc6d889d1278102c65e38099129219ac065859b27820c947d540af80b62f2453e865b0d1200140578bc7016205741478318816306c404c40af8222026202dc09925660014057832526b629f4332805b02ba28a436b8e7f15c20b2c4be8cc51e82199c027405b966229f404c8daf07460ed402d40af813239fc0579287066e2f1c2cd93c1064a0b2c4be8f3e815f39fc04c89490b860c9448d4099979a01c453e80af15c202645e48f0f27e6013a04cc657013239d2057ce7f00c62f2204bc8350cb61a241cb852303fe177c04b40958cb62b844be820101321eac1248219012a026442380ad88a618c4027868f0bd6000c4388d24814f1a240ad4099906a08044c08097812e013a02dc05b009d025e41a865b0d1217fc1c18095012e434400281b3070a057204bc6ed106a1a242ff8bc7012e02b457082cb12fa029c5e3815d051e0e1429d800516ea19ac00183dd05b2440c9e08f6a812f1a242f586d51416158caeb954d15c22dd416c92452502045450786d1069e02ba04ac063179901c69ad802680b734ac038402780b601fc616802680ff1984002402780b639fc997802721ae085478982ec804f44d442b902b10b2200402d8e7f21ae4cbc10a820d05d21794002808f000e009c0ae850509e20e0c301807f00b6179430190d7041a08549978e7f0df219dc1018cff15c22af42c2874880ff1be433b820328b629f2013c05b265e44d442b902b011e001c73f90d7042a083417486d9004e01fa049ca4d012e294a03fd13510ae40ac0ff81d1148e42cc6e8858514ae080c527402780b64cbc89a88572056023c00388630fc6217c3d790d705d21b640ff82c503a20f24127802700fe42cc1af821d0b0e15fc2c4836506920a5a03fc05b1cfe) (ReplayFast.packedGroup 6 0x127424d8651100a036c06480d9113a11244c184b1042602fa036cebd194218b4740823b046e3a3488c8e7680d730b40048f0f000a003c2d3803b1f2a030c678806b00da03946c28101028637ac71c810702923ac2083c00f0b4e061c7334101821e111419940e581aa003c2d381071d6206248ed81010356069c71c8ff71f8239a4085859101c9041e0a48deb1fe6128c0c6803c8203062426740c3809636140a2813f1bd63ac40d48e38807702b42b28042801300ec61680d50cee002201dcc2d01aa0e6c01d400f9c1e030a005c00f0015007e007801e80c3003c03040ff801e073a071c00f01c502d600780b481ef003c6ec40ed801e3ffa075c00f1f9d03a60078fbc81ab003c72340d3801e3352068c00f19a5032e0078f288187003c99a40b9801e142a05bc00f16b502ce0078b988163003c5bf40af801e2f0a056c00f139d02ae00789e0814f003c59d40a3801e2d4a04fc00f160902760078b188137003c5754099801e23fa049c00f15b502460078b2a8103003c5ca407f801e24e203ec00f159901d60078a1480e7003c5024071801e29da037c00f161901a60078aa880cb003c52c4063801e2a1a02ac00f14d101160078a308087003c550403d801e28aa01bc25d12d500d61ca8106805f5254003402785be1b42008c1dd0ae61ceca4784792882027418b8de508a1003e0138e7f0df200dc00785a70e5d003e013801115ca00d4007802f00c63114021874726b62d9201bd0490021009e01b802726b600d4007802f00c643e458d40378db200bc331868b0582268a013d35b002200dc0138035001e435c38a84210bca00bc1528537226a001c42c8863102e1f8c01e81c30af6523c0384035802201c401a932f0bca435c01b857301320834039839b0326024402a8966806f1be46798010806b00d41658063001e1be4ac4913510be1ebc338803526b601c41ec8011064e05ec01791ad09260b641578eeb05de07fc236824f006e490c4288f2105660a4c0f482570d061ed418b874f0b6a37bc6b340379c4200dc6b34035a6b60db4008401584aa001a008d35b002239fc00786d9005e00544ef8035008a06d45744045802239fc007801513be01c40228a1315a244d4345885921d656640ae4045805e4fac3ee885b008a44d201ac015002239fc007802f05820b1457440158022435c0ff800f0bca1b6403883d9005e195485b885f10ae1ebc41e87c3002a00d410f824b01d2019415b832d000e516c9318587042e16243b14065802239fc00a807121ae003c0178035043e195485b88630fc607fc42f87af049601a442b87c32056275403285312b5a557417a81c700f9019601790b710c61f8c42b902b001e56b47e88074806b005401780111cfe4fcc1628abc802b00bc85b885f0e8a195434886ac802300bc70c800f00c600445b5400f80de018c9ad80150df243ac051800f013e498442c8817006a181c9134035851e10842198007136214fa007c06f00c64d6c05186dd012600d4017806521ea01fc031801521d611e4aa889b7001e1bec040932480ff019487a80a30006169406b80a680cb01bc031935b002a11e404980030bd64cfc01a802f0d1e1a6c03f84330136379c7fe828300ca15ec1ad859501ba03b41218f1480cb01fc037806326b6005423c84331bce426c1ce80350ae201942a9407f8d3601bc031935b002a11e404990eb000617ac99f80ab2aa201fa055c69b01463d9c053c1bf00de018c9ad8015012643ac00185eb267e2f6c03f40a3812601bc031935b002a43ac00185eb267e00d437983cb0f921a6c0518479195e145c1b3807f03be175414d8bda8147024c01a86f300de018c9ad801507961f2434790eb005e028c053850309d20d52053c063134e2c02051c093006a1bcc037806326b600541e586070f91024e16c808f00de018c9ad801521d600d442880930a3e028c2bc812d05dd028e031801103322d3c5ab816f09f231f400340938df24d6c0378063002a023c16c82af000617ac99f8035005e23ac06e83591e62024c347809d0022269c564409d89ba13941d540938bd643d4a43869719e605d2047c5eb267e031c06b8263132500d69ad8125006a4d6c037806323be005437c800321d6016403f90490e5e016400191df03be26e203fc00700c60054008800f0df62ca44f88b4f0ea6049c1c5857b16ca2d5c1e58130806b477c037806326b600542f5809b16ba00d40654065a6d6176202cc5eb267e031c06b825b1325015e02c8296805f015c01740459b060e6c03f402f805e01949308861105e01141698006808b018c04789cd008a00bc2d383dc811f018c032926110b2023c022802f0da6575c52a807121d62a74933841d000d023e032926100ca018c43187e31506018c4168ce680cb00bc03185070a0624ca022c065005e018c0478a73153a140c02283411505011601780630089023e049802f14de140c9308861105e215c81588bf011d024e73f809306862934017850324c221844178857205639fc45b808f85a6023c00340938db239fc86b8071005e169c147839b1b0644f489a85370d1617940498006808b0114541406f9e1e01c2013ca17004d00be031807126b6015c5418ab314ca04ac572806315061b4c52a942925aa2a74017806e80af01c404e95591e1e015a04ec6d900e2435c0ff868b013a)))) (q (q (ReplayFast.packedGroup 6 0x84015c68b013603dc01780f701961a2c04d87190e364d6c03e920f219e1a3c00f87db244e094440b842100ae54d484880d5002201ba010c6891cfe002a00dc585009d00669ad80190dc2049405a40198032491406c929f04c24c24010873500a200b424882e700664a047208a0f0226042c01d815705661a1434184210876110421f86c50e464294397802b028a173c2e2801b09d6303a015c0090056052c2ea857b0a862074942402b9182006a010c26110710066922947d21c245d2008c01101d2032c05a82d9235a008436b80190d16034c04d85e507c200b42ad83c700f9008600880b52bf6010c634815c8033032c07480b5001221a4437902b0e8a006434886a91f061924ac489f700a9006600480e910de1d144d7401185b200442f18c95235a512c464929c8023034cafd82cd05b21bcc2f58c950da200840088251001203a40658019209a026a00cc00901d20d7481f401185b252ccabe833e801f4d6c00182d905de0834a0493090af233cc86d896703ba00440508b4310e2067403b8676800733cc00c800b001e0d1c0318453016a023c984800303be0112013c691016900660058027001e1a3436a83f5005600642ae806303ee080432d80b50bd6017200cc0d90196002c013800f0d1a1b54015855d2099003e0138cf3001e006482485cf006e02d4047804585b203649ad82ef10a2510463a403781b20194634809a8033003c679853105b233cc06c90490b9e366c16580cb0ae60264177873b05da146c0a588c9072a0062007c0d900ca026c007802f98d202d2007c0d919e60b2c06580650132023c00181df005e002c32d800f00de161401b8f6b0baa11e433c403785b23b14904400f81b201946798099011e000c0ef802f0016196c06985eb05b20b2c06592d92896325404f803708f2175426e857b03f6003a01bc00b05de19e4935808d1ea900be16c8cf30ae6036404c82ef0e760964a2588c88057010c06c809f058200ac05a86e10d2203ac9cb815c8057010c9848cf30ae6057416c82ef005607745a0873b12c100ae06c809f0d1600a616c935b05de028c0ff802a804f00dc8d680250e46009c014802f0d9e0cec19f82ab1b6500be01280070b8a0672014c04500a60392013c0250052009c02980e500d611cc80b402984c60cfc19e86cd2ba5009e012819d004a009c07281b92315009e012803505fa012406280dd124e0b9c019947d23ce00bc014867f004e440a06ec62f2539012606e82ff036e4e240034035806a012403540d995ca0362072c037004a01b206cd049215e1cba06ac68b0125009e37b802681730f6405c400587be0012061c3e3000902fe1f28004817b0fa400240af87d6001204ac3b70009022e29c85a0810f14e40bb40858a7240c2003c551000d01b62a9800680d7155400340598aae001a02bc433000d014e21a8006809310dc00340458b26001a01dc171000d00de0b58006806b126c0034029893a001a012c56d000d008624a8006803b0fec043401b89da009200ccdb90009004e8848c14801f4cfc25c4009802643ac9ad80090006477c00c800f0a4e30b49a5801b039232e433c800700520f3c637855f01fe02aa00dc52712b90066afd80128013004c8758005016a002464f81f50015004e01d80130016002478780050cca011438c871d0036159400c807480371c6438e80af00330b1418a40138bea03540078559003210cc009841d1bf6007400d80a90eda05cc70e8de724d61b2c8698290803b0214219803312d600742a780590af620fc05a40138bea196c06a8433001e156438c82e301960b2c00984792136379c87b839d0e82031c07793071c4200846518671081643d42ea868f0af61caa010d3012ace36940f985eb0dea3b92009c5f5001e035432d85590cf24d6c009847d1b3600d4010804b1c3900d621980190bea0e0c67b82810c7202d487a85eb192e3c6c0b780f28027001417184331116426c6f390f70026014c67b804b01e202f41ba88710562328a010c03b01aa003c2ac8021006e00d46fd827d079e036444e40358076008401b80050cca00d433c8cdf12f20a9a01ac3ad01aa003c00480450bc638b401a93ab0c4a18d4a849217092a4f341808602806f001404a886b10ca19e43008829253e0abc165823480270f3c0098d1e8043003c06a8559006e10cc90b8020808b346406a4037801e17240a74021a49e57bc0108552806b01ac0048f0f185a03540078559006a012c50185910a3600dc0d681390ba900d6616806b00123c3c00285e301aa003c04580452c0204f409d803519a23ea4a8484950de604bc1e683e9009217a41d38f8a808b30b4004806b0116048401d8f0f01aa003c2ac804510da280c15c84951c6d0116002800f01aa169c38c806d017e061c01e84a70942128c02b8045242e146c21f8fe080af20342c5858d0dc6132c40587f70e8a0fbc35482bb00ad022e01d8f0f01aa003c2ac8037140600d404580bf9bfa32043168dc7047608dc6e991191b6d00d678785591406003c0f081d9006900de90b8591092a146c08440359e1e58040078559006a01446d491a9041638b44b58e07079d00d678790770c1600d49e683a706d212c431685530a9e484401b8232811700ec787800f01aa15640a784f30a3641dc501808b00da061c01e8045101a15ec2a786c70d9e) (q (ReplayFast.packedGroup 6 0x1844013840307fa04a47ba800728fa0d6416781a5036e3cec6ff82791935009e0038f7b1d36008e0db8358804314d4001401f8006001c30682310002005c9cd802522a214d400081610b5a0d640db8e930c2a3a72003c009000d003e00081612736130470f4009801e0d4a003c0db018e005c0108003002e001c4d58e8f0a6a21d47bb800900460552004c00901ae005c00f8f790b5a009426084bf1c363dc4927957122ca0162012c04f16aa019c5524023800601ec3be801ba0ce3dd2003c0030012031c066801705e242b401286cf0d921b3416e80071ef2007c3be85210036008c87e840f1b02048c1c08139110e0672011c003002e007c2908f7700361df46ea817b02a613847b88f75080e3dbc08f81032a65006e06d80c7002e0082003c003215a1b3436486cf0012009417880db018e005c2bd8083000e0c047b7801b10ea00862408f7480373754023857b02f6006c92791651c36041408c90e31ee21ddc636401b800642b436486cf1baa05ec25e85211eee139c252811f1a9e0c2c05c40098006036c06b80c7019a005c0458021003600647bc90a500460054377877d0f0614843908f7700120bc485684c90d9a0b7427380850e66009a004c02301ae006485280db002e022c7bc801b004226ac0438e8f00123962011c01b00bd00260018017002a14847bb85ad0011006e00180db018e005c43a800f09020d4c7ba4015802a087c00d40218006008437795fb01ae036c00b808b018e03343be87830a421c8400c8f791eee008c85782f1215a132436682dd09ce021482c8027a1fa18bc7b78cc712b60f1405e4023800614847bb8c5b002e57ec14780c7019a26ac74785ad01f62cd496a82c518d22b1c79a8b6703f23e3c8b882a31b5a512a010c0d701b6005c04581971ef200668528352802f065400140158b0a15fc5524011998e3b441208f348017002c00880f901110046001804b002207144539179040a066a008c0890006012c06080c7018a03d403c80110a421e0c390897f0032005400185211b921bbc9ad84c905da4dbc273890f079a005a00cc003018a25fc6e480c90182022c1768035121d005e9ad800f06a63524ab58000802b4d6c00783531d41004607a801100f20314060935b02a230c409b4011800603d406f80c5018e00443828533132a005417680030a664d6c0a081b10096003c1a986cf24364dbc6a480171ef23dc422d8019138e27144e584c5226100660008e591d1e386c10e8736802f4d6c007835313d64d144f740158096032483b923108950046001804b26b6003c4ce877d002a1b24388872105e204348bc80c7018a03244ca921b1406000c36487110e421b3c69491d100210056856800280230d4c003801700363de2007d0af0005002e19280028013088cab54003801e30b4007836b0012002c00790eb0aea57ec00195f3140602a475140098016006400440038006105433c8fbe8017003c6f190eb001657ec1718415079e000c065867903cd002e67983f5001d00269ad83528007002c0048003001e0084068935b07ea01f400795fb01360044065939880170024001800b001e57ec01180b5002a016c059856f00d1008e007800904d21e1c99383ad00464d6c69d82ef08da009c33c8c6e804f09a4007903d275e375c63a8961087e1a1a011d0eb001d005600790eb01290026004802101d2008c069800b0daa003cafd801525aa016a011c0d300161b5400795fb00de0056371908b002a411a010c021001e43ac20a40218042003c875867880430eb401080b5001e15d49ad8723006222eca8e872e8043006400790eb2bf6183404a935b01c609d41a9949d016d0046008809c803f035c85840118b0601ba007c00f00120084008815d00860b1400f8081004605348a2868f0d6a0b343ed82732a61007e008815d00860b14007803d0692002400c809f0072007c05a855b063e028a00fc01102ba010c00c809f004217ac0144011801e002401086d7002201d4056814d00e6006496a80aa8023003c0048021004e004407686d701624d6c00f80a68023018c36b80090032004404d80e90196016c66280b50bd61b5c3718e4b0d1e4a740ff879f207d009e36b800f00120084013801913161b5c96a8064804f0d2436b800f00120084129871f0f8a1f6c43d87d526b6433c96a807100aa3744372836e80470574007803d06920024010808100860b14110814c801f4d6c007401f8dca00ac0138e4a801f008400f8023001e020404886d700e20b1401680d10126413490780bb0aba1a3c005805724f900b6010801f0046003c048807100ce02d4162807f00660704347802e8047007c00780b0803f007c0ae80a700c61b5c011802c8067192432d8cfb001500be2bc92272b76559c86d80a5050a0bbc48586c901f900b603380b5064e00840158e8b01a100ae37288691c96447c01f402380c6029c03380b505aa1b940ae871d0aba015c2f592270d0e1a3c1288bf0803f008400f80a300aa1b5c0a6855d00c1007e19383530042007c01180cb0596253a011c341004209a473f800b059a1b9418181d710ee1f143ed87d506dd007e1478ae501960d04907953504a2007a008c01900210086344800b1cfe00842d38cf300550086345802d00420274345809b0af2003c049871b01960d7c3ed87cd26b601f40ee8022805b) (ReplayFast.packedGroup 4 0x3dbc010c0bd03a5007e00480151ee2167c7ba40158006001c11880010012002c663800d002e030c0028f771eea47e40738521000606c4070400fab3e3dd2006c00d0012001c30682310002003c7be91510c22353c7bd927d0ce5003e3068ecf1ee900368a480030c1a0034011943b000e08c4000802522a100363068007003e0084006869d1fb611cc23888e4801b008400f80070c1a08c40008017001e459400a81f108de168ca528f7d1eee3dcc8d781a51d1e0a7c30884591ede00347bd8403198d0056001860d003e00840079165000e005492787d71cb23dcc7bc853d00b201b43638fc8802b007c010800f000e18341188001004e184400a8f771c3613047bc4015800e08c4000829f22ca005c7ed835907ae46bc0d281bd036e0dec02c8097002a3e947d58f991d32100c22c800d0761005600a8196804f389c7d684c11f51003e003860d0462000400b91510fae07c4007401f8c1a007c011c0070d3a3b3c7ed8f74803f001c30682310002008c01487d7003e009c7be4023804600a6003860d0462000400b81f11efa4544013c6111ef600961fe8f748047001c30682310002005c00f91650042009401180270c2200a47d583fd1f3d00a62d68fa707fa3e72013cfa90b5a3eb2011c007004e3df40118e9c804f001c30682310002))) (q (ReplayFast.packedGroup 3 0x4b5434483bf002649141a08a748017000c00b8009001a2ad4002804f036214d44d48a9e8013000c43a8005801e00240028f6f0006002c6638f752aee3dc422180c3017e3ddc3d28f7a800b003c004800b198e005c05e8005015e3ddc7b88f751ef60074231916f05ba3b74647400f80123dd40018007001e57ec00480151ede007c00086ed001a005c8fc8443088a033c00880210046199c35f85e319223d8a011c4451ad257ec0058cc719ee09a442940219ad23cd40208ed0803f000c6b5822b2ad25822008c0090016001c07380111ad6000200ac0030012002c0108cc6801f000c004800b198e00547b8800f003e) (q (ReplayFast.packedGroup 2 0x4d6c00c82f1000600240068001009e002c0028007002206c429a8f77001e13d479a82c502b90046004800d0016001c00b8bd9058a003c79a40018016001c004823100020014001943b001e039c026801a801f47e47ba400b8006002462d8005001a005c5338ab5001657ec0a3943b0a3a0a3c5428ab71eee) (ReplayFast.packedGroup 0 0x3064a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34739 : (runProg 6 (evenMask 217) (s34739,get4 s34739 0) p34739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h40 h56 h63 h64 h74 h76 h84 h90 h94 h96 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z7844 u40 40),(R u1 Z4 1)⟩,⟨Z877,Z4973,Z877,Z877⟩,⟨Z1852,Z5687,Z1852,Z1852⟩,⟨Z2602,Z7195,Z2602,Z2602⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1103,(R (R Z5120 u84 84) u96 96),Z1103,Z1103⟩,⟨(R Z2081 u120 120),(R Z6747 u74 74),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7422,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z386,Z4315,Z386,Z386⟩,⟨Z1369,Z5271,Z1369,Z1369⟩,⟨Z2253,Z6879,Z2253,Z2253⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7603 u31 31),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z657,Z4571,Z657,Z657⟩,⟨Z1706,Z5522,Z1706,Z1706⟩,⟨Z2406,Z7018,Z2406,Z2406⟩,⟨Z3441,(R Z7742 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z4997,Z938,Z938⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨Z2643,(R (R Z7252 u28 28) u40 40),Z2643,Z2643⟩⟩,⟨⟨(R u102 Z288 102),Z4091,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1158 71),(R Z5155 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2143,Z6792,Z2143,Z2143⟩,⟨(R u56 Z2882 56),(R (R Z7456 u31 31) u40 40),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z493,(R Z4371 u96 96),Z493,Z493⟩,⟨(R u90 Z1424 90),(R Z5418 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2278 76),(R Z6898 u74 74),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3202 126),Z7641,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4644,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1754,Z5566,Z1754,Z1754⟩,⟨(R Z2451 u127 127),(R (R Z7059 u31 31) u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3500,(R (R Z7761 u28 28) u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z5042,Z982,Z982⟩,⟨(R u102 Z1959 102),Z5826,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2662,(R Z7285 u40 40),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4138 u84 84) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1195 56),Z5212,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2196,(R Z6834 u40 40),Z2196,Z2196⟩,⟨(R u57 Z2947 57),(R Z7491 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4431 u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1504 62),Z5446,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2318 u61 61),Z6929,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,(R Z7695 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4908 u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R Z5612 u96 96),Z1790,Z1790⟩,⟨Z2488,(R (R Z7102 u40 40) u74 74),Z2488,Z2488⟩,⟨Z3534,(R Z7781 u31 31),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5094 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2007 71),(R Z6713 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2683 56),(R Z7366 u31 31),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4199,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5238 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z6859,Z2233,Z2233⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7578 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z625,Z4474,Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5483,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2360 62),(R Z6982 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z7719,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z802 76),Z4935,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1826,(R Z5645 u96 96),Z1826,Z1826⟩,⟨(R u57 Z2515 57),(R (R Z7147 u40 40) u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3618,Z7814,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7848 u40 40),(R u1 Z12 1)⟩,⟨(R u90 Z895 90),(R Z4981 u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1857,Z5696,Z1857,Z1857⟩,⟨(R (R Z2611 u118 118) u122 122),Z7216,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3923 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5128 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z6757,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7439 u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4323,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5278,Z1375,Z1375⟩,⟨(R Z2264 u12 12),(R Z6886 u74 74),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3115,Z7614,Z3115,Z3115⟩⟩,⟨⟨Z667,Z4591,Z667,Z667⟩,⟨(R Z1734 u38 38),Z5526,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u63 Z2417 63),Z7026,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3451,(R Z7746 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z5015,Z958,Z958⟩,⟨(R Z1897 u53 53),Z5791,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2647,(R (R Z7260 u31 31) u40 40),Z2647,Z2647⟩⟩,⟨⟨(R u102 Z292 102),Z4099,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1167 71),(R Z5163 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,(R Z6797 u31 31),Z2157,Z2157⟩,⟨(R (R u56 Z2900 56) u64 64),Z7461,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4383,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5425,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2282,Z6910,Z2282,Z2282⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7655 u31 31) u40 40),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4655,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z5579,Z1758,Z1758⟩,⟨Z2455,(R (R Z7073 u31 31) u74 74),Z2455,Z2455⟩,⟨Z3506,(R Z7765 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z992 u28 28),(R (R Z5060 u84 84) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5845,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2666,(R Z7297 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),(R Z4150 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5216,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2212,(R (R Z6843 u28 28) u40 40),Z2212,Z2212⟩,⟨(R u121 Z2957 121),(R Z7512 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4436 u96 96),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 Z1516 62),Z5452,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2334,(R Z6937 u31 31),Z2334,Z2334⟩,⟨Z3341,(R (R Z7700 u31 31) u40 40),Z3341,Z3341⟩⟩,⟨⟨Z768,(R Z4913 u84 84),Z768,Z768⟩,⟨Z1797,(R Z5619 u96 96),Z1797,Z1797⟩,⟨Z2495,(R Z7120 u74 74),Z2495,Z2495⟩,⟨Z3579,(R (R Z7790 u31 31) u40 40),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1076,(R Z5100 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z6731 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2695,Z7382,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z340 7),Z4215,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),(R Z5242 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2237,(R Z6864 u40 40),Z2237,Z2237⟩,⟨(R u57 Z3033 57),Z7584,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,Z4486,Z632,Z632⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u126 Z2380 126),(R (R Z6992 u28 28) u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7728,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨(R u121 Z2542 121),(R Z7155 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z7824 u40 40),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),(R Z4985 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1861,Z5756,Z1861,Z1861⟩,⟨Z2620,(R Z7239 u31 31),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4055,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5132 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z6761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7445 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4342,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z5286,Z1385,Z1385⟩,⟨Z2270,(R Z6890 u74 74),Z2270,Z2270⟩,⟨(R Z3119 u122 122),(R Z7623 u40 40),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z676,Z4602,Z676,Z676⟩,⟨Z1741,Z5544,Z1741,Z1741⟩,⟨Z2428,(R Z7030 u40 40),Z2428,Z2428⟩,⟨Z3458,(R Z7751 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z5027,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5800,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2652,(R Z7267 u40 40),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),Z4115,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z5170 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,(R Z6808 u28 28),Z2173,Z2173⟩,⟨(R u57 Z2933 57),Z7473,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4399,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5434 u96 96),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u76 Z2286 76),Z6920,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3317,(R Z7678 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),Z4686,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,(R Z5591 u96 96),Z1768,Z1768⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7084 u74 74),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3517,(R Z7769 u31 31),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5065 u84 84),Z1023,Z1023⟩,⟨(R (R u102 Z1976 102) u118 118),Z6357,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u56 Z2672 56),Z7313,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4163 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5223,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2220,(R Z6847 u28 28),Z2220,Z2220⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7522 u28 28) u31 31),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R Z4443 u96 96),(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨(R Z1600 u96 96),Z5468,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2344 u125 125),Z6945,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,(R Z7707 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R Z780 u12 12),Z4922,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1814,(R Z5626 u96 96),Z1814,Z1814⟩,⟨Z2500,(R Z7124 u74 74),Z2500,Z2500⟩,⟨Z3594,(R Z7798 u40 40),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1083,(R Z5108 u84 84),Z1083,Z1083⟩,⟨(R u71 Z2022 71),(R Z6737 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7391 u40 40),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4226,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5250,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2241,Z6868,Z2241,Z2241⟩,⟨(R u121 Z3048 121),(R Z7590 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z644,Z4496,Z644,Z644⟩,⟨(R u65 Z1689 65),(R Z5509 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z7004 u31 31) u40 40),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3417,(R (R Z7734 u28 28) u31 31),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z847 65),Z4960,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u40 40),Z5673,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7163 u40 40) u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3647,Z7828,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z4993,Z917,Z917⟩,⟨Z1865,Z5763,Z1865,Z1865⟩,⟨Z2635,Z7247,Z2635,Z2635⟩⟩,⟨⟨(R Z270 u38 38),(R Z4071 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R Z5149 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z6775,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2863 117),(R Z7450 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4350,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1390,Z5296,Z1390,Z1390⟩,⟨Z2274,(R Z6894 u74 74),Z2274,Z2274⟩,⟨(R u62 Z3191 62),Z7629,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z693,Z4623,Z693,Z693⟩,⟨(R u102 Z1749 102),Z5557,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2440,(R (R Z7048 u40 40) u74 74),Z2440,Z2440⟩,⟨Z3472,(R Z7756 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,Z5034,Z974,Z974⟩,⟨(R u102 Z1951 102),Z5817,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2658,Z7277,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z4131 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1187,(R Z5181 u84 84),Z1187,Z1187⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6824 u40 40),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z2940 57),(R Z7482 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4416,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5438 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2295,Z6925,Z2295,Z2295⟩,⟨Z3321,(R Z7690 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),Z4703,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,(R Z5608 u96 96),Z1779,Z1779⟩,⟨Z2482,(R Z7096 u74 74),Z2482,Z2482⟩,⟨Z3527,(R (R Z7777 u31 31) u40 40),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R Z5071 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1993 7),Z6525,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2678 56),(R (R Z7353 u28 28) u31 31),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4171 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5229,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2226,(R Z6852 u31 31),Z2226,Z2226⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7547 u40 40),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z609,(R Z4450 u96 96),Z609,Z609⟩,⟨(R (R Z1604 u96 96) u127 127),Z5476,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2348,Z6965,Z2348,Z2348⟩,⟨Z3373,Z7714,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z791 76),Z4929,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1818,(R Z5633 u96 96),Z1818,Z1818⟩,⟨Z2505,(R (R (R Z7132 u28 28) u40 40) u74 74),Z2505,Z2505⟩,⟨Z3614,Z7804,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3881,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1099,(R (R Z5115 u84 84) u96 96),Z1099,Z1099⟩,⟨(R u102 Z2067 102),(R (R Z6743 u40 40) u74 74),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7412,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4235,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5256,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2245,(R Z6875 u40 40),Z2245,Z2245⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z651,Z4554,Z651,Z651⟩,⟨(R u65 Z1698 65),(R Z5514 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7011 u40 40),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3425,(R (R Z7738 u28 28) u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),Z4969,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,Z5680,Z1848,Z1848⟩,⟨Z2581,(R Z7168 u74 74),Z2581,Z2581⟩,⟨Z3661,Z7832,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R Z7845 u40 40),(R u1 Z5 1)⟩,⟨(R Z885 u26 26),Z4974,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1854,Z5688,Z1854,Z1854⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7197 u40 40),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5121 u84 84) u96 96),Z1105,Z1105⟩,⟨Z2083,Z6748,Z2083,Z2083⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7427,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z387,(R Z4319 u96 96),Z387,Z387⟩,⟨Z1372,Z5272,Z1372,Z1372⟩,⟨Z2254,Z6880,Z2254,Z2254⟩,⟨Z3103,(R Z7604 u31 31),Z3103,Z3103⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨(R u63 Z2407 63),Z7020,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3443,(R (R Z7743 u28 28) u40 40),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z5000,Z940,Z940⟩,⟨(R Z1893 u38 38),Z5777,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2644,(R Z7254 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u102 Z289 102),Z4092,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1161 71),(R Z5157 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2149,Z6793,Z2149,Z2149⟩,⟨(R u56 Z2885 56),(R Z7457 u31 31),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z509,Z4374,Z509,Z509⟩,⟨(R u76 Z1430 76),Z5419,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2279,(R Z6899 u74 74),Z2279,Z2279⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R Z7643 u28 28) u31 31),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4650,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u102 Z1755 102),Z5567,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2452 u127 127),(R (R Z7063 u40 40) u74 74),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3501,(R (R Z7762 u28 28) u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,Z5045,Z983,Z983⟩,⟨(R u102 Z1961 102),Z5830,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2663,Z7288,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4139 u84 84) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),Z5213,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2198,Z6835,Z2198,Z2198⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7496 u40 40),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4432 u96 96),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1509 62),Z5447,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2319 u61 61),Z6930,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3333,(R Z7696 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z749 71),(R Z4909 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R Z5615 u96 96),Z1791,Z1791⟩,⟨Z2489,(R Z7103 u74 74),Z2489,Z2489⟩,⟨Z3572,(R (R Z7787 u31 31) u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5095 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2010 71),Z6724,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 Z2684 56),(R Z7368 u31 31),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4203 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5239 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,Z6861,Z2234,Z2234⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7580,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z628,Z4478,Z628,Z628⟩,⟨(R (R Z1630 u31 31) u64 64),Z5486,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u62 Z2364 62),(R Z6983 u31 31),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,(R Z7723 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R Z808 u96 96),Z4952,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1827,Z5663,Z1827,Z1827⟩,⟨(R u121 Z2535 121),(R Z7149 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7819,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3721,Z7851,(R u1 Z13 1)⟩,⟨Z897,(R Z4982 u96 96),Z897,Z897⟩,⟨Z1858,Z5700,Z1858,Z1858⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7217 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3955,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5129 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),Z6758,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7442,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4330,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5280,Z1376,Z1376⟩,⟨(R Z2266 u12 12),(R Z6887 u74 74),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3116,Z7615,Z3116,Z3116⟩⟩,⟨⟨Z669,Z4594,Z669,Z669⟩,⟨(R Z1735 u38 38),Z5527,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z2418 63),(R Z7027 u40 40),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3452,(R Z7747 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z5019,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1899 102),Z5794,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2648,(R Z7261 u31 31),Z2648,Z2648⟩⟩,⟨⟨(R u102 Z293 102),Z4102,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1169 71),(R Z5165 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,(R Z6801 u40 40),Z2159,Z2159⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z7463 u40 40),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4386,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5429,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u76 Z2283 76),(R Z6912 u40 40),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7668 u40 40),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4666,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,(R Z5588 u96 96),Z1762,Z1762⟩,⟨Z2458,(R (R Z7077 u40 40) u74 74),Z2458,Z2458⟩,⟨Z3509,(R Z7766 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z994 u28 28),(R Z5061 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5855,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u56 Z2667 56),(R Z7298 u31 31),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4151 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5217,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2213,(R Z6844 u28 28),Z2213,Z2213⟩,⟨(R u121 Z2961 121),(R Z7513 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4438 u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u62 Z1520 62),Z5465,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z6939,Z2336,Z2336⟩,⟨Z3351,(R Z7701 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z774,(R Z4914 u84 84),Z774,Z774⟩,⟨Z1799,(R Z5620 u96 96),Z1799,Z1799⟩,⟨Z2497,(R Z7121 u74 74),Z2497,Z2497⟩,⟨Z3589,(R Z7791 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z157,Z3874,Z157,Z157⟩,⟨Z1077,(R (R Z5102 u84 84) u96 96),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z6733 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2700,(R Z7388 u40 40),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z342 7),Z4218,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5245 u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2238,Z6865,Z2238,Z2238⟩,⟨(R u57 Z3034 57),Z7586,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z635,Z4490,Z635,Z635⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6996 u28 28) u40 40),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3412,Z7730,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z840 65),Z4957,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z5667,Z1834,Z1834⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7157 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3642,(R Z7825 u40 40),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z4986 u96 96),Z909,Z909⟩,⟨Z1862,Z5759,Z1862,Z1862⟩,⟨Z2623,(R Z7243 u40 40),Z2623,Z2623⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨Z1129,(R Z5133 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6769 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u56 Z2832 56),(R Z7446 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5287,Z1386,Z1386⟩,⟨Z2271,(R (R Z6891 u28 28) u74 74),Z2271,Z2271⟩,⟨(R Z3120 u122 122),(R Z7624 u40 40),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z680,Z4603,Z680,Z680⟩,⟨(R u102 Z1743 102),Z5545,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2429,Z7033,Z2429,Z2429⟩,⟨Z3469,(R Z7752 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5029,Z969,Z969⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5802,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2655,(R Z7273 u40 40),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),(R Z4122 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5172 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u122 122),(R Z6813 u40 40),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2936 57),(R Z7474 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4403,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1485,(R Z5435 u96 96),Z1485,Z1485⟩,⟨(R u76 Z2287 76),Z6921,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3318,(R Z7680 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),Z4687,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1770,(R Z5592 u96 96),Z1770,Z1770⟩,⟨(R Z2477 u64 64),(R (R Z7090 u40 40) u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3519,(R (R Z7771 u31 31) u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5066 u84 84),Z1044,Z1044⟩,⟨Z1977,(R Z6493 u28 28),Z1977,Z1977⟩,⟨(R u56 Z2673 56),(R Z7322 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4166 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z5225,Z1235,Z1235⟩,⟨Z2222,(R Z6848 u31 31),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7526 u28 28) u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R Z4446 u96 96),(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5471,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2345 u125 125),(R Z6950 u31 31),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,Z7708,Z3357,Z3357⟩⟩,⟨⟨(R Z783 u12 12),Z4923,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1815,(R Z5627 u96 96),Z1815,Z1815⟩,⟨Z2501,(R Z7127 u74 74),Z2501,Z2501⟩,⟨Z3595,Z7799,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,⟨Z1088,(R Z5109 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z6738 u28 28) u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7404,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4227,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨Z2242,(R Z6869 u40 40),Z2242,Z2242⟩,⟨(R u121 Z3058 121),(R Z7591 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z646,Z4506,Z646,Z646⟩,⟨(R u65 Z1692 65),(R Z5511 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),(R Z7006 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3420,(R (R Z7735 u28 28) u31 31),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z5674,Z1845,Z1845⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7164 u40 40) u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3649,Z7829,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z4994,Z919,Z919⟩,⟨Z1866,Z5766,Z1866,Z1866⟩,⟨Z2637,(R (R Z7248 u28 28) u31 31),Z2637,Z2637⟩⟩,⟨⟨(R Z272 u38 38),Z4074,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5150 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z6783 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2864 117),(R Z7451 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z462 u12 12),Z4362,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,Z5298,Z1391,Z1391⟩,⟨(R u76 Z2275 76),(R Z6895 u74 74),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3192 62),Z7630,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4627,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u102 Z1750 102),Z5559,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2448 u127 127),(R Z7049 u74 74),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3489,(R Z7757 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,Z5036,Z976,Z976⟩,⟨(R u102 Z1954 102),Z5818,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2659,(R Z7278 u40 40),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),(R Z4134 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1189 56),(R Z5185 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6829 u28 28),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z2941 57),Z7484,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4422 u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5441 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2299,Z6926,Z2299,Z2299⟩,⟨Z3322,(R (R Z7692 u28 28) u40 40),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),Z4704,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R Z5609 u96 96),Z1787,Z1787⟩,⟨Z2485,(R (R Z7097 u28 28) u74 74),Z2485,Z2485⟩,⟨Z3528,(R Z7778 u31 31),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5089 u84 84) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1995 7),(R (R Z6533 u28 28) u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2679 56),(R Z7354 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4182 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5233,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2228,(R Z6854 u31 31),Z2228,Z2228⟩,⟨(R u57 Z3020 57),(R Z7557 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R Z4451 u96 96),Z615,Z615⟩,⟨(R Z1605 u127 127),Z5479,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2351 62),(R Z6966 u40 40),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z7716,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z795 76),Z4930,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1820,(R Z5636 u96 96),Z1820,Z1820⟩,⟨Z2506,(R (R (R Z7140 u31 31) u40 40) u74 74),Z2506,Z2506⟩,⟨Z3615,(R Z7808 u40 40),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3882,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1100,(R (R Z5117 u84 84) u96 96),Z1100,Z1100⟩,⟨(R u102 Z2069 102),(R Z6744 u74 74),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u117 Z2758 117),(R Z7413 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4246,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5268,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2247,(R Z6876 u40 40),Z2247,Z2247⟩,⟨(R Z3092 u64 64),(R Z7595 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5515 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z7012,Z2401,Z2401⟩,⟨Z3427,(R (R Z7739 u28 28) u31 31),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),Z4970,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1849,Z5681,Z1849,Z1849⟩,⟨Z2582,(R Z7170 u74 74),Z2582,Z2582⟩,⟨Z3663,(R Z7833 u40 40),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7846 u40 40),(R u1 Z6 1)⟩,⟨Z887,Z4977,Z887,Z887⟩,⟨Z1855,Z5691,Z1855,Z1855⟩,⟨(R (R Z2608 u118 118) u122 122),Z7208,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3898,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z5122 u84 84) u96 96),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6753,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7434 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4321,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨Z2256,(R Z6884 u74 74),Z2256,Z2256⟩,⟨Z3105,(R Z7607 u40 40),Z3105,Z3105⟩⟩,⟨⟨Z664,Z4583,Z664,Z664⟩,⟨Z1726,Z5524,Z1726,Z1726⟩,⟨(R u63 Z2413 63),Z7021,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3445,(R Z7744 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z5013,Z942,Z942⟩,⟨(R (R Z1894 u38 38) u53 53),Z5781,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2645,(R Z7255 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z290,Z4095,Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5158 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6795,Z2151,Z2151⟩,⟨(R u56 Z2891 56),(R Z7459 u31 31),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z514 u12 12),Z4375,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5423,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2280,(R Z6900 u74 74),Z2280,Z2280⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7650 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,Z4651,Z705,Z705⟩,⟨(R u102 Z1756 102),Z5570,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2453 u127 127),(R Z7065 u74 74),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3503,(R Z7763 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,Z5049,Z986,Z986⟩,⟨(R u102 Z1963 102),Z5838,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2664,Z7289,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),(R Z4142 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1200 56),Z5214,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2207,Z6837,Z2207,Z2207⟩,⟨(R u121 Z2955 121),Z7499,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4434 u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 Z1510 62),Z5448,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2320 u61 61),Z6931,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3335,(R Z7698 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),(R Z4911 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1793,(R Z5617 u96 96),Z1793,Z1793⟩,⟨Z2490,(R Z7104 u74 74),Z2490,Z2490⟩,⟨Z3574,(R (R Z7788 u31 31) u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5096 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2012 71),(R Z6726 u40 40),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2685 56),(R Z7372 u40 40),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4206,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5240 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6862,Z2235,Z2235⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7581,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z629,Z4480,Z629,Z629⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5488,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2367 62),(R Z6987 u40 40),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,(R Z7724 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),(R Z4953 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z5664,Z1828,Z1828⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7153 u40 40) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,Z7821,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,Z7852,(R u1 Z14 1)⟩,⟨(R u90 Z899 90),(R Z4983 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1859,Z5754,Z1859,Z1859⟩,⟨Z2613,Z7220,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5130 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R Z6759 u40 40),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2790 62),Z7443,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4334,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5283,Z1378,Z1378⟩,⟨(R Z2268 u12 12),(R Z6888 u74 74),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3117,Z7616,Z3117,Z3117⟩⟩,⟨⟨Z670,Z4595,Z670,Z670⟩,⟨(R Z1738 u38 38),Z5530,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u63 Z2420 63),(R Z7028 u40 40),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3455,(R (R Z7749 u28 28) u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z5022,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5796,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2649,(R Z7263 u31 31),Z2649,Z2649⟩⟩,⟨⟨Z294,Z4103,Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5166 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,Z6804,Z2162,Z2162⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z7469 u40 40),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨Z519,Z4391,Z519,Z519⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5431 u96 96),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u76 Z2284 76),Z6917,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3302 126),(R Z7673 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4667,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5589 u96 96),Z1765,Z1765⟩,⟨Z2461,(R Z7079 u74 74),Z2461,Z2461⟩,⟨Z3510,(R Z7767 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z995 u28 28),(R Z5063 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6097,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2670,Z7300,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z325 71),(R Z4154 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5220,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2216,(R Z6845 u28 28),Z2216,Z2216⟩,⟨(R u121 Z2962 121),(R Z7517 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R Z4439 u96 96),(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1590,Z5466,Z1590,Z1590⟩,⟨Z2339,(R Z6941 u40 40),Z2339,Z2339⟩,⟨Z3352,(R Z7703 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z778,(R Z4915 u84 84),Z778,Z778⟩,⟨Z1805,(R Z5623 u96 96),Z1805,Z1805⟩,⟨Z2498,(R Z7122 u74 74),Z2498,Z2498⟩,⟨Z3591,(R Z7792 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨Z1079,(R Z5103 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z6734 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2706,(R Z7389 u40 40),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z361 71),Z4219,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5248,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2239,Z6866,Z2239,Z2239⟩,⟨(R u121 Z3046 121),(R (R Z7588 u28 28) u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,Z4494,Z638,Z638⟩,⟨(R u1 Z1666 1),Z5497,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2384 126),(R Z7002 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,Z7732,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),Z4958,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,Z5670,Z1838,Z1838⟩,⟨(R u121 Z2547 121),(R (R Z7158 u40 40) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7826 u40 40),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),(R Z4989 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1863,Z5761,Z1863,Z1863⟩,⟨Z2632,Z7244,Z2632,Z2632⟩⟩,⟨⟨Z268,Z4063,Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5136 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6772,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7448 u28 28) u40 40),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R Z436 u74 74),Z4345,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1387,Z5290,Z1387,Z1387⟩,⟨(R u76 Z2272 76),(R (R Z6892 u31 31) u74 74),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3121 u122 122),(R Z7625 u40 40),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z682,Z4614,Z682,Z682⟩,⟨(R u102 Z1744 102),Z5549,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2431,(R Z7045 u74 74),Z2431,Z2431⟩,⟨Z3470,(R Z7753 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z971,Z5030,Z971,Z971⟩,⟨(R u117 Z1911 117),Z5805,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2656,Z7274,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),(R Z4123 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R Z5173 u84 84),Z1182,Z1182⟩,⟨(R (R Z2185 u74 74) u122 122),Z6816,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2937 57),(R Z7480 u40 40),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z535,Z4414,Z535,Z535⟩,⟨Z1487,(R Z5436 u96 96),Z1487,Z1487⟩,⟨(R u76 Z2288 76),(R Z6922 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3319,(R (R Z7688 u28 28) u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z736 71),Z4688,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1771,(R Z5593 u96 96),Z1771,Z1771⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7092 u74 74),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3521,(R Z7772 u31 31),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),(R Z5067 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),(R Z6497 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2675,(R Z7338 u40 40),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z5227,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,(R Z6849 u31 31),Z2223,Z2223⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),(R Z4447 u96 96),(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5474,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2346 u125 125),(R Z6954 u40 40),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,Z7710,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z785 76),(R Z4924 u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1816,(R Z5630 u96 96),Z1816,Z1816⟩,⟨Z2502,(R (R (R Z7128 u28 28) u31 31) u74 74),Z2502,Z2502⟩,⟨Z3596,Z7801,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3879,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1097,(R Z5110 u84 84),Z1097,Z1097⟩,⟨(R u102 Z2057 102),(R Z6741 u74 74),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z2716 u84 84),(R Z7406 u40 40),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4231,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5252,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2243,Z6870,Z2243,Z2243⟩,⟨(R u121 Z3059 121),(R (R Z7592 u28 28) u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,Z4507,Z647,Z647⟩,⟨(R u65 Z1694 65),(R Z5512 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7007 u31 31),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3422,(R (R (R Z7736 u28 28) u31 31) u40 40),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R Z4966 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,Z5675,Z1846,Z1846⟩,⟨Z2560,(R (R Z7165 u40 40) u74 74),Z2560,Z2560⟩,⟨Z3651,Z7830,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z4995,Z922,Z922⟩,⟨Z1868,Z5768,Z1868,Z1868⟩,⟨Z2640,(R Z7249 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u102 Z286 102),Z4082,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1145 7),(R Z5151 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6786,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7452 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4363,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1392,Z5301,Z1392,Z1392⟩,⟨Z2276,(R (R Z6896 u40 40) u74 74),Z2276,Z2276⟩,⟨(R u62 Z3193 62),Z7631,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4631,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u102 Z1751 102),Z5560,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2449,(R Z7050 u74 74),Z2449,Z2449⟩,⟨Z3491,(R (R Z7759 u28 28) u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z977,Z5037,Z977,Z977⟩,⟨(R u102 Z1955 102),Z5821,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2660,(R Z7283 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z316 7),(R Z4135 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1191 56),(R Z5209 u96 96),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2189,(R Z6830 u31 31),Z2189,Z2189⟩,⟨(R u57 Z2945 57),Z7488,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4424 u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5444,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2310,(R Z6927 u40 40),Z2310,Z2310⟩,⟨Z3323,(R Z7693 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),(R Z4904 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5610 u96 96),Z1788,Z1788⟩,⟨Z2486,(R Z7099 u74 74),Z2486,Z2486⟩,⟨Z3531,(R Z7779 u31 31),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z5090 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z6557 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2681,(R (R Z7357 u28 28) u40 40),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z333 71),(R Z4183 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5235 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2230,Z6856,Z2230,Z2230⟩,⟨(R u57 Z3021 57),(R Z7559 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,(R Z4462 u96 96),Z620,Z620⟩,⟨Z1620,Z5481,Z1620,Z1620⟩,⟨(R u62 Z2354 62),(R Z6973 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,Z7717,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z797 76),Z4931,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1821,(R Z5638 u96 96),Z1821,Z1821⟩,⟨Z2507,(R (R Z7141 u31 31) u74 74),Z2507,Z2507⟩,⟨Z3616,(R Z7810 u40 40),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3883,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1101,(R (R Z5118 u84 84) u96 96),Z1101,Z1101⟩,⟨(R u102 Z2071 102),(R Z6745 u74 74),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2761 117),Z7416,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4247,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1367 u31 31),Z5269,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2248,(R Z6877 u40 40),Z2248,Z2248⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7596 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z653,Z4566,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5516 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z7016,Z2402,Z2402⟩,⟨Z3428,(R (R Z7740 u28 28) u31 31),Z3428,Z3428⟩⟩,⟨⟨Z859,Z4971,Z859,Z859⟩,⟨Z1850,Z5682,Z1850,Z1850⟩,⟨Z2584,(R Z7172 u74 74),Z2584,Z2584⟩,⟨Z3665,(R Z7834 u40 40),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7847 u40 40),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),(R Z4979 u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1856,Z5693,Z1856,Z1856⟩,⟨(R Z2610 u122 122),(R Z7210 u40 40),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5125 u84 84) u96 96),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7437,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4322,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,Z5277,Z1374,Z1374⟩,⟨Z2259,(R Z6885 u74 74),Z2259,Z2259⟩,⟨Z3114,(R Z7613 u40 40),Z3114,Z3114⟩⟩,⟨⟨Z665,Z4590,Z665,Z665⟩,⟨Z1728,Z5525,Z1728,Z1728⟩,⟨(R u63 Z2415 63),Z7023,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3446,(R Z7745 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z5014,Z943,Z943⟩,⟨(R (R Z1895 u38 38) u53 53),Z5790,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z2646,(R Z7256 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u102 Z291 102),Z4098,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1165 71),(R Z5160 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2154,(R Z6796 u28 28),Z2154,Z2154⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z7460 u31 31),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4382,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,Z5424,Z1447,Z1447⟩,⟨(R u76 Z2281 76),(R Z6908 u31 31),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7654 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4654,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1757 102),Z5575,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2454,(R (R Z7072 u28 28) u74 74),Z2454,Z2454⟩,⟨Z3505,(R Z7764 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z5058 u84 84),Z989,Z989⟩,⟨(R u102 Z1965 102),Z5841,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2665,Z7292,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R Z4144 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1202 56),Z5215,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2210,(R (R Z6839 u28 28) u31 31),Z2210,Z2210⟩,⟨(R u121 Z2956 121),Z7505,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4435 u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 Z1515 62),Z5449,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2321 u61 61),(R Z6936 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,(R Z7699 u31 31),Z3339,Z3339⟩⟩,⟨⟨Z758,(R Z4912 u84 84),Z758,Z758⟩,⟨Z1794,(R Z5618 u96 96),Z1794,Z1794⟩,⟨Z2491,(R Z7106 u74 74),Z2491,Z2491⟩,⟨Z3575,(R (R Z7789 u31 31) u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R Z5097 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6727,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2694,(R Z7378 u40 40),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z339 7),Z4214,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5241 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z6863,Z2236,Z2236⟩,⟨(R u57 Z3032 57),(R Z7583 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,Z4482,Z631,Z631⟩,⟨(R (R Z1632 u28 28) u64 64),Z5489,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2377 126),Z6990,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7725 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),Z4954,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z5665,Z1832,Z1832⟩,⟨(R u121 Z2541 121),(R Z7154 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7823 u40 40),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z907 90),(R Z4984 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1860,Z5755,Z1860,Z1860⟩,⟨Z2619,(R Z7222 u40 40),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4051 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5131 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z6760,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,(R (R Z7444 u28 28) u31 31),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4338,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5285,Z1379,Z1379⟩,⟨Z2269,(R Z6889 u74 74),Z2269,Z2269⟩,⟨(R Z3118 u122 122),(R Z7618 u40 40),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z675,Z4598,Z675,Z675⟩,⟨(R u102 Z1739 102),Z5543,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2423,(R Z7029 u40 40),Z2423,Z2423⟩,⟨Z3456,(R Z7750 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5024,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1902 102),Z5797,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2651,(R Z7264 u31 31),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z4114,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5167 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6807,Z2164,Z2164⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z7472,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4396,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1472 u61 61),(R Z5433 u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2285,Z6919,Z2285,Z2285⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7674,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4675,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1767,(R Z5590 u96 96),Z1767,Z1767⟩,⟨Z2467,(R Z7082 u74 74),Z2467,Z2467⟩,⟨Z3512,(R Z7768 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z996 u28 28),(R Z5064 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6309 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u56 Z2671 56),(R Z7302 u40 40),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5222 u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2217,(R Z6846 u28 28),Z2217,Z2217⟩,⟨(R u121 Z2963 121),Z7520,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R Z4442 u96 96),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1591,Z5467,Z1591,Z1591⟩,⟨(R Z2342 u125 125),Z6942,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z7705,Z3353,Z3353⟩⟩,⟨⟨(R Z779 u12 12),(R Z4919 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1813,(R Z5625 u96 96),Z1813,Z1813⟩,⟨Z2499,(R (R Z7123 u40 40) u74 74),Z2499,Z2499⟩,⟨Z3593,(R Z7796 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,(R Z5105 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z6735 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2713 u120 120),(R Z7390 u40 40),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4223,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5249,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2240,Z6867,Z2240,Z2240⟩,⟨(R u121 Z3047 121),(R Z7589 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z641,Z4495,Z641,Z641⟩,⟨(R u1 Z1672 1),Z5501,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),(R Z7003 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R (R Z7733 u28 28) u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),Z4959,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1842,Z5672,Z1842,Z1842⟩,⟨(R u121 Z2548 121),(R Z7160 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7827,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),Z4992,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,Z5762,Z1864,Z1864⟩,⟨Z2634,Z7246,Z2634,Z2634⟩⟩,⟨⟨(R Z269 u38 38),Z4067,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),(R Z5148 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R Z6774 u40 40),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7449 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z447,Z4348,Z447,Z447⟩,⟨Z1388,Z5292,Z1388,Z1388⟩,⟨Z2273,(R Z6893 u74 74),Z2273,Z2273⟩,⟨(R Z3123 u122 122),(R Z7626 u40 40),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z687,Z4615,Z687,Z687⟩,⟨Z1746,Z5554,Z1746,Z1746⟩,⟨Z2438,(R Z7046 u74 74),Z2438,Z2438⟩,⟨Z3471,(R (R Z7754 u28 28) u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,Z5031,Z973,Z973⟩,⟨(R u117 Z1914 117),Z5809,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2657,Z7276,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z312 7),(R Z4124 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1183,(R Z5178 u84 84),Z1183,Z1183⟩,⟨(R (R Z2186 u74 74) u122 122),Z6822,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2939 57),(R Z7481 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,Z4415,Z545,Z545⟩,⟨Z1490,(R Z5437 u96 96),Z1490,Z1490⟩,⟨Z2289,(R Z6923 u31 31),Z2289,Z2289⟩,⟨Z3320,(R Z7689 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z739 71),Z4702,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,(R Z5596 u96 96),Z1773,Z1773⟩,⟨Z2481,(R Z7094 u74 74),Z2481,Z2481⟩,⟨Z3525,(R Z7774 u31 31),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R Z1049 u53 53),(R Z5068 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),Z6521,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2677 56),(R Z7348 u40 40),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5228,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2224,(R (R Z6851 u31 31) u40 40),Z2224,Z2224⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7532 u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z599,(R Z4448 u96 96),Z599,Z599⟩,⟨(R (R Z1603 u96 96) u127 127),Z5475,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2347 u125 125),(R Z6961 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,(R Z7713 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z788,Z4925,Z788,Z788⟩,⟨Z1817,(R Z5632 u96 96),Z1817,Z1817⟩,⟨Z2503,(R (R Z7130 u28 28) u74 74),Z2503,Z2503⟩,⟨Z3613,Z7802,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3880,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1098,(R Z5113 u84 84),Z1098,Z1098⟩,⟨(R u102 Z2058 102),(R Z6742 u74 74),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7410,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4232,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5253,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2244,(R Z6874 u40 40),Z2244,Z2244⟩,⟨(R u121 Z3060 121),(R Z7593 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z649,Z4508,Z649,Z649⟩,⟨(R u65 Z1695 65),(R Z5513 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),(R Z7008 u31 31),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,(R (R Z7737 u28 28) u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),Z4967,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,Z5678,Z1847,Z1847⟩,⟨Z2576,(R Z7167 u74 74),Z2576,Z2576⟩,⟨Z3656,Z7831,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4996,Z926,Z926⟩,⟨Z1869,Z5769,Z1869,Z1869⟩,⟨Z2642,(R Z7250 u28 28),Z2642,Z2642⟩⟩,⟨⟨Z287,Z4086,Z287,Z287⟩,⟨(R u7 Z1148 7),(R Z5152 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R Z6788 u40 40),Z2136,Z2136⟩,⟨(R u56 Z2879 56),(R Z7454 u31 31),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4364,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5305,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2277 76),(R Z6897 u74 74),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7636,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4643,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1752,Z5564,Z1752,Z1752⟩,⟨(R Z2450 u127 127),(R (R Z7058 u28 28) u74 74),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3498,(R (R Z7760 u28 28) u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5040,Z980,Z980⟩,⟨(R u102 Z1957 102),Z5823,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2661,(R Z7284 u40 40),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z317 7),(R Z4136 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,Z5210,Z1193,Z1193⟩,⟨Z2194,Z6832,Z2194,Z2194⟩,⟨(R u57 Z2946 57),Z7490,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4430 u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5445,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2316 u61 61),Z6928,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3324,(R Z7694 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z746 71),(R Z4906 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R Z5611 u96 96),Z1789,Z1789⟩,⟨Z2487,(R Z7100 u74 74),Z2487,Z2487⟩,⟨Z3533,(R Z7780 u31 31),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5092 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R Z6589 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2682,(R (R Z7365 u31 31) u40 40),Z2682,Z2682⟩⟩,⟨⟨Z334,Z4195,Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5237 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2232,(R Z6858 u40 40),Z2232,Z2232⟩,⟨(R u57 Z3022 57),(R Z7568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,(R Z4463 u96 96),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5482,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2358 62),Z6976,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,(R Z7718 u40 40),Z3382,Z3382⟩⟩,⟨⟨Z799,Z4932,Z799,Z799⟩,⟨Z1822,(R Z5641 u96 96),Z1822,Z1822⟩,⟨(R u57 Z2509 57),(R (R Z7143 u31 31) u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,Z7813,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3884,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1102,(R (R Z5119 u84 84) u96 96),Z1102,Z1102⟩,⟨Z2074,(R Z6746 u74 74),Z2074,Z2074⟩,⟨(R u117 Z2764 117),(R Z7418 u40 40),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,Z5270,Z1368,Z1368⟩,⟨Z2250,Z6878,Z2250,Z2250⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7598 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z654,Z4570,Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5519 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2404 63),(R Z7017 u40 40),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3430,(R Z7741 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z864,Z4972,Z864,Z864⟩,⟨Z1851,Z5685,Z1851,Z1851⟩,⟨Z2586,(R Z7192 u28 28),Z2586,Z2586⟩,⟨Z3670,(R Z7843 u40 40),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34739 ok34739)
