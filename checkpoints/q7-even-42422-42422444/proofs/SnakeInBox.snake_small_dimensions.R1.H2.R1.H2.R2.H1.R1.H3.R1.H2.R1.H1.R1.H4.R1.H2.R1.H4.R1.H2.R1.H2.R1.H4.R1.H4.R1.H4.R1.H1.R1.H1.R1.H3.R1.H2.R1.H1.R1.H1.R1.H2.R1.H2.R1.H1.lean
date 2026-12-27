import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36070 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539321) (lf 7453223284083444187168) (lf 155653)) (node (lf 55528894275589) (lf 102261695397916) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503909071) (lf 123157785346106) (lf 15503909071) (lf 15503909071)) (node (lf 16712016101) (lf 1130493677161185312) (lf 16712016101) (lf 16712016101))) (node (node (lf 80999653353768227677749252) (lf 1116992772475125814) (lf 104465013653546) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 963864884029227052) (lf 3288703019) (lf 3288703019)) (node (lf 16040730831) (lf 117654858416200) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 1130525564072607792) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295441541) (lf 868363) (lf 936856480538820676) (lf 14295441541)) (node (lf 12282388643) (lf 1116991671688036404) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 119861129461846) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 91268592222216) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 112160387203096) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 954863183674900534) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287299617) (lf 1103475376321282056) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408193) (lf 8781587004781436207116) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 1008889888743620632) (lf 8191210140623480274976) (lf 1597587)) (node (lf 8412526040113556504708) (lf 112157300195356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532535098123517960) (lf 12885491776) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61030076833839) (lf 1130500274499485732) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 1116994970222804999) (lf 11811881008) (lf 81605370723245044590002182)) (node (lf 846773498580074636) (lf 117659287601196) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085556881) (lf 136347495776328) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056413) (lf 16846274670) (lf 2056413) (lf 2056413))) (node (node (lf 118207768879251) (lf 83571339657240) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578662) (lf 9150566944242804670516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 8412724223781565628506) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391773) (lf 7231979435594699227144) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 119856968712216) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 1008906380545622070) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 1103512759717183496) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342673) (lf 765694405930991638) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 819749699509993516) (lf 104464611000356) (lf 13221601413)) (node (lf 11208532105) (lf 123153758814236) (lf 11208532105) (lf 11208532105)) (node (lf 981897982089117834) (lf 119859653066816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007267) (lf 1130507971215212582) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 1138760) (lf 127556100358206) (lf 5435957261)) (node (lf 11745452199) (lf 7084369478396991160372) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 125358016593996) (lf 14430134419) (lf 14430134419)) (node (lf 17248821441) (lf 1130525565817438282) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056276323049494) (lf 810731504266543128) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1414162721943142426) (lf 7527109351664846848054) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 9150612004428334268512) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 675616915825278988) (lf 3309863) (lf 3309863))) (node (node (lf 87045020344130017658339344) (lf 1116976278928293912) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5570650179) (lf 8412580091001303466042) (lf 5570650179) (lf 5570650179)) (node (lf 13134550210374361710628) (lf 134699570364428) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3539291) (lf 87971265249306) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10268778629) (lf 12080021511) (lf 111061815083046) (lf 10268778629)) (node (lf 58827831877675) (lf 8412535047308448284716) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 1116998269160849472) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253))) (node (node (lf 14027202705) (lf 14630871130) (lf 130855843250256) (lf 14027202705)) (node (lf 12953460909) (lf 864790089333997620) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 8412724220483030745172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 630578720528236552) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 837753102030815256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 8412580088802280210486) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195735) (lf 15435907174) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 7453277316283856453644) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 98964502642716) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 918836587021303866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1130525562327777302) (lf 16577798375) (lf 16577798375)) (node (lf 3506539) (lf 111061009776666) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 93469226123296) (lf 286739)) (node (lf 12148056227) (lf 105557948629020) (lf 12148056227) (lf 12148056227)) (node (lf 15436792014) (lf 9150611983537613340730) (lf 15436792014) (lf 15436792014)) (node (lf 7181262891) (lf 16442982432) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552868493) (lf 102263910105146) (lf 127554758180906) (lf 112711552868493)) (node (lf 3288703013) (lf 7822338316140471222316) (lf 3288703013) (lf 3288703013)) (node (lf 1958095) (lf 1008926169741606984) (lf 1958095) (lf 1958095)) (node (lf 1693419988264484952) (lf 16845881406) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 116558434287748) (lf 16643981323) (lf 936859779073704010) (lf 116558434287748)) (node (lf 6863008549520194945170) (lf 8265060178308352278580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 1008923971389489238) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 7010555456314998652936) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 954846691000483864) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 963870382929657910) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401054597152) (lf 16442785800) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 84672461881366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 100064886702108) (lf 8191264183819008819232) (lf 872488965)) (node (lf 10847144912192639614982) (lf 14227767324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033081278531) (lf 918839884214009920) (lf 50033081278531) (lf 50033081278531)) (node (lf 16040902862) (lf 1103489671851704356) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 102263910547514) (lf 7453340386469849055280) (lf 1695889)) (node (lf 4228259887) (lf 123156845821996) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 8265096220299510841420) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 138001460691006) (lf 2105533) (lf 2105533))) (node (node (lf 118209782145171) (lf 9150359763266782461976) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 9150593965840568942644) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287405265141786) (lf 1008926171754922074) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 882780299661443080) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 8486511163792654336024) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 1035927976967716918) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 111060741341206) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 94567328989228) (lf 130852890460196) (lf 73735)) (node (lf 15637733513) (lf 126452293746716) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921869) (lf 1008911876761583680) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 1103496269055787046) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 981901276328181844) (lf 13154058308) (lf 3288604689)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 13691076684) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 1130525566220091472) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 7527091320773662916632) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150619963546) (lf 8264979114614571089974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034767) (lf 15033253984) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260715) (lf 693631314334793740) (lf 3260715) (lf 3260715))) (node (node (lf 106113677910169) (lf 819754091852234780) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 864793391492759610) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 1130488178931875862) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342687) (lf 720660608680460314) (lf 3342687) (lf 3342687)))) (node (node (node (lf 106507) (lf 98965375664180) (lf 127554489745446) (lf 106507)) (node (lf 90068884532267569981440010) (lf 7084387488397454164012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990904631520952460) (lf 112157300195400) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 1130525563669954602) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269907) (lf 123154631311456) (lf 127558247841886) (lf 1269907)) (node (lf 864788446912544912) (lf 8265006135112823734324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577716439) (lf 9150593983432754987092) (lf 16577716439) (lf 16577716439)) (node (lf 3293449) (lf 7453160220494521352200) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 864774698452910104) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356211743) (lf 9150449851752004452406) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245099727) (lf 16643981418) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359035) (lf 111060070252556) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 981884780365135900) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 8043744288718243676218) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1130494776270176282) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 130852219371546) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 111061412429856) (lf 1138821)) (node (lf 12148121765) (lf 1026926274868150300) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 102263037968442) (lf 44535120437257) (lf 44535120437257)) (node (lf 876621) (lf 1130517866417356832) (lf 876621) (lf 876621))) (node (node (lf 7527046280383705464964) (lf 981886982677020730) (lf 855777393594843178) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 112161729380396) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 15033172040) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153058410315284712) (lf 16443375696) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 116560313385092) (lf 810731499300290584) (lf 1071967769371279434) (lf 116560313385092)) (node (lf 169328347856932) (lf 8043735278220454035508) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287234073) (lf 1026938371241181270) (lf 53332287234073) (lf 53332287234073)) (node (lf 3424537) (lf 104462731952136) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 8043744270026546003992) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327646) (lf 8265123229802647207990) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025113761) (lf 1103492968507588616) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162443) (lf 87970996813846) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 116557561364508) (lf 1071944679627096096) (lf 4630618117)) (node (lf 15503515811) (lf 119853881704476) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 954868681233039424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 134701180977188) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 12885426183) (lf 936845485422542896) (lf 1433759)) (node (lf 7449468971) (lf 9150611975841031946284) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 117661435084876) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936684220) (lf 1130534361105285182) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 963870386017198226) (lf 7527082313574408159256) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1107986125593821334) (lf 126455917625396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675162) (lf 126458467762266) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277089) (lf 8191264170624869285896) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732825) (lf 1008889887871205400) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305052832) (lf 100064014712886) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504007363) (lf 1130496974353940492) (lf 15504007363) (lf 15504007363)) (node (lf 3490135) (lf 130851950936086) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40133852209157) (lf 1116987274916986924) (lf 909817290588504100) (lf 40133852209157)) (node (lf 15637815433) (lf 1032220) (lf 15637815433) (lf 15637815433)) (node (lf 44535388872717) (lf 125357211287616) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 1130525563401519142) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 1026938372113596502) (lf 114362765934666) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 837768491569725492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330785989) (lf 8265105231896812109908) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260675) (lf 134705744511064) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 819738702179123224) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 102266795671606) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 1117015861346893920) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 738667310608580620) (lf 3244337) (lf 3244337))) (node (node (lf 123705863905425) (lf 918833285130780700) (lf 123705863905425) (lf 123705863905425)) (node (lf 1859779) (lf 1116994970222919738) (lf 1859779) (lf 1859779)) (node (lf 1099004218327990436) (lf 1130496975025029142) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 93468823470106) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155211) (lf 100064886849590) (lf 7674755353052736733222) (lf 1155211)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 1008922871206674504) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 16443113520) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 123153758814219) (lf 7674755366246876266558) (lf 12013723795)) (node (lf 3557187619) (lf 864790092957876276) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603593) (lf 126458065109076) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 84671522357256) (lf 3244301) (lf 3244301))) (node (node (lf 981886983751221386) (lf 954846689523990552) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705567) (lf 100062672257078) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708973726) (lf 1130480481410842632) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3506491) (lf 7231979437793722482700) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 1116992771199516700) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 963872583295090746) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908841) (lf 1130507970409906202) (lf 1908841) (lf 1908841)) (node (lf 3539315) (lf 8781505947684724785178) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204363) (lf 819738704393715736) (lf 130852622024736) (lf 1204363)) (node (lf 15369412773) (lf 105561572507676) (lf 15369412773) (lf 15369412773)) (node (lf 57730333810761) (lf 954868679756546112) (lf 57730333810761) (lf 57730333810761)) (node (lf 630829) (lf 1130534359092019232) (lf 630829) (lf 630829))) (node (node (lf 253969) (lf 102263910383674) (lf 1044928579018358826) (lf 253969)) (node (lf 846773498580123812) (lf 954857686116761644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396576851988690042896) (lf 15301640264) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754200461544) (lf 16846143582) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 84023517438318590189256710) (lf 1026904284635299864) (lf 8781650092559614853200) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 954862085505450036) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 1117010363385987158) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244315) (lf 9127526408) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 9150548914451132366872) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 9150566945342316298294) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 134699301928968) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342667) (lf 738672808166719510) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 1138716) (lf 765702102512386084) (lf 11074084997)) (node (lf 127005875298467) (lf 1035951066443415580) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 8412679173491640680512) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 1130496976098770982) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1116998270033264704) (lf 111063425695806) (lf 1187857)) (node (lf 11879702699) (lf 94566456573996) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1008918473831350348) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 1130534361507938372) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143619768329) (lf 8264952076524132401176) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 12080627764) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 14630764634) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 999873890375893000) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 10201415704) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231053472) (lf 864793387868880954) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7047258211) (lf 1130507969470382092) (lf 7047258211) (lf 7047258211)) (node (lf 3359067) (lf 8191264178321450680342) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 864790093830291508) (lf 96768163708966) (lf 9740205138888510980100)) (node (lf 127554490237064) (lf 810742498040643628) (lf 127554490237064) (lf 127554490237064)) (node (lf 112713566560397) (lf 12885770304) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 1130500274902138922) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1026940571136852058) (lf 130855440597066) (lf 11879456905)) (node (lf 1369129474381430800) (lf 8264979113515059462196) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1761367) (lf 9150548947436481200212) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 1130531064717836382) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 7084387477402337886232) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 7822284278442500816950) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 125352782151780) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 93467883945996) (lf 3391797) (lf 3391797))) (node (node (lf 1008894837821472912) (lf 1026919677798285340) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505183301) (lf 8265060181606887161914) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012188368994) (lf 1130507970141470742) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3359079) (lf 765696604954247194) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155085) (lf 1008906381418037302) (lf 96768432144426) (lf 1155085)) (node (lf 837765199679471754) (lf 9150449846254446313516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 1117009263874179144) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 1130514568956166192) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957907) (lf 15435874311) (lf 999903577189843006) (lf 12147957907)) (node (lf 12550840499) (lf 981883680853655604) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 14228111444) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 693629115311538184) (lf 3162383) (lf 3162383))) (node (node (lf 156132798865434) (lf 83569997840408) (lf 156132798865434) (lf 156132798865434)) (node (lf 96114251527134608856825886) (lf 8265060179407863906358) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 1103472077786349576) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 7674755338759085572108) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 918836583665713180) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 119859250413626) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66527500738633) (lf 137999044771866) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424633) (lf 8781587012478017601562) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 91270202834976) (lf 286725)) (node (lf 10773132750418740527108) (lf 12482723868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14362984642) (lf 9150593969139103825978) (lf 14362984642) (lf 14362984642)) (node (lf 136355080093924) (lf 1130494776672829472) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 100064014286859) (lf 111062083518506) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 94565114118188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 14362001480) (lf 1695947) (lf 1695947)) (node (lf 16577781943) (lf 1103509463866605616) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295670937) (lf 1138794) (lf 8191291225207982391364) (lf 14295670937)) (node (lf 12282388627) (lf 98964502806580) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 9150566962934502342742) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 7453232278088559411208) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 7896161310237346398232) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 116560447045686) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 1130496974085505032) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440961) (lf 999876089399148556) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 83572212875288) (lf 8560145022098342395936) (lf 1597603)) (node (lf 1368103) (lf 13690830876) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7822338327135587500096) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 16443015204) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 1116994970222805003) (lf 122057602613296) (lf 1187979)) (node (lf 1433647) (lf 981879283881033772) (lf 1433647) (lf 1433647)) (node (lf 123159329751244) (lf 8456585288) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056381) (lf 1130511271360757822) (lf 2056381) (lf 2056381))) (node (node (lf 100615985504407) (lf 774702703623634968) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578646) (lf 981883683269722164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 1008926170412744794) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 7453340364479616499720) (lf 3440925) (lf 3440925))) (node (node (lf 14966579355) (lf 9150566928849641881624) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 1026920777712959542) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214430625952) (lf 1130534357481406472) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375445) (lf 7453277321781414592534) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1351813) (lf 981879286095626284) (lf 111061680865316) (lf 1351813)) (node (lf 15637733541) (lf 125351439925276) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 9150566950839874437184) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 1103489671985922086) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 981896878281670732) (lf 130854635290686) (lf 2214731785)) (node (lf 12819226795) (lf 7527091336166825705524) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 1130531063375659082) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10330573015638421454856) (lf 6863008534118911098904) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015911211163) (lf 7822257256844736544822) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 1026943868799320160) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411))) (node (node (lf 87046200935750735069642768) (lf 94565113888796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6644392003) (lf 864793390150582330) (lf 6644392003) (lf 6644392003)) (node (lf 128108474425541) (lf 1130525561656688652) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244383) (lf 7010483408616565243930) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10268844169) (lf 12080021515) (lf 114360350015526) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 819749697295401004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769924) (lf 954875276826345544) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007221) (lf 1130517867088445482) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 1117012563684425818) (lf 14898937944) (lf 1204243)) (node (lf 11879686289) (lf 7527136372163099492404) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557713788950) (lf 8486511196778003169364) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211529) (lf 5682272789415183171592) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 7822284261949826400280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 8486367065097252634678) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 136354877866086) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 792710506137124876) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 837769590141796380) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 116560715481146) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257831) (lf 1130534358420930582) (lf 15638257831) (lf 15638257831)) (node (lf 3539307) (lf 114359544709146) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 96767761055776) (lf 548883)) (node (lf 15369281699) (lf 954868679756480540) (lf 15369281699) (lf 15369281699)) (node (lf 126458200178882) (lf 1026922978078392378) (lf 126458200178882) (lf 126458200178882)) (node (lf 61030076604459) (lf 16845635616) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 918836583665713159) (lf 130853293113386) (lf 112711552835717)) (node (lf 97318390292645) (lf 8265060173910305767468) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 14630469704) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 16443277380) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 116560313385106) (lf 16644137080) (lf 8191291228506517274698) (lf 116560313385106)) (node (lf 1482805) (lf 918833287144243252) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 123159664394326) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 7453277314084833198088) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 116558433779736) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 117659958689846) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025212113) (lf 16845438984) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227973) (lf 7453178242589612261398) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 102263909990428) (lf 8191291205416773091360) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 116556688949276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 112163071557696) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902830) (lf 1130514568150859812) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302667) (lf 954868683447631936) (lf 882802289893998640) (lf 1302667)) (node (lf 7449485359) (lf 9150593961442522431532) (lf 7449485359) (lf 7449485359)) (node (lf 123159329751184) (lf 954875278302806092) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007261) (lf 1130525565012131902) (lf 2007261) (lf 2007261))) (node (node (lf 118209782210711) (lf 6862999526919656341528) (lf 118209782210711) (lf 118209782210711)) (node (lf 855784546461073558) (lf 1008905281033994292) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066907) (lf 125358956118106) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 8191237149027105013768) (lf 3178785) (lf 3178785))) (node (node (lf 8191210140627843104918) (lf 1008889886529028120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744817) (lf 126456051843126) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 1130493675819008012) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 10067050518) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 11543085063) (lf 7231979450987862016036) (lf 188423)) (node (lf 11879620745) (lf 868380) (lf 11879620745) (lf 11879620745)) (node (lf 5167996997) (lf 123158187999296) (lf 5167996997) (lf 5167996997)) (node (lf 2023635) (lf 1130517866820010022) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 14227767307) (lf 122058944790596) (lf 5436088337)) (node (lf 16040583343) (lf 9150404814656219037748) (lf 16040583343) (lf 16040583343)) (node (lf 186922882998354) (lf 1117004865827848268) (lf 186922882998354) (lf 186922882998354)) (node (lf 3219847) (lf 1103512764549021776) (lf 3219847) (lf 3219847))) (node (node (lf 88520954929289) (lf 8264961083723387158552) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224218816401005428890) (lf 8412553067204515938358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 123153758896224) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 7453205258689818394636) (lf 3309867) (lf 3309867))) (node (node (lf 123705863954585) (lf 837768490630152220) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 1026922976333332538) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867797004484) (lf 1130491477466808342) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375457) (lf 91269800181786) (lf 3375457) (lf 3375457)))) (node (node (node (lf 221195) (lf 837769590141796359) (lf 130853024677926) (lf 221195)) (node (lf 96218878664867) (lf 7527109346167288709164) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989720716) (lf 13690830920) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147479) (lf 1103509463463952426) (lf 8121147479) (lf 8121147479))) (node (node (lf 1466515) (lf 15033171979) (lf 130856782774366) (lf 1466515)) (node (lf 1466419) (lf 8412580087702768582708) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 125358553464916) (lf 14967038103) (lf 14967038103)) (node (lf 3326217) (lf 675614716802023432) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 105563317338136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956087) (lf 864791192469504054) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245099679) (lf 1032298) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391803) (lf 9395961868) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 1035927976698888220) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 963872581952913466) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1130496975293464602) (lf 16040911015) (lf 16040911015)) (node (lf 3359091) (lf 7453340374375221149722) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 10738139168) (lf 1204357)) (node (lf 11611185285) (lf 105560230330396) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 136351925076026) (lf 57730333745221) (lf 57730333745221)) (node (lf 876589) (lf 137999447425056) (lf 876589) (lf 876589))) (node (node (lf 918828891648401546) (lf 1008908580441292858) (lf 909820589123387434) (lf 918828891648401546)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1117015860944044104) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284712) (lf 16846028880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 837753097467166744) (lf 999913472794493008) (lf 1237015)) (node (lf 20669964324) (lf 8265096207105371308084) (lf 20669964324) (lf 20669964324)) (node (lf 66526963769369) (lf 126458199326806) (lf 66526963769369) (lf 66526963769369)) (node (lf 3490073) (lf 107761266884616) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 8265105198911463276568) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299262110) (lf 8486484158687564480566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490593) (lf 1130514566271811592) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195211) (lf 7453205264187376533526) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 119856096296988) (lf 91270471270436) (lf 4630814725)) (node (lf 12282355879) (lf 14630469660) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918090) (lf 116561118134336) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1130525563267301412) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 12885426187) (lf 999895880608448560) (lf 1695903)) (node (lf 4228243495) (lf 126455380754476) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 119860458373196) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 1103496271069052996) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870386419859607) (lf 7822230218754297856024) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1107989974220062870) (lf 1035926878798266420) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029609626) (lf 14630600794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178789) (lf 8781559980984648679432) (lf 3178789) (lf 3178789))) (node (node (lf 53328528777241) (lf 125354526933016) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231151792) (lf 136351656640566) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504007331) (lf 1130500272888872972) (lf 15504007331) (lf 15504007331)) (node (lf 3178841) (lf 7453340372176197894166) (lf 3178841) (lf 3178841)))) (node (node (node (lf 40133852274697) (lf 94567329153068) (lf 999889283538681892) (lf 40133852274697)) (node (lf 96768164659336) (lf 136347898544156) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436448781) (lf 9150611986836148224064) (lf 5436448781) (lf 5436448781)) (node (lf 2056371) (lf 1103509463195516966) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 14362001419) (lf 13556711498) (lf 11879456909)) (node (lf 1369129474381430828) (lf 7527109350565335220276) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916741) (lf 8412679184486756958292) (lf 14295916741) (lf 14295916741)) (node (lf 3293443) (lf 134706147213400) (lf 3293443) (lf 3293443))) (node (node (lf 50029859676187) (lf 100065759117336) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 9150422830154240180278) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 126459138850916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 8560027917512914272268) (lf 3260721) (lf 3260721))) (node (node (lf 123708011454617) (lf 954862082686615580) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235375299) (lf 102263037689914) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867796758692) (lf 1130500273559961622) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3514795) (lf 7010528444612839030810) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1269899) (lf 918834388870463542) (lf 909818390100131878) (lf 1269899)) (node (lf 783720904639398026) (lf 837764097147093036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1026937269984591944) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 16845766704) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 15301640199) (lf 909831584239665214) (lf 14161207443)) (node (lf 3557187603) (lf 918833285130944564) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 14227947604) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 7010456377123196321800) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 963853888912949272) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216672815) (lf 12214403126) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708908190) (lf 1130485978969063432) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 7453340366678639755276) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 100064014286876) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 8265123232001670463546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 1130511268944838682) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 7674755346455666966554) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 837753102903230488) (lf 7453340377673756033056) (lf 1335435)) (node (lf 15369281669) (lf 7114129436) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 963875879145504832) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 1103473179177041956) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 12482723847) (lf 104465416306736) (lf 385041)) (node (lf 792728653582860428) (lf 116559775957036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 1117018059967332424) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056411) (lf 16443572328) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279848181766) (lf 83569997479960) (lf 1071978764487606360) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (node (lf 103972048137830297449857048) (lf 136353804124246) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277083) (lf 122054918258696) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 963853891597418520) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 981884782781349942) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714698912) (lf 137997836812296) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178833) (lf 91269531746326) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 136348770959388) (lf 8560054952304818077732) (lf 13221568645)) (node (lf 127005875364007) (lf 123152416636956) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 117660629778496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 1130500274633703462) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 105561572507659) (lf 114361960628286) (lf 1140957193)) (node (lf 11879702695) (lf 136350985551916) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 123158993305676) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884026638398) (lf 1130517869235929162) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 48930482233367) (lf 8412526029114077249560) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414164371814629418) (lf 1116991672091082804) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 1117012562812010586) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 1044909887320686600) (lf 3211559) (lf 3211559))) (node (node (lf 35736342700049) (lf 1116976278525526040) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620096835744) (lf 7822284280641524072506) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7047258149) (lf 1130514566540247052) (lf 7047258149) (lf 7047258149)) (node (lf 3391835) (lf 8781559988681230073878) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205143286557491204) (lf 981883684142137396) (lf 7453277330577507614758) (lf 9740205143286557491204)) (node (lf 127555161342088) (lf 98967589650476) (lf 127555161342088) (lf 127555161342088)) (node (lf 121510062301381) (lf 105561572851776) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224480056518695862450) (lf 16443064362) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940553) (lf 119853881704455) (lf 13959364688) (lf 14026940553)) (node (lf 11879702701) (lf 102266661453876) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721043) (lf 119860995244116) (lf 52232775721043) (lf 52232775721043)) (node (lf 3514795) (lf 1130534363252768862) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 837753098406936600) (lf 50031738707987) (lf 50031738707987)) (node (lf 864795044787683500) (lf 7896071254737473241142) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 105785658228184424664121374) (lf 136354743648356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 7453250294686092181516) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880453079192) (lf 1035926877187244060) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 8486421110491804434490) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 1130514567211335702) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3457383) (lf 7453277323980437848090) (lf 3457383) (lf 3457383)))) (node (node (node (lf 24740152582149) (lf 100064887128118) (lf 7453277332776530870314) (lf 24740152582149)) (node (lf 1417261) (lf 864785694911365164) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 116556688949320) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 1130517867491098672) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441555) (lf 15435874315) (lf 1044939574134636606) (lf 14295441555)) (node (lf 12148170915) (lf 1008905279020531764) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 1117009264277127252) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 87970057289736) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 10201137176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96114251527134608588390430) (lf 8486421108292781178934) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018385) (lf 1130493675550572552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 909804096448970764) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 954865381221548060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101699) (lf 9150566947541339553850) (lf 14430101699) (lf 14430101699)) (node (lf 136904835916005) (lf 1130525562596212762) (lf 136904835916005) (lf 136904835916005)) (node (lf 3449251) (lf 999883785980543002) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 7453232291282698944544) (lf 548869)) (node (lf 10773348923200854310916) (lf 1116994970222805020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15436726466) (lf 1008908579568877626) (lf 15436726466) (lf 15436726466)) (node (lf 7449960523) (lf 1130496975696117792) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 100064887291958) (lf 114360618450986) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 11543314476) (lf 3020251149) (lf 3020251149)) (node (lf 14966972619) (lf 1117010363385823304) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 1130534360165761072) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670917) (lf 136348770959466) (lf 1044942872669519940) (lf 14295670917)) (node (lf 12550824099) (lf 7896125296833490157620) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 981902374967394390) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 93467615510536) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 8265096191712208519192) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 954863185017077814) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315872) (lf 1103478674856214536) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506497) (lf 1044912086343942156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 873787397950750852) (lf 94567328481308) (lf 7674755349754201849888) (lf 873787397950750852)) (node (lf 10846928735012479320070) (lf 112158642372636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081294923) (lf 8265060184905422045248) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324271) (lf 16845668388) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302673) (lf 1116994971498381370) (lf 127555160834096) (lf 1302673)) (node (lf 3288719403) (lf 119858310889516) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 16643981384) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 1130514569895690302) (lf 2105589) (lf 2105589))) (node (node (lf 118208171548823) (lf 7822194189957278826520) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841239) (lf 8412724202890844700724) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 123159932829786) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473693) (lf 855758701897170952) (lf 3473693) (lf 3473693))) (node (node (lf 12819095703) (lf 981868290106933272) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 125356540198966) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 1130485979237498892) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 792716003695263766) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1613957) (lf 1035922481624170540) (lf 11006574628) (lf 1613957)) (node (lf 11879637129) (lf 15301640220) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 981890280339488832) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 1130511269750145062) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 13690830859) (lf 111063828348996) (lf 3288473609)) (node (lf 16040452267) (lf 8043600170231632674868) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 126457528238156) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 1130534361910591562) (lf 3162371) (lf 3162371))) (node (node (lf 1261056276323049480) (lf 7084369463003828371480) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 9224227824150620029098) (lf 7896044233139708969014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1035951066711900256) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 84671790792716) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972919820304) (lf 11543085084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 128108474425509) (lf 1103509461450686476) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277151) (lf 7453205266386399789082) (lf 3277151) (lf 3277151)))) (node (node (node (lf 83572548509828) (lf 12080734260) (lf 11140792358) (lf 83572548509828)) (node (lf 90068884478223274941366282) (lf 100067101294636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 1008918473160097864) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 134701583630378) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 119855223881739) (lf 15570108504) (lf 1812127763)) (node (lf 106114751766673) (lf 7822284277342989189172) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038163) (lf 1008922871877861460) (lf 14967038163) (lf 14967038163)) (node (lf 3227913) (lf 6493929528659879837704) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820755) (lf 8412580072309605793816) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956091) (lf 864791191127326774) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 15436071014) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 8560081960708442816524) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 864791188308672540) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 9150539925943575281722) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 1130491477735243802) (lf 16040911075) (lf 16040911075)) (node (lf 3244399) (lf 10335485978) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 7453277327278972731424) (lf 548899)) (node (lf 99517413499043) (lf 981890277923356700) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852101) (lf 12483117114) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355938164155175485482) (lf 1130507970812559392) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 774698310208405636) (lf 918836587893719098) (lf 7231979454286396899370) (lf 774698310208405636)) (node (lf 97318390292621) (lf 8412634126500250615852) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 119855223881800) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 16443326538) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 954862087250788484) (lf 1032203) (lf 8781587038866296668234) (lf 954862087250788484)) (node (lf 169328347856932) (lf 112162266251316) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426865689) (lf 9150593984532266614870) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 792708307113869320) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 9150539907251877609496) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 9150548930943806783542) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212065) (lf 1130507969201946632) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342661) (lf 693636811892932630) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 105562444922908) (lf 8781587015776552484896) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 117654858416156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 7896161332227578953792) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040706222) (lf 1103496268921569316) (lf 16040706222) (lf 16040706222))) (node (node (lf 1433739) (lf 981890281211904064) (lf 909823887658270768) (lf 1433739)) (node (lf 3154468903) (lf 1026915280154820652) (lf 3154468903) (lf 3154468903)) (node (lf 123159329734800) (lf 116561923440716) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007229) (lf 1103509464806129726) (lf 2007229) (lf 2007229))) (node (node (lf 819742003801809042) (lf 7084360455804573614104) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1107989974220161190) (lf 125356405981236) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245001371) (lf 1026940570264436826) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7674755336560062316552) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 123155503644696) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 1035927978309894198) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 1103473177566429196) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 122055857782806) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 11543085067) (lf 7453340379872779288612) (lf 319495)) (node (lf 15637815461) (lf 8456585244) (lf 15637815461) (lf 15637815461)) (node (lf 42336231399437) (lf 1008911878103760960) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 134701315194918) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 116556688949259) (lf 127556503011396) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 819754096684089396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 186922681647172) (lf 136353133035596) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227907) (lf 1130534362313244752) (lf 3227907) (lf 3227907))) (node (node (lf 10805780617) (lf 8412535036313332006936) (lf 10805780617) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 8486340043499488362550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034719) (lf 136354475212896) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178801) (lf 720652912099065868) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454623) (lf 864790088797028380) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663171) (lf 102261695512634) (lf 1663171) (lf 1663171)) (node (lf 1099005867797004452) (lf 1130493676490096662) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408225) (lf 7453232287984164061210) (lf 3408225) (lf 3408225)))) (node (node (node (lf 352267) (lf 837769595577647158) (lf 7231979452087373643814) (lf 352267)) (node (lf 102816082665643) (lf 8043618180232095678508) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 1117004865827602504) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1130531061228175402) (lf 8121147447) (lf 8121147447))) (node (node (lf 1728659) (lf 15033524320) (lf 130857453863016) (lf 1728659)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 9150611997831264501844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178765) (lf 5903651732698609958920) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 864774699795087384) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576148511) (lf 918834384642572342) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708973774) (lf 16644030584) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440955) (lf 127552744914956) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 100062672109596) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 117660227125306) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 1130500273828397082) (lf 16577781927) (lf 16577781927)) (node (lf 3391859) (lf 855768597501820954) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 122056528871456) (lf 1335429)) (node (lf 15369347237) (lf 12885426204) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 12483280954) (lf 48933166948361) (lf 48933166948361)) (node (lf 827469) (lf 1130525562998865952) (lf 827469) (lf 827469))) (node (node (lf 918828891447050372) (lf 1026922978950807610) (lf 8191291210914331230250) (lf 918828891447050372)) (node (lf 103915728511117) (lf 918828890439909420) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 123153758814280) (lf 53331750363153) (lf 53331750363153)) (node (lf 140754200477940) (lf 2007128) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 47832447000599) (lf 83567715778584) (lf 1044949469739286608) (lf 47832447000599)) (node (lf 12148170917) (lf 116560312827956) (lf 12148170917) (lf 12148170917)) (node (lf 66526426767385) (lf 1035945570495938646) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 111059801817096) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 8412679151501408124952) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 981884781439172662) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890896033) (lf 1103496267042521096) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244363) (lf 720658409657204758) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 125353654517788) (lf 7453232293481722200100) (lf 9463472261)) (node (lf 15503581351) (lf 119855223881756) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 9150539929242110165056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1103509463061299236) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 12886040640) (lf 1071953475720118320) (lf 1695919)) (node (lf 7449468967) (lf 11543593004) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 981896877409255500) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 134703328460868) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963870386419851410) (lf 7896017195049270280216) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 12080463924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 119855224012890) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 936823495189987336) (lf 3195173) (lf 3195173))) (node (node (lf 35736342732817) (lf 1026904286380720152) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027620231151776) (lf 12214845494) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1035953273856082082) (lf 16442818572) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277145) (lf 855766398478565398) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9739988966106397196292) (lf 819754097556504628) (lf 93469628776486) (lf 9739988966106397196292)) (node (lf 127555161342116) (lf 7084360466799689891884) (lf 127555161342116) (lf 127555161342116)) (node (lf 114912724082885) (lf 1026926276613275712) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 1103512761730449446) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 117656200593419) (lf 122059347443786) (lf 14026940557)) (node (lf 1369121227842879504) (lf 7822257255745224917044) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832804037) (lf 963886875604074580) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 138004682096728) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 9150404799263056248856) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559221) (lf 837769594705231926) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451407) (lf 15301689444) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 91268860657676) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454609) (lf 981883680853491740) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 7896125300132025040954) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 16442900502) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 7453250302382673575962) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1400971) (lf 954863185889493046) (lf 8191264187117543702566) (lf 1400971)) (node (lf 837765199746654346) (lf 8265006130714777223212) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 116555346772040) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 1130507971886301232) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 15301640203) (lf 936853182003937342) (lf 12013756563)) (node (lf 3959873587) (lf 954862082686779444) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 1117009263874359380) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293453) (lf 7453178234893030866952) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 1008889885857742872) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672799) (lf 100064014434358) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008928926440472734) (lf 1130488177992351752) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211583) (lf 855760900920426508) (lf 3211583) (lf 3211583))) (node (node (lf 15235080355) (lf 864793387331960860) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 8412697184591615311930) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 1130514567479771162) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375481) (lf 909811793030365210) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597579) (lf 83572212432920) (lf 7674701306558673305632) (lf 1597579)) (node (lf 125906229502117) (lf 589852) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 981890277923422272) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324327) (lf 1130494776941264932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 12482723851) (lf 111062486171696) (lf 647199)) (node (lf 846773498580123788) (lf 9150539918246993887276) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502259728) (lf 15435874376) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056379) (lf 16846225512) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279781031942) (lf 10200776728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 8265123228703135580212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 14362329174) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 127552476479496) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 8265123213309972791320) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 123157516910646) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564941984) (lf 1130525561388253192) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211601) (lf 7453232285785140805654) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 8455946251) (lf 792723700276658212) (lf 1155205)) (node (lf 1035927981531652258) (lf 15033171996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 927853687049044106) (lf 8265123235300205346880) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 16443031590) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 105562445430848) (lf 12751405118) (lf 2214731789)) (node (lf 12819243183) (lf 11543756844) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 1008918475173527628) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 134703731114058) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346057) (lf 98966247473176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814629402) (lf 7084387493895012302902) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 8486529217773582450784) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 82472767504396) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293657) (lf 136349643374616) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 8043645209526441345082) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1103496267310956556) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440987) (lf 936831191771381782) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143287027277830) (lf 1026919677798285319) (lf 104464745218086) (lf 9740205143287027277830)) (node (lf 127555161325704) (lf 6863008545114027376684) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912724033677) (lf 136352327729216) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 16845717546) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 119856096428122) (lf 122059750096976) (lf 11879587985)) (node (lf 106114751783085) (lf 9150422829054728552500) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 9150566961834990714964) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 1103512766159634536) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 837753100688637976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8043645207327418089526) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 15301853284) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506485) (lf 765688908372852748) (lf 3506485) (lf 3506485))) (node (node (lf 1008911880453079184) (lf 12080021532) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 918836585679126586) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257891) (lf 1130517865746268182) (lf 15638257891) (lf 15638257891)) (node (lf 3441003) (lf 792718202718519322) (lf 3441003) (lf 3441003)))) (node (node (node (lf 24740957888517) (lf 12214255627) (lf 792726998811541546) (lf 24740957888517)) (node (lf 26941055131685) (lf 918828887084433452) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712335) (lf 981902372551442504) (lf 1712335) (lf 1712335)) (node (lf 16712130775) (lf 134701986283568) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295670931) (lf 15436177510) (lf 1071961172301512766) (lf 14295670931)) (node (lf 12148170899) (lf 1026919677798449204) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 8412697199984778100822) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 7453205256490795139080) (lf 3244303) (lf 3244303))) (node (node (lf 156132597514252) (lf 1116976278525247512) (lf 156132597514252) (lf 156132597514252)) (node (lf 96114251522628260181950494) (lf 112162400469046) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 1103473177297993736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 8781559983183671934988) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 981886979388424220) (lf 1351717) (lf 1351717)) (node (lf 15503843523) (lf 981886981804605498) (lf 15503843523) (lf 15503843523)) (node (lf 15638257893) (lf 1130531060154433562) (lf 15638257893) (lf 15638257893)) (node (lf 3473785) (lf 1044919782925336602) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 747685504979615776) (lf 286727)) (node (lf 11611185315) (lf 102263037575196) (lf 11611185315) (lf 11611185315)) (node (lf 15436792002) (lf 125356808634426) (lf 15436792002) (lf 15436792002)) (node (lf 7449960491) (lf 1130500274231050272) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017453136398098442) (lf 864793387331960839) (lf 11409227818) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 1116987273641525292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 117656200593480) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 16443228222) (lf 2039929) (lf 2039929))) (node (node (lf 98966248243332) (lf 9329164394) (lf 8781695121958818873412) (lf 98966248243332)) (node (lf 12550824083) (lf 8043699249423435006004) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 8412724221582542372950) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 7453250292487068925960) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 8412670144302153367576) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 8486466144289054965814) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457250336) (lf 1130500272620437512) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522881) (lf 1071933684510818316) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 98965375057948) (lf 909815091565248544) (lf 1089541)) (node (lf 10847144907794593103878) (lf 981901273039798300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 8486421113790339317824) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 1130507971080994852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 102263037575175) (lf 130853695766576) (lf 1433745)) (node (lf 3288719399) (lf 1008900881645305900) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199888) (lf 1032264) (lf 114912791199888) (lf 114912791199888)) (node (lf 2105565) (lf 1130517868430622782) (lf 2105565) (lf 2105565))) (node (node (lf 118209782161559) (lf 94568200896536) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 123157382692916) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 9150593986731289870426) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 8781505937789120135176) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 8412724187497681911832) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 1026920779055136822) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 1130488178260787212) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 104463671476246) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 94565113888775) (lf 127554355527716) (lf 13221798021)) (node (lf 15637815463) (lf 125352782102556) (lf 15637815463) (lf 15637815463)) (node (lf 5436448843) (lf 8412724209487914467392) (lf 5436448843) (lf 5436448843)) (node (lf 2056439) (lf 1130514568285077542) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 1117004867103031372) (lf 114362363281476) (lf 5435957257)) (node (lf 12819226791) (lf 8486322028001467220020) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1035940072937799756) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 134704133767248) (lf 3187075) (lf 3187075))) (node (node (lf 10805780631) (lf 819738699897421848) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 8043618185729653817398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 126458870415456) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7453178237092054122508) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919787536) (lf 1116987273641295900) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 9150449853951027707962) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130534357749841932) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 7674566195271317061658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 98964502642699) (lf 122056931524646) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 819749698637578284) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990906280989769868) (lf 1026932871938015304) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523817079) (lf 138000118513706) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237139) (lf 119856096591962) (lf 15972810840) (lf 1237139)) (node (lf 12953460881) (lf 8043645206227906461748) (lf 12953460881) (lf 12953460881)) (node (lf 14430134423) (lf 123159530176596) (lf 14430134423) (lf 14430134423)) (node (lf 3260681) (lf 82472499068936) (lf 3260681) (lf 3260681))) (node (node (lf 120409073901723) (lf 8486367048604578218008) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211759) (lf 105565330604086) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025162911) (lf 1117019159881777254) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522871) (lf 104463000387596) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 100060390408220) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 954865384040333370) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 1130493676758532122) (lf 15504007335) (lf 15504007335)) (node (lf 3285391) (lf 127553684439066) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 104464342564896) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1008911876090232860) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 1116994970223198266) (lf 57729796874309) (lf 57729796874309)) (node (lf 876645) (lf 1130514567882424352) (lf 876645) (lf 876645))) (node (node (lf 918813498284261508) (lf 981886979388424199) (lf 7453340383171314171946) (lf 918813498284261508)) (node (lf 95119232770189) (lf 918828889097732140) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 123152416637000) (lf 53331750412365) (lf 53331750412365)) (node (lf 206716307046488) (lf 16845979722) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 116560313335940) (lf 136348771008632) (lf 999910174259609674) (lf 116560313335940)) (node (lf 20669964338) (lf 918833288486420532) (lf 20669964338) (lf 20669964338)) (node (lf 66526963769417) (lf 125358687682646) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 8781442887394336833544) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 954846692342661144) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327662) (lf 963870384271835190) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345490641) (lf 1103489669972656136) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457353) (lf 8559982887014198624278) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 9328721948) (lf 999887084515426336) (lf 2483134469)) (node (lf 12282290339) (lf 1117010363385823260) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 8043735284817523802176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 1130517866685792292) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 1008911878976176192) (lf 8191264192615101841456) (lf 1695883)) (node (lf 4228243499) (lf 125355869110316) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 9150539935839179931724) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 1130531062570352702) (lf 1810621) (lf 1810621))) (node (node (lf 963857191877664914) (lf 810731500642664472) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1107989974220161174) (lf 1026919679543509044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675210) (lf 1035947768177016922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244321) (lf 909801897425715208) (lf 3244321) (lf 3244321))) (node (node (lf 35736342749213) (lf 9150593950447406153752) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197630113) (lf 12214681654) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 1130494775330652172) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 127553416003606) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 11543863340) (lf 7453367401470543560740) (lf 1122313)) (node (lf 15637717129) (lf 16643981340) (lf 15637717129) (lf 15637717129)) (node (lf 5167996941) (lf 8486529200181396406336) (lf 5167996941) (lf 5167996941)) (node (lf 2056419) (lf 137999850078246) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 116557561708628) (lf 130855037943876) (lf 9731940489)) (node (lf 1450033) (lf 7084387492795500675124) (lf 1450033) (lf 1450033)) (node (lf 186922882998340) (lf 13691240524) (lf 186922882998340) (lf 186922882998340)) (node (lf 3252619) (lf 138003608223832) (lf 3252619) (lf 3252619))) (node (node (lf 87971199107208) (lf 8486322012608304431128) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953559227) (lf 837769593363054646) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 15033417824) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 90169349013516) (lf 3211569) (lf 3211569))) (node (node (lf 106113677861009) (lf 98960878764060) (lf 106113677861009) (lf 106113677861009)) (node (lf 1728707) (lf 12482838586) (lf 1728707) (lf 1728707)) (node (lf 9003056068993060733092) (lf 1130494776001740822) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440993) (lf 7674593216869081333786) (lf 3440993) (lf 3440993)))) (node (node (node (lf 614411) (lf 864791193341919286) (lf 7453340380972290916390) (lf 614411)) (node (lf 102815948431523) (lf 837764095804915756) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 963886874261880904) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 1130534359763107882) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1117015862219309152) (lf 8781532989073698357310) (lf 10403111059)) (node (lf 3959857203) (lf 9150449850652492824628) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1026937271729553492) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 6051225685288554807304) (lf 3195149) (lf 3195149))) (node (node (lf 981886983952621706) (lf 918817891968155672) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823216705591) (lf 1026920777310076982) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265145767599913156766) (lf 1103458883646619656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473723) (lf 130851279847436) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 12214255644) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 9150548933142830039098) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394278) (lf 16845586458) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506547) (lf 8191210137324945391642) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597573) (lf 83572212072472) (lf 127554087092256) (lf 1597573)) (node (lf 12148056197) (lf 1116998268757737500) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 1116994970625966138) (lf 57729259970569) (lf 57729259970569)) (node (lf 827437) (lf 1103509462792863776) (lf 827437) (lf 827437))) (node (node (lf 139271) (lf 102261695397895) (lf 999892582073565226) (lf 139271)) (node (lf 103915460010125) (lf 7896161321232462676012) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 1035953265466703944) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708437736) (lf 2056280) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 84022336846697872777953286) (lf 1008889885857382424) (lf 1071971067906162768) (lf 84022336846697872777953286)) (node (lf 1098981675319574692) (lf 9150539922645040398388) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103971162662587912732344344) (lf 14362165334) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195163) (lf 114358336749576) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 963853890255241240) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 119858981978166) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345375905) (lf 1130517864806744072) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293515) (lf 7453223278585886048278) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122437) (lf 229387) (lf 93469494558756) (lf 1122437)) (node (lf 15503646887) (lf 1026943867054456860) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 954868682575216704) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 1130534359360454692) (lf 811059) (lf 811059))) (node (node (lf 927837191354318986) (lf 1116998268757737479) (lf 107764890763326) (lf 927837191354318986)) (node (lf 7449600047) (lf 1116987273641803820) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 8412724216084984234060) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 1103509465208782916) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1253401) (lf 8043591147639215128600) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 136354072559706) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 8191291192222633558024) (lf 3227941) (lf 3227941))) (node (node (lf 53328528777233) (lf 126454038577176) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595480224) (lf 1116992771602710582) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 16845471756) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 909809594007109654) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79791760533807327459983364) (lf 837768496066019380) (lf 7453250308979743342630) (lf 79791760533807327459983364)) (node (lf 1044931881714614408) (lf 7527082324569524437036) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082829) (lf 126456722931776) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 1130534359494672422) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 1008926172627337306) (lf 127556905664586) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 8043618184630142189620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364932) (lf 117661971955796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3350935) (lf 1103509466953613406) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 819738703521300504) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 7527136373262611120182) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 1117018059967381604) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 7453232280287582666764) (lf 3375413) (lf 3375413))) (node (node (lf 864779649745617040) (lf 1008905279020367900) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 8043699252721969889338) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 16845553686) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 7674611231267590848538) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1663115) (lf 981884783653765174) (lf 999890383050309670) (lf 1663115)) (node (lf 837764100167843978) (lf 105564659515436) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 14227767368) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 1103489672657010736) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 15301959780) (lf 8191291221909447508030) (lf 14161240211)) (node (lf 12282405043) (lf 963869282075738164) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 136353669906516) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326221) (lf 7674539163777948139528) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635340) (lf 1026904284635660312) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96111964126363120197550110) (lf 8043699250522946633782) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1004422578034032798) (lf 1130491476527284232) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244351) (lf 7453367388276404027404) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 102259413696540) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 981886980462428218) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 1130517866014703642) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408249) (lf 936833390794637338) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335443) (lf 981868290979348504) (lf 855771896036704288) (lf 1335443)) (node (lf 125905692565637) (lf 8456306716) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 105560230395968) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076833871) (lf 1130496975964553252) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 12483387450) (lf 114361021104176) (lf 647215)) (node (lf 846771849111306380) (lf 963864885371519020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573325) (lf 868424) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105595) (lf 16443621486) (lf 2105595) (lf 2105595))) (node (node (lf 100615582834835) (lf 1116976278524887064) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 119858847760436) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 1117010363788755030) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 130851011411976) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 8412697165899917639704) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 9150593966940080570422) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 1103509461182251016) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244369) (lf 7453250300183650320406) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 9329164316) (lf 8560081973902582349860) (lf 11074117765)) (node (lf 11879637157) (lf 1117015860944044060) (lf 11879637157) (lf 11879637157)) (node (lf 981897982156300426) (lf 8412697187890150195264) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 16845684774) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 112159514787912) (lf 122058542137406) (lf 3288473613)) (node (lf 16040468655) (lf 6863008549512073887796) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 1026932872340865100) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 138002265997386) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233353) (lf 9150395792063801491480) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814563866) (lf 837769591081353270) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305045) (lf 125359358771296) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 7453160222693544607756) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293649) (lf 10201579544) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 8265006138411358617658) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 1130517865075179532) (lf 6778560549) (lf 6778560549)) (node (lf 3490139) (lf 999881586957287446) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9731907717) (lf 1026919677798285323) (lf 107763280150566) (lf 9731907717)) (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 12885934144) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 1130507971483648042) (lf 2007269) (lf 2007269))) (node (node (lf 14027071633) (lf 14630469643) (lf 127557308317776) (lf 14027071633)) (node (lf 12953460911) (lf 837768495193604148) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856315822162) (lf 981901275455766612) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3383707) (lf 7453115184498247565320) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 9150422813661565763608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 8265006136212335362102) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 1117018060370149476) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522869) (lf 8560054939110678544396) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880453030032) (lf 1116991671687872540) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926090784102505085681668) (lf 112162668904506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 137998776336406) (lf 16040927463) (lf 16040927463)) (node (lf 3457387) (lf 104463939911706) (lf 3457387) (lf 3457387)))) (node (node (node (lf 42334217805837) (lf 12214951990) (lf 8560081977201117233194) (lf 42334217805837)) (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1008923970718318664) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 138000521166896) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147957893) (lf 868359) (lf 8781695118660283990078) (lf 12147957893)) (node (lf 12550856883) (lf 12080185396) (lf 12550856883) (lf 12550856883)) (node (lf 48934106505241) (lf 981902373625217110) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 720650713075810312) (lf 3260687) (lf 3260687))) (node (node (lf 156132798865420) (lf 83571340017688) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115691405495) (lf 918834387998048310) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332689952801) (lf 1130494775062216712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 936825694213242892) (lf 3375425) (lf 3375425))) (node (node (lf 55528894341157) (lf 1008908577555300380) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909059) (lf 1008908578226700346) (lf 15503909059) (lf 15503909059)) (node (lf 16712016103) (lf 1130534358689366042) (lf 16712016103) (lf 16712016103)) (node (lf 3506553) (lf 1071941381092212762) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p36070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc938c8050e9d1d5634e8b5114ca09845d74097812e0b1c03892651d421a8c34f869d0eaa06040d481a50342066c1dd838f063209046eb8e7324f649c2933d26701414a0e3f98708a5031c2493ac7f30df949c66c5804b055603147058def24e204e407292678dfe463408b4755858e499c04b807124ca3a8434e8393072e02dc1cc8327245649dc13d92748dab1b543aa5275a4ea121c9408dfb03263722940c18b031e378293ace7324f611b493f847d048249d293fc2ab0d360b44911874d000e012c3638dd10e8646ac132927d8c16376a93dc06b00da37aa93ac0cd018a365a04bc2c700e24994750869d012e0e4c1cb8399064e499c05b922b24ea39746eb8e731bde0ac40c5806b08da012c91180cd24f311f474952759ce649d4712527780e2486a93ac27d1cb949ce4018704812f389404b8e72a493012c924526f809600ac061813924d30154910c0a124421b8204bcea1058e01c49328e5d03ca066c0d081a50352060405986a3053209f493780710d36025c06480cd24d2384491b8e0ea4df0ac4036926f0e9a1b1c37c92719bae3a640258479014149be15882d4a4db0e3c1cc82d8a4d71f9c38d5269856201b434d84770c162a8c13287450d961bec05080c91bca147c70a52678d461a7c34e80a501a24842932c69d03e209e2931c1e500da117422b8eb91d8a00cc1df800ea4c30af434e82e10725497e153804d0d3a028491186fd07321b3c1c7873d06320892916c39906320e3a90fc69b243e488c7669219245949760c58116a4b70b1c198525985a2467c112473990061ce292bc8050e2d4956351869d053a0a8403a82c324a707ac13c5251900a1bea927c19b0d3a0af4926c3a90725492e39581c2a48f03940259246a4271a8c34f869d2425487690e817500e2371a924c0e50142491e37c86fb0dfa1b1c36586cf0e561c5c38481c302be151c08c5245807e0232921c0e70259490638587e70e7d48fe08b8055247b1c1440186e0a477110c217523988fa02da917c69d00ea48ba91bc457087d48d636a8740a42f1a6c90b52338a3e485a918c74101421b5438041738d3a1a6c0b9522f858609d2916d1491db548ae34e869b245301cc0b7522783ce0892912c69d0d3605ba0b9c0ef02e5488e16880a10e9a488640186f8a43f1a6c06682d10e9a1b1c37c80a108de485a90ec1751b8e486e01e808ca4331a6c23a9217a3563b1290ac69d014a029c1cb5213814e0364908c3bb0725483e33386b7241b44c43445135843246a23ecc4870aed1b7e3fa86df0fb217623b3c66722690e463288647080a101c24384ec871f0e44058838e8dbb1b743b351d5a3aa1da234ac6610d2907d60f981f50cb5482e26587ab0d1a1b6e36d87fea413478c8f9d1f31011481e0d98584a3bf477c36f87690f72481619e86390a45480e2298586a403049c19851ff8cd217dc34451fd82ae05e28fdc7ab05de1b6c3ae830ea3f3199c35c51f7861e47d63fb8759900e1d6236cc7f90db21e0c1cf51f38dbe1fd434651f1816a15d28f7c67f239947b631c830ea3d7199c34651e983de00928f3c585095e1f3c3d384caa3cb12c429151e38ce61ae28f0c1bd0741477e3bf83a0a3bb0e84191877f0ec3202c3b051db8f4a201c3e651d983720e823adc75b07421b643c151d7901247564058756a3a70bb418751d1822a0c8a8e7c67d239b1afc8e5c65d0d29472639187a78ff61e9a8e3c7b910161c7a389c6db0e2547163d191c390161ee28e0c6d90eca0c8a3d7c80b0f5d46fe39191bd8ff61d6a8ddc01f004216d28dcc2c104e546de2a183e908c546d62c184ad8ff21fec3e744a3894602a425645cb8cbe172a8d9c01300420fca0f6c1ed03d6466a8d8c347233601d40f582c304e546be18a80eb020d46b61e69156a35701dc24183cd088146a63318355062d469e0a391a581ce041a8d1c5dd0cb51a6635e8698a3430b548cfc739233b200c3a6434b8d3a0d4c1a5519b8d3a0d2a8ccc0a5015215ca8cbc487034e13ac2b7519586ae1ac28c9c0a9016607628c8c4050d02100a8c7c0d7029a01928c6c7e70e15462e2419189880a461e2ee85e10cb546161a882f9062d460e057802483df07b40f7865aa3031a042418404a2ff120c201517d80ee36742428440a2f72aec1a98c12a2f3035c0cc814b03ad45de24580b6a2eb150423351738c921954276517188fe06742b7516f8d7e1a628b6c67b0d2d45ae06b8199029607628b4c14722cf039c08441df8a8211aa0edc1df014a076a53cca7906a62f1a8b2c65d0d31458e23f84aaa2c302c40ee515f8d3a30428aec0dd05d1456e401879a841b03e41068024a2b30afc317515780ee120c21d51558d3e1a842d1458f8b2e1654358458b8b1e162c35851539b26147c6ce51518cc608642e9514f89da1a048a6514380ee0f1c8a1514d88fa15c61e284048adb15c4059856ca29711f42555149833a164423f8572a28f11f4202514581b601928a1c45508f610ea8a0c47d080544fe33685130d1944f60f882708faf201c3eb513b8ca2190c89cc5410d6144de32c864b046e0cc289ac68b22671adc898c7f5225f202c404512d8cd61404346512b81ee05b2894c4f31a15449e336868ca24b12e425d8024a247448c30982191669448e10a821914b5448617a835f0675447e0f882c1047944762a384b30a41) (ReplayFast.packedGroup 6 0x3ac23aac1a1072d0246978875506ba09ec35186530c8e1a7c34e879706ca02440398173065e2d941d982df04ea3972048c27b0d3a37ac048807506e11e5e3aa835d04f61a7448392ed02e637ac048837183c209da048c27b0d361a746f5807504ee09d400a802303d607c405380b505460ae416284411bce37a46f68dff1bea0a1c026822500de11dc6d3874101221f1c22187010f2e10c41df8df308ba37dc06680a106e235aa3aacdef0eaa4bc61b78d6a8eab0d743aa52ef876e05be0cb816e8eab05cc13d86530c8e0cbc3aa52ed8ca6191c1978bb0a4db49b49758df082e7067c0b952eb80e61a6c34e80e902e149b69368deea5d30b2c15e8158a5a306840b986530c8e1a74167815905960e5c9688330a5cf0bd41b7833ca5cb034493b52e385964b86240862c9013202c40491f8a5bf37ac3058df4a427029406b9212a2a7454c6ba52dd891618b296dc2cf02b24b6616592d7891218b296ac481016d4b4e15282a71c714b4611b862a8d9f11d436752cf819e4a7290dc0a50156486a966c0b30c5948469088dc90306372a965c26524a302849288744a57f200c3a1518fa57e463c6d852c982720152963c69b2356398292fc07505861a7413a827904f6078492f52c58052020a961c0a111fe489a960c7f30e794afe143827f1c3d4af639792bb8fe61b9295cc60b1c8d4ade34d84770d9d4ad602580a125020472363c0a10df21b1c3a682d882b31a6c8d58158a5670334050415982b23a3a3b4c80b0ed14ac609e8ebea55f46ac6ed52a981660e5a952c69b23554a668d58e2aa52303240628d76a51f0a041325271a3ea1a2a936c1a1245548460c2818b1bc933fe13282d38e8a49c416a415985a6375c04b82d325221b5c161864703363a8434d86511cba182c9158def02b2452474c851f1d2e13b446dc4dd19fd0566750809705a64a4436b82c31cba182c46d847700de39cc1558e93019a05628c7c27d1b5537f601b918e91b7025c71f4799a3ee1a2a377c0c925191b5e34e86530c8e066c198839685a7025c46d82d28d9f46ac72346cb900a1bba169c2d30c4f1a6c8d58e8e82b3079c026869d0d3634cc606926d02b21b1c050874d0dfa0b6436783990e7a0e3c18c922685a748440d2817324f6189c2ea8e73012e3a84350869f0d3611dc30586cb1bd201342eb8dfd10a637ec169827b04fa09fc6f38da7049e00fc6ba80c50dae34cc6b5854b0b32352236bc07101aa11f48a68405012237cc1de8443005a37e421884150f32016436b86ea85a7079c02682d28d973a84908860b034a025c365928f10a63942947c69b251d1b2e7509211034a05cc93d8e7305021b2a936c6f90e8602840ac8268a4ab214c764521590a6370a365c1e7009a182c169c2ab0d3a09943a187450d8e1b2c3a6873b244e0c641c7839905a548460d2817324f6189c7508e730556025c34e869b1c7237ac02691ab10a648547308e6908ee063c28f80a10df21bec37e86c70d961b3c3a687930e7a4844112831924d9484634d91ab1cc211dc00684350c3a34e2313c1a502e63a8473982ab012e1a6c8d588530c4e236c71c8e691bd6398423c806f242a01340d288531cd21a740c792110142488c37e83990d9e0e3c39e83190455485605c80c9018a02fc7028d83254a36c2908c1a510a639a428f818f00de013413d9211014202e406280bf1b064a746d8521184f601bc026869d0df61bf436586cf0e2e1e4c39e822b044e0c64004800d242a0e5c0af842f015a110c03f80931b61236e34e8075058609d413c9299040e095492a81a50d461a7c34e8035019e093c032829902960b0c9084627834a214c0b98ea11ce60aac04b86272552182c9568de911b63942956c06d009a079c9498d2f84ca1cec551c8050e89236e75080971ce6069431392a90c1611dc12f806d05561a8c34d864f0c8e063c28f88db1a5e2a8c2f78299049e4ab405086fd0d9e38fc39e9292a55b03146c552a980da0694429869b235605cc6fa8e471d82063c0f3847924be02e406480c5017e383c6c98dbb254b052c93ac03500c923fe93a873c8fcb387401f92a48c4f214c0b982ab255211dc30586270fca1b3c39e88ff1ca24aae026929291ff1a6c47f8d332526147c6f452a984fe09f413d806d10a61a6c8d58173055636ec6fa8e471c563b040269293007e11e40c7873d0d9e1bf405080cd1d764a9e03892a581aa0232951c18302ea028404192a18df2200c37652998d3a01d416182752532495294fc0bf050e0b5294ec071006a023291bc47b246d1c0e05086d70e054a6e37e80a0a53301c434e82c304ea0a3c12952978daa0b5294ac1e104f14a4e0f38226a46f01c434d9236a5231a8c34f869d0ca6191c19883bb071d4a3e28f8d32a5171a6c23b927fa35639e20b9c07302e5214e243869b108b13ac2bb40979d421a74163809724aa4a2c4228181072e08dc7398db704fe2acc9488ab4908b3a84945809724aa48bc163869d251e066c1c98397064e08dc7398db707321a6c13f927f08da11cc23c8845016e037c0ea85731d91211642988490c3a2112948c61d15794a3e16386a30d3e1a741dd838f07260c9c0d48e73056201b46db827f017e3a646eb847900964a3605086f90d8e1d3416a527f80da09fc05f927ea517025c92a922f1cb94a268d58df4a50f01540008116a50b)) (q (ReplayFast.packedGroup 6 0x9ec0249335051e38ec70e82a900560b4402a9221a5761d42379d2eb1bd201ac36781390186060405880ab00921a740ba81c11c8a1cc419c87e71c721bcc13a827b00520202722c0e500d64dcc0ae46c5a5d60c746f8806b260a030c0898181014a02ac02492c50d8a3a9c9be8027005200ac0168db91c4e3a8c046808f261a09ec22c93431d4a0a9c23792228d9f04e4061811325d6060405280ab00921a741cc86cf06320e3c722831d1be201ac96293050d8a3a9c9be8027005200ac0168db91c4e3a8c047930d08b24d0c75282a708de0176910805ca6fb4bac6f880e5035a044c0d581390186060402486a10d361a7c02b86e110061c1408c84d90b4615b2362d2c525d637c4072806b035a044c0d581390186060405980ab00921a6c9bf80570dc2200c3628705001e04641de84d9088215b4752857926f94dfe05280ab004e00a40168db926fe3a8a9bed2eb1be201ac06181810092015c37086e510061fcc362872f001e070c1df93811d454c1605880ab0d3a07840f39304a58b4df475392c51d464e0e20a8ea8a6fb106c75452c5a5d637c4072806b0272030c0c080b3014a01249be81190e0a200c376872b2702070c2bc84a5088611749628db8a703029405581751b7200f49bfc45d011d4df605984d926f70f14201537981864dd6024805ca6e71a6c38c87170fe62014384872d02324dbe0e1936b89b215e42b64e4587321a743678319071e39041af836b25d637a40d680a501561a8434f869d140e05d40dc8daf180a00f40478e4f0b461174722841517a51b3e09c80c325d6060402492871bd201ac08b87050e16200c3f386e10dfe1b3c050936b1c3a4db60158054a6d7030c05280ab0092015401380291b5e4c340468e3b051e4b4a999c02926e51b3e3678e51035239041cd93331c754a1e09c80c325d606049bb936b1bda4a1c6f3932726da37aa943c13901864bac0c080b3016201240f1923f250e0ad43e38dff0e824dd29b5c18126ee4dac09c80c30092045c38288030dc24dbc6d9802900a94dde09c80c3054e48fa9b7c0490272060408b870b0fce1cfc38288030dc2030c05980b126de48fc02a82b5000600ac9b8937584521754318537382ea02029b8ce6f264e38da9b7c1390302030c9b6c2ad247d4dae024813903024dac08b870510061b8438587e70e7e04e40618181016602c4024923f00aa0a9c15682b5000600ac9298229266a17543188e6ea6d704e406192eb030202c491f82a7055a37b499a8deaa4d301249345369855e0a9473a5365a6ca4d9e8d58ec0a6cb02cc058847726b23b6a9b1c60b1d811b3e34d86cea6c30adc737535f87360b6294cc69b25314d763058e5ca4df49bc70f535b816602c49acc5eb0c614a5605880ab0d3a489c11292951c0948fe02492870f8e1d041128009000648fa943c0490dd21c34943535788f2486247fc8ff04554d563168e18a6a71a6c34e8b9b06ca2d1a9a8d1ab1c1d4d3e050837b269b1bfc9a5c7e70ef1380670293271c014d263168de2a68f4cd46d252af8d3611d4957534588ea02829a1ce75063a374a9a0c69d057a1d5299fd2830e314cf68ce8bc2a677069419652538d3a388472c807524a54ce699c8dfea64f07ac9935339867239ba3c5c7f30f154cde15c8e38a66b01c434e828d04e94cce23692b71cae4cc615f862ca5434a84050532f900a456e37d80a0893b028424e915b0df14cb672c83391ce94cae03a8e12a6534c241d14db782ea4c346db53278d3a01d41458276a64b4af40e04d9b9bbe366a97fc64f0c8e4bfa991d2bb0de1045e0728116a6430ce4131531f8a8e350a98ec2bd07254c6e0368262a6330d941cf5317857209e2709c69d1c251dae403876aa62b012406181850382045c941872ea6271f9c3a453118e964c3e3e386f4a61b01c4069829324894c263fc87828e071c0c3d04e1383e20b0413c4ddf9bbe372c09f8d729bbf04f409d8d769b37377c70981391b354c0e351869f028e0ed2977c4b10a1a482a36dc6db0f5512b62568584a5a3199c3455265901a1eee40387ba8ff31fec3fc52258e02028255cc7b10fa6204a3d2c8070f4905be177830e81231a6c34e809115724b449818def02e64bbc73a8dd9009605bc70680c9030a489405880b303463aac9848e5f04f249940118e4108820a9c752806f08ea4a32984d309261718b4758530988f24c22912d30324494c26152806d0ddd05be981869b0d3a05ba982c2791cbd4bbe0b993030d461a6c34f869d26124c2c9779304a617194c323832ea613194c32392fd865e46761cc869d18b64bf48af47438e86467416853058d3a4c12983c1e71a5f34bc913530598b62f0a981c6a300ea01c414e8848a60303440eb52f7809a1a749138225252a37aa968cab925a24b6c6f64ab981221a7455c92e91bde0684980839295734bdc55c8df126060d946b54c5ba60a0d7c1b78c5aa60b2ec41b28b64a6073164980c2e115692ae60b992f70ca6191c197930105c22ae49818a62a603194c323832f25ee4c045b28c5b26070dbc74453018ca6191c19792f71d120d941af8bb0a5ff4b5c2f752fd86d62d3a97dc23f0659024604892f6a5f347d418652f78d3a303297ac5d50c514bce0d28330a5a34b44739526d8ce2153c35c4091812249b2978c2ef06194bb623a8df3a54a3a923cbcea508ee) (ReplayFast.packedGroup 6 0x1a8c0d28199076e089418c92f70d664a543638e0f0a3e1b3a97bc0b101561a7472f8e7504ea4abe13d82d4a52b1acc363839b252a1b3a363c06b08f21a6c62286c7252b147c73c52318d3e1a8c14781a503320edc23c92eb030237a46f88de51bda1acc1cd88bb0d8d36de14781a5033236ac23c92eb030201b46db8de91be237946f6839b0d8d36ae23c86d725d61a6c6d580911bd248c48d592dea4634bac0c080b3016202ac024869d04f24cd401181e11b4e01a4700c7770baa10126d5c4790dae0a3c0cc81a5030202c405580490d3a01ac05086f90dfa1bfc40187f30fce1b8439e87c51b6e487c6d58e031c1a383c7028e010d66147c13c86c50abe007c94a813709b20c640984dab88f21b5c0c0804900d602846db921f0dfe1f9c3e286f910061b84376828f034a02c4055869d24621acc6d5851f1cc209d499a827b266636ea918c06b016202ac34e8e5f04ea4cd413d93331b7136ae36b81810ab615f473380b10d364cd49938a35036605d43628daaa43f02cc05880ab0d361a742118441004609e49634db788f21b5c0c0804900d6028437d88050f261d1414781a50d3646ac0358479172239049828ea50a3e0f0e30583c297231a7435983390c0e304218fc69b0d3a0c7c7064b458c162fda36bc28f033206941bd92eb01621a6c34e80c3018a02ec0638de51c1a385470c8e071b52384499a92371c0a0c7e70783390c16147c5fb428f86f60a3c9758181016202ac024869d1b92373c6f0806b063e4abc36b8dd104f2008c3698de3056a2d143bb80c501764d1c6e94b458166191c32885d509da102a3bbd231044d1b5e14780b301624d241478dcf055a0dec6f092af063e4bac6e4806b030202c4024869b254a376c28f860b1a6a1acc6ec86d71b96030c05086fb100a1d143c983c384ca1864219437b851e069c6eb431f816202ac34e81e103ce09e46e8428f8ca6191c089828f1c7e0c7c1e1835d063a0cd497b921f1b6e02ec987835d02264bac0d58e9901ca0c7415980b10156012434e8b4506720dec11281e103c609e49298e1f261a36c21bdc1810d361d0439e87c70fe61c343bb811d06f6153c2a98627039a2e426dbc31d25ee039403582b3030201249a68e991b6e078c11287410e7a1f1c3f987010e1a1ddc050811d0aae0dea9a6c181063a0acc97b806b016602c4024819d252a1d043e3870101424d54923c69b08ee4d4290fc28f1c7e0c7c1e1831d0226194c323835d066a4bdc02480c50da6487c98792471db54c3e18e936d25ed491e03582b30d3a491c734833916aa4dcc5a75247830202cc05880ab0d361a7413c8275004609ec220922308ee3b0290fc04905660c7406286d325ee01ac9758181016202ac9238b45243e1acc23c934ea6174d34050521f8d3a487c99c827b04e94bde15992eb030202cc05880ab16ba4bdc39e87f30eee0dec359862d1bfd36de0588b450672494c72e93271c492d1634d869d168a2d1a1e1c3c31d111bce3058e5e8d8f0ad402480c50d8d1b4e05980b10c590f0e0588113051e1b5c70543c18c36056218fc28f02264bac05886f3073a0c7c6f886d71bc90e760ce81a91c190c7e0588113051e1bcc6db83991c7e02cc987930b260a039403581810166012434d831f1d4e031c23880a10df61bf440287f30d921e4c39e82270baa46ac752851f073a0ef4202439d814a02ac024800f085e009c0148443011e36e218fd353063e0c6c98280e5022601241e082270e821f1c9528ea508ea0e721e0c0b30c8e19442ea84ed08110e76035818100921c0436980a1018a4dfc1ce800f0f020f041e187ed900e1fb431d5353a60a06040249353044a1d043e3870d022e04f47545353816602c4985c2b526154c3e71f828f022602cc058869d0dae0e3c18c9247056a4d52923c0490226060402792469b6f3aac36b8e148de738fc147811325d6012432986470d3a0d74159831d066a4d4c8ce86f316ba01ac9b6930f1d0203149b98db716a94dce0c080b301624dcc11587410f8e1c0405086230c5a3b6a9b9c0b301624df2987c31d0566060405980b100921a749878b5526e61f1c3a0822b26fb175430e86311db54dce024870d022e04f4767530f80d60acc05880ab00921a7419c81571cd209e413a933503c209ec6e18225017600a4040930f0e814db618e82b302260604024804f033a491e6cd9247022d4a1e13d8262a48f1c2c3f3873f25292d766fd819d1bc91bce18e93530226191c34e86510a8a491c5ae83650de52d769758b5d09ba37e25aec5450226191c3288b5ca48f4d4c5a283651b6f055c4f94b5d89da2e3a5a2c5450226191c34e865116aa1bce2a984ed16891b3e34d869d26a60d7c1b58bfc8c4f1a6c34e8b5d188a0dbc5de428f851e38fc34f869d250e0c641c786a3035a0eec0d4813901864bac0c080491bde3a6407286271c4a1b1437088030e0a046426e8e968c4f4bac6f7806b0272030c0c08049264e36dc72e9247055a028423a86268d8b01249b6428f8d9e04e406192eb03020124362828f26ee1bcc6f88e7501ca045c98a870502ea200c9628db90dc2015c986802b1c4d1bce0c086c5051e04e406182b3247d0a3e36281ad02264bac0d586cf0272030c0c080b1009237a472081170de61c246d787f30eee486c1478e39055e387619c83768d8b1b3c3628e3e851f))) (q (q (ReplayFast.packedGroup 6 0x12434d80a10df6201438b874523564d641bc815b02ba0024072826924fa378a0adc1c102aa0de437e87f30e121be4401872b035215140c0869b02b60ce49168e0c86f31bf43f987090df2200c39581a9051e4cac72f8e451c0905560e081a706f21b4c0aa8425a43238620aac28f26560e7404f815502ae37b4975927b030202cc052804902ea109423b92a51bb636ec986921b1c5609ec01581e504c61d1c3f986cd0e12003c9aa83bd09b2100a212c175013e05540ab869d242e48746e3846f0856109413d82931d9a2f741338e3724c61d1c3f986cc873b4b1c23b8e6e86f307040d4828f26560de41ce8779a68e4a521cec1c10352069c1bc815725d60a3c995927b0302029405580490d36028437c86fb0dfa200c40287f30dc21cac38b87450f261c2418f91ab0ef238641ce8e0f2466182c2188267088601fc13d80931b511de60aa8157034e06a46f692eb051e4cac93d818100921a6c0ba877902724d5408b84d9063215b42bc81c71b6e181c09c92eb051e4cac93d804904d2467400192c500ad36de18c8eb1242e18248ce47799b4a4c346e6431fa5d60a3c995927b0302012405086fd0fe61c2437c88030e5637b472f92c71c0a37447379351261a49ba0e0d2eb051e4cac93d818100921a749b99365063e06ac1bc8ea10562028437c86fd10061fcc39587090ef236dc6f081c11c2936de3bc828f26564dcc975831f06f23a84158936524f6060434d851f2356383c6ed813924911de6975828f265649ec9b2818100924dcc1bc8ea10562028437d88050e8a1a6c0ab937f02ae4bac147932b24f637b49b2818100924dcc1bc8ea10562028437d88050e8a1a6c28f91ab1c1e05d46dd930d243609ec94c4379a6b60a3a18fc28f26ca4cac9b992eb24f60604024869b034a4df419c82af01420c7c37d88050e2e1d14369815d0012098c134827b06f236dc76d4379a5d60a3c995927b0302012405086ff0fce1de46f680a50162147c90b86b306f20e641745365816602c434d862d26ae4d9218fc28f26564dcc0d2937d055e0ce4975927b0302012434d80a10df61bfc40287e70e8a1de4369831f1db64dfe70a91ab02ea3b046e1860b243609ec133431fa6fa0abc19c869b0a3e485c359837926fe46ac18f537f8d421a7c34e81b90b3a30129bec69b1d5646ac28f8ea4a6e74b1c28f8e68a6df182c75252959cbe0ac4758522da52a04e49b79354838304e40e0922d022d4db6359837ca5334bac147932b24f6098c13381e51c6e182c94c536181424a1e37c88030dc201626e6cdd11b4a373490d81e5250d4d56024813902313a761238e9ca6a70a3c99592eb25bf024496f8dfe886b182c21a4e45a5d60a3c9958deb030201247225351851e4cac70292eb1bd606040248db102ea4d3c7348e45834e374409c81171c8a0d7c0e0534f8d361acc28f8a34a68f0abc9b0530f827239126f9d2bb0f3d37b614780b3016237cc6f68e7526b2025a6f6cdf3016602c46f6928b0c5a3a126f6c28f265637cc72c82af25d637b419c927b030202cc05880490d36028437d88050e2e1d143c991ab1cf248cc9ac8e850c164c161338619086148ce1578339001600340b1842d04d137ce05980b10c5a37ca90cc477268d37ce147932b012e36ac98292eb24f60604024869b1be64c3c6ff8e19267206640ce8de31db6039490c80a10df6201438b923302c54c3e02492eb051e4c1404b932b1b5637cc987860726914d3634d9366a68f1a6c9238479268d4d2630292c6a61f49ec34d8091261e38140ce8e690d6634d428f92c6a61f060434d833922be1acc987928f0e8a201437d80a1248e4d1e0ce9366a61f11dc05086fb100a1d14947c28104cd37ce995927b03020e746f88eb11cbe3aac97680a10df620143a287931be6182c28f8435001a4a3a982c69f0d4606b414780b3016218b404b83b726564bac34d869d260a4c3c62f8c41178a31641308e6f1bd6397c359815b02ae0dbc73481a71ba24cce09c9314a61f0e6c7445305851e4cac05980b10c5a025c6d5869f0d4606b41db92eb03020124982927b0d3a488c62f8bc518b2188c99c8eb0a60b0e6c758930508ee37ca982d2eb051e4cac93d818100924a3297bc139022d4a5675581a71bb1487e37c80a09c4f0e6c19c8a689b574da41548e5e8daf028494686f910061d349af8e5f04fa389a147c0b3016218b4147437b86722fca147c28f034a0dec363c6c7056a0adc72046c79cae0acc758437b8dae0a3c0cc81a506f64bac0c080b10156012434e86c71cae37fc70c8eb11db6486403580a10df2200c3708dab1cde09e40f58e370d8a04fc76a4daba5d637fc03581810092486405086fb100a1d1438b80a50d360ce40f3826304f6487491981608d8f1b5c14781a506f64bac34d86c71ca23aac6fd8dab1cd20ce490f923188ee4d9a90fcdab1cd2079c9758dfb00d60604024869b01421bec402874504d236de30593669b574bac6fd806b030202cc05880ab00921a6c34e8279004607842208ec108ee3802363c6d7051e06640d286a30d361a7c6d583b71b6e48c490f86c71c0639047238e3b0d664a52929c39b18891b1e363869f0d4606940cc83b7016202ac34d869d03c2078c982827924a61acc7028e61252b0e6c28f8c448d8f11e40c0804900d6028437e87f30e7a1be4401874d0d3e) (ReplayFast.packedGroup 6 0x2c34d929926060e442398477073a214c75d80751c2638ac8a492b7063a383c9bb930f1cf10e4698182b7031a2fc4035800b00921a6c05086fd0fe61c241c8932b10a6121c6e8857701ca136408c813d1ccd0e469818bf125fa4ccc5f8818d056e01ac02480a10dfa1fcc38483911b9f002c024869b10a6121c6e7857701ca136408c813d1c9d0e4603a82b70092028437e87f30e121be4401874d06ba002c34d869d266a02d42bb84d910a639fc1c892af04ed0e4637e87f30e7a012401181e1044e17541c84e7f80924d0c73f8dd3027a046a99ac07500161a8c350869b0d3e1a7413a827903d60a842438573016e236c06885a2a66701d45f8800b261f0ae4982c6a10d361a7c2438573016e038406e85a2a5fb0adc035818d00161a6c71c8853090e4bf46e8530397e24a641ae800b0d36194c323869d1cde3b1403a8e131cae4c0c237842b10a63b3419a8de322924674072831d1c322d3c0ab9332a60739bc03a8e131cae0d74363818d00d6002c34d8853090e378c97ec57701ca0c7426c92b4a58b1bf43f9873d0df2200c3708e6f00ea384c72b835d0d8e002c024869d26e20ae40f186c504f2089409b801f06320c740968de2a533122c94c92c3859218b294cc00b09160634937928710a6072471c8e671ba204f494ac31d247d4a1e15482b31c7549f634d848b0aee13640c6806b10a6072471c92631ba149be2459330a4c7039418e92b4a4bf0ae499a4bf197e23a62924c26900120572916c07708f6038405b4bf18d3646ac5f8521d8052021290dcebb0d421a7c34e859f1c1e15fc602521980921a7403a8e1304f2391c01181e1056a3802758d2bb0e8d38de0248d0482ab012434e8e1304f239440f582b302aa38ca6f6c0c5017636ca3cdc79b0931341697a877691b71a8c34e807504ea09e405b81eb11b52fc628f8e8e97d33b24035846f17d239a415692c297d33b24237806b0d3a01d413a925f05c23a024aec2cb0c59236e06a82a086f317543bb428f854618b20e4c2c50c590556050802b250d002e05880b325d6002c05d80c702aa369c6fb92370c5a4d4a0aac0b301621a6c34e81550336067495281c90c5a0a3c1bc8eab1d823b6c19c8b4486f30a3c0e492a502aa066c34d869d11b62fdc5fe83790d664dba1bcc1c90d3a1a6c46d80b1016618b40aa81991bc60de45f484dd1da9236e14780b1016618b40e492a502aa06740cd81990d36191c32883391bb23ac4752860b09da236c754428f816202cc147862d039205540ce819b03324cac34d8e5f1ba239a473786b306f2341426e8e6686f305540ce81990c8e194427641c9801602ec06380b3254a05540ce819b03320a3c99580b10c8e1a74328937d26e60de419c862d02b6072476086b309da3afc26e8bf0839305540ce80b101660a3c00580bb018e18b40ad932b26e6066c9be833903320de432986470d3a147c3058ecf027a25740e492fd17850de60e08da5246e37720aac00b0186382a005c28f016602c434d800b23564d649a9400ba5d60a3c995927b030202cc058804902aa002c0cc819b033a36dc9b280a10df6201438b87450f264d6434d91ab06f2057c8af80e502c60ce4752860b086a10cc006861904c9057e6f1815f1d610de634d8e5f258e39a473781ab8d66181469a415f81ca0ce40b1400b82aa4bac147932b24f6060405980b100921a6c34e800b0352069c6db86d3035646ac1bc815f0e2e201437d80a11c561e5c19c8bfd17ee37b43118e1882bf057c0b080e5067237621bcc0b101660a3c0d48db725d64cac93d818100920e741bc80a083571b4c00581a902aa1a6c34e81ab1c6e46ac3cb833917fa2fdc3118ea09c6f06ac36980b101660a3c00581a91b6e069c0aa92eb265649ec0c080a500921a6c05086f90df6200c40286e10e2e1d143c98e372356457c07281630672383475292c5027210d40028056a2bf37646ed831fa46610d20d5c6d3016202cc147800b035236dc0d3932b073a0c7a005c28f2656002c3698ea105623972005c6d3051e4d940aa92eb265649ec0c08049014206ac0d28ea125d60a3c995927b0302012405086fb100a1e4c0aa869b22be46ac90c800b01ca10d46ed5219a2be382c34d91ab25d60a3c995927b0302012405086fd0fe61c2437d88050f2605546eb935509b2486421a8e8ea43302cc1de8402a2bf0a3c6e6d32b1cb906ae37f87e70f8a1bec40287930e8a1c5c93d81810d3606ac6e6816102be002c8af83391d6246ac21a8ea4a2bf1bfc3f387c51cbe38147348e6f0d66156c2be8e669b9b060405280ab0d36373471b915f1c1a46ac0ba8ea51b72182c01e84330886023a8afc69b0d3a0ce45fe8bf72356391635993629c6f3864758921d067209ec0b1800904c5373634d8e5f1c0a39a473786b30ab606e40d98c45260626920aad2eb051e4cac93d8181016602c4024869b02aa066c0ce937d1b6e4dcc9b280a10df6201438b87450f261b4c8d5815b0672373476086b30c0e457a6e6c339084b182c91993048383378428f8dda82b73b6c28f921682ab0a3c0c080b301621a6c0e081a9034e05546db815b1b9a46ac9ac8797067238ac6f684249c57378c23b8dda9bdb01249874dcda6564d641ce4db79b6e0abc15893591d6136de9958e5f26b24d1a0adc1550382069c975828f265649ec0c080b30162)) (q (ReplayFast.packedGroup 6 0x38060c6815500ba01ac024869b0d3a02bc05a84890d8e028437c88030dc21ccc23e8ec91d9a1acc5fe83391cc64d1c993827904ea00a47178015003e078413d86c5040604dc1858106835718245fb41559c0206ac0aa806b0016012434d84870aee4cc426c86c7250145564028792835706ac700c46d08e611bc9989216835706340aa848d00ba01ac00580490d421a6c34f81ab0aee15cc26c93310d8e028437d86fd100a1fcc38b87450f261c249578dcf2356214c931915f0b464bf406e8bf180ea0ae405b443f80ee10fa0d5c48702ab017403580490d3605547678bf11d5639040c791ab1d4a4cc43638ea101421bec40287931c0206aa767c69b08e211bc9b34bf1831a055402e806b0016012434d869d26621b1c05086ff0fce1f145f88e511cae1acc5fe88e70ab60ce42bf8e391c060ae406e80b697e31a6c8d5806b031a012405086fb100a1e4c02e869d17e2106c767915506722ff49698ed4a2ab1bfc3f387c50df620143c9818d00ba01ac8aa92c49d9f01ac0c680491c030ef40068e0097e31a6c8d586fb100a1e4c02e806b0d3a2fc4767833917fa3a84969c43525a53b3e34d91ab0df620143c9805d00d64b143cb8ecea6df012405086f910061b8402c80030eed4d6606e81d882ab017403580490d3602bc05a846d02aa3aac0c791ab09123a943638ea101421be437d8803100a1bb43a287930356001400693590786397a9acc69d24be09d46dc827b089202120d5c435085e397c224925f1b710556236805d00d6012434d869d031a122436380a10df61bfc40287e70f261f148d581551c9e06ac8aa8339086a2ff4969c6b31d81455624686a10d363b3c359855b092610bc65a92c724be119a767cec11cd210bc92f84491b8506ae024805d091211b4035818d0d8e028472786ff0fce1f1434d91ab0356055420d86fd0fe61cf41de800d1d9e136420385d5044d3b3e0c6846d0abe3b3a727c6fb100a1d1438b818d00d6485c96292331c9d06ae34d8e511c8e06ac72b41558d3646ac37d88050f2601745f88e4f0f2e063423680b5015e017403581549c9f1bec402879308da02a4057805d00d6485c2178443088a112475c8dc70082023a0aac1551d8210d4734455f8d66157a5f8c6f910061b8472747978d6634e21bdc48d0d3e1a842cf805d0d361a7476d8e19258a15fc1bd43919b72497c72f405d80162fc41c8805d0172030c06280bb018e4e149a99359057a493c0388e11078311fc05b405d97e20f0402e8797058e4b7404b479780ba0f04995936f07221a6c73a91ab258636ac3cb938680bb0f0402e869b17e2002c9b785730722013c34e82bb26fe4b4c1cb832722aa03846cd814f26b6206c0ab8816a5a74dbc1e082bb0c5a002c34d8bf10ae63afc1c88797271d0f06969938d27220f029cac72b038d4e4e0729354a7234e3434d8bf100164dbc2bb86530c8e1a7415e839709d60cc29c6d2d30c360e4434d938d271346ac3cb52d3a6de3a844ae8bf107224dbc34d800b0aee15cc02e93310af21364035804f1c823a9c73a8ea9270a46ac42981c922924b4c6ef81831d4a376472f9387085603940f393550e0a1c2c40187e70e561d240e1815704d101769b7839100ba4b0c75084732712025c73a82ab270d4e269b78bf10d36002c2b9805d091a1a8434f82bb27124dbc02e92c31d4211cc9c7cdb7270d01762468bf100164dbc02e8ea108e64e349c58158a71b1b1c9c3538b8d3615cc350869f2713493c2d1538797e21a6c005936f0aee13641c8806b00924a064298dd91d5203940c5813d051f0284940811880bb4dbc147839126de1a6c4ae805d235611bc752405d97e2002c1c8806b0092214c6ec8ea9031604f420d805ca70b1a6c75391491c1948460a8869d030648447069381864e0e5a9bfc69b2292493c75353718d36110603b8440a6df121c5f853638c1630325edcbdd17c218745ed439197e2002c34d86530c8e1a741ae83910172030c06280bb018e4d4c9a8833926b201c4243935b254a4d8c8a48e0f1c06214c99883351b9638649b2c31d0c162d3a9b1c48706ba151432986470d3a3aec92a93031c960cd418e9331169e182c766535b857602da9acc69b1b7e45246d453538d36381c8a48e7aa6a31a6c9a391491c0a497c6d453479b7e497c73153439cde497c6e344258e2e1d143c9842487231a6c8d58390a66b11cc958d2c3242d4a5620884969d7f01dc34d8441078e10fc15d922d016e034c0ef439187220ce40c68bf100d6002c024869b256211b42bb857309b215e499a88531bb63afc072813d02321c1438488030fe61cac38c815d252a4b0c76284731d76452470781c702ea0e6c6dd8e7900e20aec98252959bb60abc94a8e46a66b0e4495883390d3a10ac606530f87362f0a958c391055e06345f8806b0016012434d80a10df61bf440287f30e2e1d143c98709261e109442984871bb615dc07284d925620462987c391055e01ac0c6804901421bf43f9870917e2121c95792c3261d4abe34d800b090e15dc26c8049255e039408c813d1da94cce15d862ca61f1a6c5f8800b090e15dc26c8391055e01ac0c6804901421bf43f987091b9e079c9318e37255d4c0e92a8ddc86f301241bc52af90a6378a931c18d00d6498a727c049000a0162212c339055e0634035842487231a6c8d5818d17e2) (q (ReplayFast.packedGroup 6 0x34e45fc809586ca0b62002c06b0092028437d88050f2601740138005000600a4217922d1b8e110c13d80949a6b36ec02e9219265634d4919c69b1d42397c8d58db69a6b4cac6dd805d02a21a6c34e84870ab634d49085219890e372c34d805d1b7623748d586c7016a02bc03580490d3a48647508ea51a664a34305827b04ea397a90cc05d1b76121c05a80af0d3a486413c827503c209ec9168e5724633afc728522d80d6012405086fd0fe61cf402e9223044a0c6436752199b7601740a8869b0d3a156c75f9211a6722fe275fc69b0f2d23760aa8dbb00ba01ac024869b1cea3a1446e818d056e01d470980a11c761bf43f987091d7e399c73fc00b0d3615dc27584d91cfd3afe0aa805d0d36121c733c7971d0136ee96c8dbb1c8b12249614dbb80161a6c2448dbb108b06340c588449b77399c244806b1b7639040e482a71c9e397a6ddce670552017434d869d1c8a1224314862d058a36ec2ef841d1cd9399e0aa806b1cea063424481c92586396471d92871c9f079c71b4dbb80d638e497a936e9b6f3a943058d3291bb1a6c34e932d17f10dee34d8d391a661874698415580ba002c34d815505760dec2368db70c5a4d5c75084771b76038405b88e70c4623726ddc69b1d923aec75f85729b6f11b4239846f25610dee0aa82bb00160dec6db818d2422493c9bf8dca9b6f0dec0aa82bb26560174035800b00921a6c34e8db7249e0e4c1cb839906320c9c733862d1d42486415880a10dfa1fcc3848e4f01c248b405b807111ba182c4198e0f02ea36ea90cc00b1cc638146e880e10272039405b931500e205d46d84e6780d6012491892330562028437e87f30e1211f4727c0491c224bdc6ee4db786f6055415d932b00ba01ac0058049250218b46db80a10dfa1fcc3848e671c9e48649574e679d4e3a84070922d1cce02da90cc69b0d3a4862957c69b1cde397c73186b301c2239c05b5281890e12249189233172a156c93cc69b0d3a0ce43598bfca467122423e8ecca46311f4731521986722ff444886b3016e03847664e0189161204764437b82aa0aec005869b1c020dec0c6818b2422493c422cdcb108a37621bdc37b02aa002c15d869d072e0c9c18c924f1c024cac90c8e2a86f738040aa82bb00ba01ac00580490d3636dc05086fd0fe61c241bd92c31c9e3a8475591ab260a399e3798ea49c9f0aec995805d00161a6c34e855b0aee2d1419c889126092d1626c804909d6374473380e5027a04622adc69b0d3a39a476d91ab06722d14760437b80d601247008155057636dc05086fb100a1e4c995805d0d3648c47278e0102aa0aec995805d02a2002c34d869d06f6037405b889111ce1acc99c437b8dfe1f9c3e2854502aa4cac02e869b0d3a0dec3598bfd0ab60ce42bf8e04a46338049998154918711244614e0182aa0aec995800b0d3a38041ae924f072e484418c832709123a8490cc06b0092397415880a10dfa1fcc3848dd7022e04e47054e019c02121c6e54e0182aa4cac244877900ba01ac024869b01421bec40287931c02393e72f8ea123563a943058447086538060aa932b09121de403580490142017434d869d1c9e34d47008e4586722fe2700c4871cd134d6995869b0d3a1acc5fe8d3506724d226e5c18d031e3aaa0aac00b0ca6191c34e8155057a0e5c1988dcb08da380499882bd1d424d5c23b9255245a214c7604e0188da12349c58ece9b97055402e8e011b964cc475082bd00161a6c74991ab01c23a3c05b807526ba23726e5ce0102aa002c927805d0d421a6c34f848d2716167c6e58e031ca215fc6924dcba49e0f0c15e8dcb1c5718b47504e01a4f202bc0aa82bd0016493c7009305078538060aa84891d4202bc71f82bd00164c146e5cddf091a002c15e869d072e0c6492786a10d3e167c6e58e989bbf493c7054dcb80d6012415a805d0d3615fc6948d230c3a23fe47f80a08787063c0c18e1482c30ab491341558d3605840aa846d26624e220aac15502c23a9c035800b00921a6c1e18eab270a11fc0c193310aee1b1c26c80a10dfa214c3f98dd90e124e4a1e1c15502c23a9c0708e4100ba01ac00580490d36063c6e593310d8e3a8405086fb100a1d143c991ab1d4a1bcc05b82b91cbe079c1e146f38d3601d437988dc9b9705540b08b9588fa3a9a0b0c15500ba002c34d86530c8e06340b0846d1b9615cc99885792356214c19a8e2b0d9e377c95b831d1736188c5ca4ddf809e1a6c76692af1daa45243828ddf1c32200c9ca4dcb8d36372c9ab92311db5372e236933082c30634035804902c2121c99886c701421bf43f987091b9e05840aa8487031a01ac024800b00ba4cc436380a10df2200c395869b0ae615e42bb84d90a8a013c329864724c64c0c8a48853066a372c6cd86cf038d05860aa805d00161a6c34e8e01266205847288e4b1cae1acc0708bfd11ce02dc19c933682c30634035804902aa380499886c701421bfc3f387c500ba1a6c34e91ab02c2486419c8bf71c8a2ff290cc69b23560634035800b17e248cc96382b924312fc67648e6901c22fc2919c18d00ba002c34d86b311ce156c2bc9233016e0ae42558e62a467038406e93471c22457e0ba934e82c30634035804901421bec40287930e8a1c5c02e869b0d3a3b34962921701c20ce40f39233085e22440b08263088601fc13d80931b8d) (ReplayFast.packedGroup 6 0x37ba1cec48b2585057e0af8de2872337ac304809086e30c7491341c9a6d236ac72c41ab85c602da0afc60b1ba105561598e38813b0afc96b409589024cc202ec191032a37840b98dfa800b002c00280b9018a031c02e80951bda39ec038815905964b5204ac05d000a030c6ef405d82aa017400280c50176031c04a809d0d36057c6dc8ea1246e36da0afc15504be017400280c50176031c04a809d01861a6c34e833917ee46ac0af92790c16156c8a48e0e82bf1a6c8d5869d00ba055419c809517ee1824762415580ba001406280c7012a030c34d815526a639d47338e8482ab001405d8391000a02ec06180c726a202549a1800b00ba1a6c0aa879717e1055602e8005018a02ec063809508fa027634d869d1cf63a9c766934706722fdc30581aa812b0014062805d0d461a7c04a8481266239d421a800b012a12049988005017237b403880b705920e7204ac005018e02ec06280b9001639ec6df82bf00e2024e24480b6800b0554049815901260014236895c812700140aa805d0d461a6c34f869d012602749ab80950392057c19c8bf717fa188c76d9149076e386418fc39b1779057e002809d0d364e2204ec005013a0b24236862c813b0c7c0498005013a027c236837100160124027869b0c4e4bb47208eab0aee4e148a484eb09b237646cd80e526aa1c1438588030fce1b8439f8055252600b42ea815e8dfb0b34367c8530669189e02e81550abf1a8c34f839d086b0ecc166439d8ca6191c196437983ae167218fc093000a11b41b8805d00161a6c32986470d3a3a9c96183391c9646ac75d84752606495418e8335168d0b363678626812700140aa805d00161a8c34d86530c8e1a7c0499357012a07247508477073a01d4709934d22920edc92391ab10a60cd4752839b0c4d072600283710d363b3423b81aba3563aea04ad28b1d09024e002800d1cbe4b1c23a92991cd1003623681c8800b05540028159000a0b2c1b8800d25c23914725400d83560034152800b000a1a74165839706320dc40358049244e1d043e387010142063c700862c801b06ac1b8800505964b8c005869d072e0c641c983990092398c03a8e13245e09e4725827b03c20a9c92c400583560dc40aa805d00d6012434d87e5000a4cac6d580a10df620143a28793012a0b3418f8ea71d4246ac75286f30c1610d4219800d0886099413d827f1b720354049431f86721a7434d8bf8859b02541b887e500d601240d58155000a4cac6d580a10dfe1f9c3e286fd0fe61c2402e800b0d3639bc72f9281059a15dc3cb855a859b39bc02e84d9168a157c2ad409586e21f94035804903560554002932b1b56028437d88050e8a1c5c166831f012a3a9a18fc2c906e20174035869b0d3a0ce444881630012098c13d827f04fa4b846df8e2f2586010c054808c859b4cac731809589024b0a002c3710fca06ac02e806b00921a6c18f86c701421be437d86fd100620143f986e10e9a1c5c3c9873d000a02547538e411d4246ac7529293086a17541df815fa29a3a8a04ac05d0d8e1a6c34e833917ee4a9404a92b91cad02561b887e500d6017419c81630002038c34e869b17fa002c02492272526015418c8095026e04b40af400586e21f940358049063e1b1c05086f910061b840aa805d00161a6c0028ea7172a390472f91ab11b63a9405382cd229a3a8c016938300b10b3605086fb100a1e4c2ea88dd0eed00161b887e500d6012418f86c701421bf43f9870900ba001472b8dcf246100161b887e500d6012418f86c701421be4401874d0356017434d8779059a01d41bc85d5000a34e404ac69b0d3a187404a8bf6800b06ac035804901421be440186e1242e00148a680591d72105476a42cd863e06ac1b8815500ba002c351869b0d3e0b34737928125fa156c35988e7016e037c1db92531c091de67318ecd06f217541bd437980ea028437c88030e9a1a7447f877706320784367827704f60b4218fc3710fca05540358489063e4da41bc87791c9e39023bcc06b0092028437d88050e8a1c5c24481ab00ba1a6c34e83391122058c004826304f609fc13e8e370ef10de61b887e500d6055418f93690912393c725431f89120c7c0e48e5e863f0c7c1b887e5091206ac15481c9258e38e4035804901421bec4028793091201743168629014e0de446ec4a7001a48ea3f2c18d03064e146e547798fca36ba18fc1ab06e21a747258e631d4e0acc03a82c504f209d40c681e104f648b20d5c155035605640d5837102aa4b8c73d41ab86e2055473d805d00d6012473a818d03563a1415b80a10df61bf440287f30e2e1d143c987090ef22374995831f1cb1237623e8e751d0a063402e8e3b1cfe3afc74041ab86e2055473d848100ba1a6c34e87790392396499681aa86e30dc4236847308de485c99a895d08e611bc90b8ecf08da0174005869b0ca6191c34e862d058a4b1c8d588531d4a391c19a8ddb108b0ce418e8b468ef31a6c93f437182aa36ec0ac8dbb00ba01ac00580490d361a7469a837126561de4919818d01421bf43f98709108a3afc5fc855b06722d142bb48459b760dc4995805d2466054434d869d24210dc669a800b0d3621146dd86c711ba017403580490d3a48647508e4124660dec03a85d5251a1ddc13d8370a43336ec363806b0092028437c88030e9a237402e869b0d3a))))) (q (q (q (ReplayFast.packedGroup 6 0xedc350869b08ce0274351829d0d421a6c34f869d0b3e056c19c86f30a3e27f45eb8bf3177a29b403f81b91b51056e34f86a10b3e39646d88e051cd2398c224839b0afe30920aad287031a01ac0028d7f1b2e360c6c3804d019a11bc19c81e701421bec402874504c609ec13f827d1ae235ec038803f02aa0344046415586721a8434d869f059a027624585a30ae5017632986470d3a194402e80ab016202940598181013a37c46fa8de900de0134159815525be37fc993925f04ea11dc6f38da704f600bc0ad807b017a2d746f285450d66066419a8dc91bf213b418e84dd171d056e2218449094e37da0aac0b3266102767448e8f0e821b1c02e80b10156194c32786470d3a056c19a8155033a057c993925f04f2008c04e855b00d6001434d8d7f1ae6368c6bb8d7b1ae2013418e8477005e05d405e89ed2546109c4f4409d8d3a017405880ab02be09e4011827504f6497c99386470e8201ac0c080b30c9e027412885ef0809057e02e8155033a194c323815b066a1d0436386a30d4218fc327865102be1094216803504a2092c2f79147229a0c5c01084d7021d18c6305933c885b194c32383350d461a7c34e842d067218c4305919d076a2f0a318c69d1cae38646e38de3063a05d44f1442d9cde38e46d88dd11c0a0c740ba860513d910960af869d04a2109419c93630d3a395c6f1831d16a110967378e390e16175c73641558ca6191c0ad83350e8201740c080b10156193c34e842d04be4c9c92f827504f209ec0118155084a156e12885ef228d1096002869b1afe35cc6d191531b3a0c74212415580d6193c323809d04a217bc0aa442d8ab60ce4216886a8ab739bc71c8dd1063a18c20adc74100ba02c4055869d0332069c3bc855b002a00d413c815a8ab702cc052864f0c8e019409282510bde10220adc69b0d3a211419c815b0ab649e44fe87e51c31056e34e851f02b638546e1860b02ea2802435c69b0d3a2d3c5a3860b02b521167378db11c0a457c7344779800a368c8a98d9d1aee49e46c1925f22be35c23a0c6d300b91c2e0ce806b0302398c7028e391ba211bc065804d063a23fa379c69d1b8638547648175089227e2166c69f0d42167c002869b0d3a454c6ce8d971aee15fc5f941c18c4e0b320afc0051b060ce43bc405d9bde070402e8075057200140af8d8d1d424c14379937d06f5057e03581c10d3a017403a82b904ea09ec92f932704be194c323818d260a1d344228741066a1bcc12881551d86391c762934d0bae1acc6b241558d42119c0aa886b0e16057c1bd470b8e162ebc30e8bb490d7395c18e886a8de7193c32386f290d71a6c766934302b611245bb4845800a02746c9474d81c248e23a0c05d00ea1a7415c8279003e194c323832d029204b204ec0051b4611dc6bf804d01391c2e34d8b931752109c5bd439181c20f020e0c05d09120ae431641558d42119c34d869d038237746d2844917ae32d41b78b76813b00146bf8d971af635c4159802f0892030403dd2a10109017603d805d25be06340c58dcb10a6376202ec09d1be249bc02e409da4de372a03dd27b013a0e4496f874d1d12194c323833502aa1a6c34e833900f6391c6ed8ec5009a079c072831d16aa2d3c359861d1d8208b424385770e8213643e3870d023901ee3298647066a055419c877901b201ec71f831d1bad10b60af855b24f23a820afc51f03820c74728407b86721a6c34e886b10da2d1c5a7842b0a3e057c305842d01ca395c76d848703ce15dc26c9263023a1c2c3f386d10e92003c131802700f609ec0468dc68f2f278c1b589f48ef3001434e8d7f1ae64d946d1474d87224b7c3298647013a0cd40aa80050d36360c72f8e391ba239bc02680e5063a18c4243857709b2047438587e70e7e092c70f81e304491bce12885ee8c631a6c7349373084b1acc5cd4391884a0e446fa4425812a0afc04e86a10d361a7c21284890c62177c37993050ae601c423385a3035a1d3475293851d5e36e47548449083222fa3a6c69b0d3a0ce44488899111a109c74746f3812a0afc3298647066a1a8434d86f301b202dc03884670e9a3a949be8ea7118636e23a6c69b0d3a0ce44368891113222340e08427063a391a379c6530c8e0cd4002869b0d3a35fc6b98d8d22a62112212c095057e194c3238335000a1a8434d8d831cbe398471c8dd101b20c7424480b700e221ec43b8467084e21ca04ece5d013a4b7c3a687790f2e397404e92df0ef2214c3a680d902aa1a6c2128ea51c1a4df475086f30c1602dc3828a3102ea36e2212c85325be49ec46d842517224d32212c33910a6036434d869d08ee182c44b8bf71132147c21280b71c2a201437d80a1017a1c146e148db8672214c06c869b0d3a38640ad8891016e1c144fe87e582ea371a3cbd179029603643298647065a04b400c879385be02da3bcc09d1cba1a8434f874d0ef2121c23e859922d51de672e809d24f6214c23e87791d4a3b0476283390d66486a3bcc69f0d42167c23681550ef23aac7288edb1c2a3b2402680cb265e10923bcc69b0a3e4a043bc8e0d1d4215fc3058d228ef31a6c34e833924f22fcc2bf8e188e9b001434d869d1b1a364c6d183390c162fdc42991528e0b036416d929c82ab055415782ad1c8105560aa8e5e8c4f147c74c4435a5fe18aa005c33126810016005922b000a) (ReplayFast.packedGroup 6 0xede0b183b184c609a21cecf07018a48fc09e909286f715cc2ba84bd0a69098e989871a844f1f1c3bd417387721aa41d84095a0c2024618e8fa8801700343298647012205cc00540919bde003404882bd0d3a0e5c0aa80b30c9e191c04a82510c5a0dea04ac00d057a1a741cb81a90c4d024600682bd0ca6191c34e8331034a0e4c04882e1245d02460aa800d0c8e194c19881a5044e02544298091057a193c323824b04a210d42f78ea104c639447348dc31c663b6415682830bae4ab2113c0d90c8e194c198929d001a06949304095801a191c3298331034a214c350800d249e1a7415e86470ca60cc40d283930d3e089c6f28dfb1bd64b7c6d3809508ce37dc2cf857f08922f6413082e11515089e006924f0d3a0af43238653066206941c9839d015e089c702860b1c55089e34d869d044e147c419889102ea36c413082e11085089e057862d044d0e76006924f02aa036432386530662069415e80b7073a381430584891d410e760068155057a191c3298331034a0c64327839d04a210d41bdc5ef06f63a821cec2bd249e0f0c34e83930a3e39441138dc3009a025405e8be8863f200c38a42cd80d202fc143802f0101089e1138e68859301cc0d1839083931a7498b409381d20092006d2eb1bde3a24049800d26561a8c32986470d3e0724164815504820ecc14c8e8f059a0e74215832f063d0b3619c869b0d3a39cc74c851f14da09f471242c99b9a00320e4c00d038309140aa415b833202da0aac0051b15024e744869f0d460b341db800d26561a740498e791c1e39841cd815a81271a7c35182cd076e0034995809302aa070406d81c908fa090414c84a7253a4cac35082c908d2109411b914c85931a8c14e869d1d0a38648c78e268393063434f86a3076e4cac0e4927b1cb239bc702847701920e6c12088b10dad07060aa800d059a1a7c35183b701264cac120829905924b3c0e042c988de11dc76641c1801a4cac166869f0d460edc0aa82c906721a8434d869d08ce07044478897084e222a0e0c6a3001a4cac166869f076e024c1208155059206340e4927b03810c7e2128ea0859339647378e050736181462c41c183820b2470380bf1b510b2606480bd1b65070605086f910061bb40e08e071c4236cc0ba802f050602020e0d18f2519055600682c9059a1a7c35183b72586122c31582370381024e99580051b0e05541ce8092859b0034002855f001a00142ad82cd001a09140028da3000a4cac18f42cd801a0aec96e800d000a0b342afc2451b190b360068005059a156e1228d92859b003416682450ef112069288268859b00349958095048a00146c18339059900360068dee838b069c429405d80764512006ce891d1e003402e86530c8e0714750832d090218148ce44818d3a2f1462f836f16cd10ae0ce8852884b1a7419c8630863f1a746c1833926c509d614380bf2445098e28f837a844f182c76d415b86722f1204ec04d044d024e002869d1b46360c6bb860b06724c3a006c05d0d461a7404e8075058a09d413c81eb054200340688093013a0b14966400d813a1a74162807504ea09ec02e9287031a01ac0ad8e471cf2383c026839b01920034911415b80ba027416292cd0d4601d4162869d04ea09e40f582a104f64a1c0c6806b000a00340ad848b016e033c1318d8682b71a7c35183b7250e0634035815b04c6033c0494263800a35fc6bb9291009a0e6c911415b800a1a8434d869f0d3a361c7038e81019e147c05b84810b3e39ec2bf8c3d17e60d94694409d8da63a3c02e809d02b6157c34d91490c4d0716351869f0765056e04e848100ba4a1c0c6806b000a1a8c34d869f0d3a0edc0ad8d7f1c7238ec70180db06720e6c064888717862ef4215851f0142394437c8573100615e439581c5038e05d409b92751b5d056e34f86a300ba0edc04e9287031a01ac026815b04c60ce40f38425063e382c02684810d3a0e6c0648bc308563412212c05d1ce5098e34d84810ae615e434f86a3076e4a1c34e8e591c0a0e6c064831f04c62f0c215927c863f194c32386fc84c7063403586530c8e055c0e287310fce1bfc050842b0d9e316a0afc6ff0141056e02e86270abd0556002869b0d3a360c6c38d7722a60ce418f409d9c7e01740aa9287031a01ac026809d02b610940af833903ce156c13d8e7304c61d2c3e387011d2611bc959455b81ae4a720afd2871cb2398c066815e884b122c34d857709b2151494386a30d421a7414e8467084a0ce42ad8e7b1b7e09fc5378a6d084e29aa2adc46f0ab636cc0669263242a36922adc46f0672035c34e80c10892498c535827f0506374c710814b085b00e40324425a50e39646d88e63017e057e237927c82b70134943818d02b6057c19c81e7084a3b2423780d700d63a04066842d0141057e2128e6882b71a8c350869b0d3a0a74233815b0672156c0af8e7b1d9209fc28f8a6c8ab7370c212c51f0abd057e34d869d089229ac5eb827f0a3e3a020adc69b0ca6191c34e8db11cd2398c28f844917ae32d41b7832d16ed027602e8155250e1a8c350869b0d3e0edc0ad809d019e01340c6806b02be0ce40f38425085b1bec402874504c609ec94e4425884a39ec7088ec901924d12212c46f014203340658e0682bf1a7c350859f0d3639647028e691cc60e6c28f857f1879056e34f86a300ba)) (q (ReplayFast.packedGroup 6 0x1fc601f80d1052e023237dc16124821bea3f7c1e705a70a941694003854a01b416884350ea2000c3f5d2bb00a91fa61e283f48fcf0f141fb47e583ca00ac3efc2651d6201523edc02f03ca0204988826487970a940f282d385a609921e4c3cb0792196a3e9c055247a1bea3e8c2cb07291f260cd81d68f8f1d843ab47c58e6e1d1a3dfc74f0b051ee609c86fa8eeb09a455187748f6f04bc199c6850659028683080a106320ccc83080a10632420c7f081e7054e058439d8aa304d20ce485c4333a1523f6c83d82af0672079c134874725820892195c32b0c9a0cca1e1c195078510d6152843486e30abc1b8427580d209d203dc06900f51dde02687768f6b460427647b1879a462a106c0ff04191eae03693208f43031c94a47918d3a46c23c7c18526a91e36034921c8f130ab495647878d3645f202cc04900b10156024805480b7012402d40578092015a0aec06b02b908960268224810b01a4042426580da09920b1c06b02c502060348080886301bc2184229809a08a2116c04d045908ae026822a823b012c08e41198096046208dc04b023510be037842e886701bc219408380d2020a043c069010d09a60368268876f19741db47658ff61d92388c7fb0e211c8640387208d9b1fcc36647378fe61cda3bec803243d1dee40187908ef31e243c347738f121dca3afc7890ebd1ca63c487288e9f1f4c3e8474b8fa61efa3a2c7d30f611d0e3e987aa8e4f1f4c39347418fd21f7a39ec7e90fb51cd63f4878e8da3202c36847318efa1f2238dc77d0f6d1c5e3be87a08e2b1df43c6470b8fce1f12384c7e70f691c063f387308d93201436446ff900a1cd231dc7f10c751bf63f7863a8da31fac31d400f8da2003a366c6cd001d1b26364800e8857030c024842a86ef0ce40c682af06ed058602681608df70394025925c8d2b19f434a46f980ea46e234cc65d0d311bce32e916c8dcb010c8d746d78cba45ba367c0db229510ee03b843a8b9b197c2e6443d80ee10f213cc07504f109c603a827084e701d413946c780ea44f213bc07504ed0d1e34e83468a631a6c29845338d3614ca29ac69b0a6914be34d852e811f01c4047408d80e202322e9c65f0ba5173e32f85ce8ba3197c2e844d78cc2135a18bc663062d1a4e32e86928d2f197434b434d8d3a0d321a4c69d06910d1634e83448d2301cc895416d80e605b20b5c07302d505c603981708a6f1a6c29b400b8846002a0e4c0750391194633191848c7f0f348bf4631800a364a313c0051b0d167e0028d768abf00146b8455b800a35d22a8c0051b19028605090b8886b1d0c132442ba64a0152050d09d0142420a16cc6e50fe61d4416c40a1814241847f081e700da0aa419c82690e8a20143a7901105020b5a050c0a1084b051c0cc924287730d6414c43b78cfa1a421b8c06d067209a43a587c70dea0dc4000808085af0aa406482d687630e640eb437180da063419c83b102b9099e03687310e5a1f9c40287490e2e4922050c0a12172099c7ed905b20f63e8c035818d0672039402682b303ce0c74134839d0e8e1d143a587f3100a1f1c38487750e3a045c08e8e1d06fa057409b83990362154c80690af01ae06740eb426786e2099c84182a900da079c1db8f8b1e7e0ce41348745100a1d3c13f80bf05a90ede18e81e700da013415483b71e8e09fc69743b7863a079c036804d05520ce421a42678552415c7e68f9d1eae01b40c6833901ca09fc133874b0f8e1c740ae81751bfa40121b8c3b721063f840f3806d009a0aa419c82690e8e1fcc39e83711f51045e0c6804d063a045a1dbc035019e415c7e68f9d00da0ce40c683b7019a0324838900520e610941dc813700c9109619c80cf055215421dcc0e500961d1c3a587f30f8e1c2438e811902c6136426e851d20ea16448b843b7a0ae0ce406782a9253a154413d82d285af0e6c16b40a1814242e21cec06b076d02861dc839d20b6415c7818fcd1f3a0aa40368339009203140c680e50856058c0ae851d0142401409c839b084a41d42ad87470e8a1fcc40287090e5a4d549b581c68ab70314024806d055209a400180550dca1fcc3a8935e884b03940368425251d0286024806d055201e40d680d10aa21d1c3f987090142157c08c84b30a421ee4405871f02fd02863a288050df61d1c3f9870901411546036807104d2099c0f2827b248a40d2212c7470e8a1fcc40287090df6109408c442b818a012419c806d05521c6438d87f30fce1b943a4826904ce000c13d92e5259240121e1c3c3256a04742aa870d044e0df21e1c5530aa24c2c1be439d87720254159804d073a3bd47ed8fd51f1601b40f3819126ee489c7e2873d0fe61d1c972827b04c90e76159804d00d6156c0c682b3073a41ea1dcc3c3012a0ee2050c0c500920aa405085510abe04621dcc3c307720f0c035818d0856416c82b8f031f3a3d5c1548339009209fc13387470fe61c2408b855f827a41ca215c18d00d60134159842b1e1641ec7d18f610672079c07280bb005209a43a387450fe6201436687090e7a1bec007811d045a02841de84d90baa11b4205442b85660134035842b0ab70ce40f3843584d21d1c3f9873d244d10ae159818d073b0e747cf44258aa202821e1d06f21523fac8478f231ee60a9c03581e7018a09fc67f43b99f9a3f6c7a38fd5009a0acc034827f260d) (q (ReplayFast.packedGroup 6 0x2ec7b480010122030c04d90610006028480882bd0752066c97283b1052a0a4c82186e10056201402d40a1800202440619061013640440f392e504f609943a392c102c20c642128095217102661d783ad0d6102467f0800120c2000c04880991e2a123c05c80a0819712d426b40999e2a00f405c8a6b0172026c13480992022032c868803d08be175c03888c3057a079c7d490d501ca099c941815b0231175e1d283ab1d1e3a34358448f9ed202f480842678e8e099a134c19b0752079c967827b04ca1d1c960825102c24aac18c85d681230004830870504d2123c0488edf017a3bf2048c037012109a683080011e2a00f485c809183ce026c19c82690e8e4b0405c816114d60242382c70520c10dde9a583768e0b1c1478a448f9ee602f480d41178c921a4a004c2f7062d00068419061000600040048fe10e92060c0c082bd055a079c08b848f1e9600a402a86e10e724afc0b0826906320cdc1cb448f822e1d240c082bd055a0ea43ef41178e9223fc24780d300e2063c0c182bd022e40a4243878891ff060c0c082bd055a1b1437083b1075240423f2c4731ef91d263a481e7055a1f9413282851ed11f7e1d886e10fbd1d2615687490dc2079c95f826504f61f6e06992768f13069405b47498d8a4c34821448f91fe410a004cfe100024184001800901a6037485c8a31055a079c19c87e504d1020e0d3812c8013000483080030e92020c0c68a3100123dcc01480550dc21ce43c481608013063451882ad00124b92041c00320c200043a482ad03ce01b402687db0fca09a419c8f730052015437086e30dce1ce43be86cb0e0205842368319084a406c0ba80830386110c2bc848f095243c23f2c2ad00da01343a38aa325764b048ad8055255611b401680290baa15c47bb47db8006418400087db055a002493b47db855a079c036804d067209a43a38aa3261a4aec960915b0d8a0154955846d005a17542b8904e8f130c642124749855a079c3c48fb3067209a43a392bb0d8a01547cb80290e911e261568a6d247e0c7485c4749a61a3cfa004c27b05261f948264001a0c2000c0008fe10012036478a400980123c52133c26504f60ba2004c26700110dc6939924a84cf028415687db02ea4042050c19b075205340eb40098142099c0508f69034a0af403880b70012060c0c78487205100260d282bd055a079c026800884cf3da408b82bd055a079c036804d24ee002413d80b3035209943c4874715461754941915b04ce3ee423c91591f75099e072811921aa056e26e90d2822f060c0c58f92814302841d491788143066c15e8fa9055a079c026818b1ed200260368071259e02dc13d846d2595000683082ad03ce01b40268003022e036406980dd01c23bd47918efd1dbe28c4796833902ea099c05082690012070c0008aa30dda456c2478082822f3f8483081e70006056c3a4811715163c8c142837095170ab43edc7db0496410a08bc2ad03ce05d477e901b006e0ce4134874725061cdc08b8f9301ce0524125810720020c2c017828304051d2615681e70e0a3c8c19c82690e8e1d24941934b022e27a477481990f8b051c0eb4705a1720ab40f3833904d21d1c3a492c126961c144f491788e0b02540b0415b8006418415681e700da0134382815b14621f147918edf067201c4134874715464a0c8ad811708da3ba405b81a71e6211e43168f328f8b3da451882ad03ce01b402692cf04f60994551915b217201c423680b703ce0ab4967827b04ca1d1c9608035011e4c34545845d055a094482190d7218a16f401987c495172a2c0d390d508e24342545c09102c1056e3829061055a079c036804d15163c8c76f8339031a01c4134874715464a0c8ad811708da056c7744a8ba0c20ab40f3806d009a000c5458f7306720634134874715464a0c8ad811708da3cfc0cc814b22f202dc40d83ad06912a2e15681e7259e09ec132874725060b848bc90b9022e3ea2536c18d03163eca382d06100063c5415681e70e0a3dcc19c803704d21d1c94181171e7e29ae0a48064946306340c1901a940302ec014805493d30e641bb8319084a025246ec5430d61002619c82af063e4afc46e800904d123fe1d482bd01a60a4c17448dd867206340ae48db870602da461c2bd03520e42446c1a911191f160f282650f8a081245fc109022203ac18b400380064272458c0e70269225e365872c8007000c841488f87920fda215c02902ea10aa446c2cb22ed222e24384eb0811221e09f90d290e74af40e1486d890e100a3f7d11108f2443a001c00320c2032414087ee8fb70a0c3ed486b85de0cea429c30d0eb21e041cf44a588fa1292422c0a7014a0e4a421c2970d61117e06a845f011d202e1e283f28ff7008c1fa479b8efa492a169c77d0f35000e00187fb20c2031416947df80aa00a47b443b183ce1ce495f822504d20c6419b838c84c709fc01487de8007000c80840a182ba098c13440038ff6031483081e700da02840cd80d1000604dc972827b0761201e0f7822090074aec02c47f1891215c2001c19b018a079c15288030fe24b9413d800304ca0e643a392bb26ea201606880051d1a434c3e8841b21a1200e82180c5054a09f43f24435859618ba1d8c3b108691fee8088dfd1e291f462c781dc8baf435c2eb87d121b11fce0d2924285a7079c7b4827f05a5) (ReplayFast.packedGroup 6 0x84442a428580361abc44f811300e201d417a866d050a20b419187630eca1dac3c19121073e0b3c140829d10490a1605580ad071a227c00c8135014601dc038828510620a4c0ee8e0100e63f7a142c66d05ea044c14246dd80e620a4437887902ae06e47e1436d8cda0db2215c35f10e90db6191868d0dba2002184c24b07750a160ab833d23821db204ac6631969006e05580ad072e00640558135119e227c0898095003621dc418835510b610ac3e3401b812a227c142882902ae0db400c80ab025a0524212889f026e04d4008801b106621041ac83089067184c43d4285812a109444f8113050a37ec0ab883300e63f7c43ac36f117920ce0558019026a04b4212889f012a0db40a481370022006c1aa83098612043c25a8832907f12ac233483380ee0034057801d00e6382c46b8ef1083e46247f34285850a20b41aa88270f8e0dbc41f428580e201d41af87c721023d9c4138359050a209204ac09500ee00341b686b09063109443b883110650db600c80110cc619840874095812a0db2418cdfb11590db6212887f107237ec45a86c111d9025600c80ab025a109409a88cf113e0db40818095105221d443b81570962141426587a3238620c4457c54b0a4502562bc88cf00e201cc04a88af085620cc473cfed203e05d47ba48cf80ee01cc438c4bd0a69025604a836f107e055c418c0af015a01dc03a8073119e18b42828fff1fea3f643058906812b02540ab88310a0a382a04ac57900ee003405780ab00e63fb47e1857d06f602521b6c57900ee003400c80ab113e04d4057801100e6043c25a853506da215442d882702ae21a41bd836f0a9602521b6c0ab003204b40a48425113e04dc0898e0b0a1e0db2215c36f11cd0db6038807510e21f1c1af836d11ae0ce47ac8f050856402246bc07700e201d40398fc11fc23d147e88ef1089e02f414288c98052015c991878c8f8f19b417a830f0f8e0c8a457c8c90a0a235a455c8af0a0a22ac1af8874915f22bc1af88789c1701d40398fe5210e0ce485e4e078cda0bd41af91dc9c0b19f48e54d9386ae364a701c6af077537fe03880731fca3dac0ba90129123152c4484dfb80e237fc6fd8e019ece05d48074dff80e63f7c6fdc35f06d622a26fcc127096a135c27684870ae137de352869f03f307dc0fc865a895315d405284a89beb03941474df1887a110429e8d7e9bdf37b4887857f204d37b62bd8581205137ae0d0834302d537a606e8de7833a02da6f2d0c90822436a6f1c47d094d378615c828b03d609c26efc5f91939377630b8d5c9bb717dc2f98c989bb3356c30b8aba901320243fa4dd7897e13a41e8865a9ba729b48934dd1a4ca148a6e7c5190e361baa3f2c7e51f0211dc7bc47e588de1f926e6c6bd0d61372e305843082bb062c072815c9b9337cc24c4dc7a64602026e1c075058602da6dfc2bd07290a3e025828e9b77062c0ae933f023136e602380249b6f0794141931a9b6716c46d8c6830cb536be05480a70c5936ae24384089aeb120c6ba4da98cfe472a6d3d1bd0f0536961bf82ff068915562aa86230d69368e1b792089b3b0af41cb4d7383a614fc6b94d9b895e13bc2654d978b0a1d3c4094d9385c20eea6c6c211062d362e35f86b09b0f14fc3584d838a7e135a6bfc4bd0a610446074816a82170444009810a9af70b0c1ca4d77896e135a6bac3cd080935ce2d1859d0776230c1da43f98c021a4a1f8c3f1002e0fe26b8c04108b20f1c1f94d358cae1742697c54b0b0934a617c919a8a53154c2944d23895e1e94264433f86ca0cfa682c685065d33fe176836b064532d61aa86b098b70fa42e84c3d8eda30968de816e97ef1a14093832e97e715142984bf189e6482a5f4c35d068d2f5e342812709d92f0e2d78024972b152c2924b9385860e4a5c8c53d16892dde3e687cf0f4a1fe426586330d192d3e5a7830e96bb16bc2d68024969f18d43464b47896e14ba5a2c65f0d612a2e1a986b094db4c241d04a3184320c5a4f4c7690e3d23fe1778340912f07ac139488785c20eca436c06b00d206e40bd48058ff21a323efc4b10a4d1d5616183430ea91f2603784770ef91e2603880d1016d1dd635784628e9314f429a47058082023a2f4c43f08820f1c0ef4095812a3fba2d0c5a11e120adc78745e5833a037c1e045d7a4e61bb22d0c2ab05523c9a2cdc035011d14ae2b484bd0a5d12060cf80ef02d50f2e2958690875b1684353859a873b020444b81c284c7031415681e704c50a4e25e85390ac214ba07bc0e9032e05aa050c3c509d621b204ac16b245203dc297400384fa0f2a000d0830002000c04a80a10186031c05d901121a2001409b8f69075a4b9401e82950526076c45f86610b1d028678a80950172000409b809a812b02540508001110e4042134c5e50bd2196a04acfe1000603748308001026e09a43e48003000241841348481030206640ce90b9055a079c026806d0672025486a839d1f51120606e848084d30ab40f383a904d1123e2da865a890304dc0eb426984d242e21d6c3ad01ba4b9401e8293011e22fc2a1866101310e76072839c88bf02c40eb40a181423c521d8c2950d6102860018001026e02821d7c2bd05d10e761e1839c84d30ce43ba89e884cf0f441e7865a82b701b415783390901028606c809b806e0192048c54108c5000684180010122)))) (q (q (ReplayFast.packedGroup 6 0x19746c5500d91fe4754978500990121a32306c5a90c3a1832802c54f0b09400617082a09fe317f42e64feb8c1e356a5f8c66b17e13f6e28184ef19013f663d6875f23a53f5617691f7224d3f4e1f68fd1843e17427e6c197016d3f1610a85d09f8708542e94fc18a06141464d4fbb842a17327dcc21505413ece0d989649d4f3a9c2674fa9837205e27d1c4f719a93e7e7b48a4a9f3b3ddc62c4f9783e20b0413c4f938c1e343a7c5c0e9021d3e060dc8c5c9efb140c28284ef19093de628184ef12e53dde3078c509ee70b8c1504f698c1e29127b0c60f1a7d3d663078cea9eaf2cc430e8b389e9747b42654f478a0614145804f3f965a183c59a4803818e200a132c06904c9368e3398da2873b02f41ce415b831a056a1b8c0c306e13ac625e8bd69c5f01a471744a988fe12a26edc66b1bb537ee0178eb09bbf19846fd45f38be6377a6f1c0e11bc536ee0728dba8a5312cc29447ab855e1eaa71bc46f1c6d3cc60d18ec09c4b06647124e33834a38ca793c36b23c51e3605d878c8f0f00143c34f2380d61a6c0379288915b0d644564f158d7a38121e5c1a307951b1e16086c6807f00fc1104f0f80d601b447f4f0b89160b1405b46db8db644b2784c2ff06593c1e13e82d6845b06a42b941e783ce08b2782c043021d3c0e86b90ed0c164222660ccc11aaa18546644cc18c22183c6604ddb89e612bc2714d678cea19ac3388d66992f1a1434184068fb3326c6ed8c9680ab00a402a44e589ca1f6277ed24102353bd60f182b30449166e067859a9dd300dc073814902113b9e25b85309dbf068c0884edb818211cc03d4ed98cb60f2476ac5b300493b3e333920d0d693b361e291409c6f0efc222842e9b8f0e5c1ca834f23351ee62ef8e368df307c437c40558176371c02a4371831604e41b887b88f8b066406887c49caf0d6472b462b83d208f2314c629016a18aa24ec2a9019a1272764c03b00c93b160ec890f03ad39ee73d868a8e6f1bc439b8204899312c42644ec3a3e61ad2760c52d02d93afe0c280c9051d3aee32f890e90e7061406188728fd71fac3974eb98d0a0cd2439c13910e60152758c28701093abe2d585ca9d571564398870e8e071c0c24d4ea984c24482753c7ad0ebe0c4a752c66b0d193a8e0f387769d430ab49554df98d0a37e23e9c0290fa53a6640492d09d1f0a1c9464e89827606140e34e858cda3a0693891d290b7216c0b74e7f8eb2474a73dc6d10fe939e62d585cc9ceb1d641894e738c7218d426f43b188c20ec2737c6670d69393e0f18e4e9cdb0d948fc4df5831637d2734c759061921de43b868e917b19fc45e485385da214a733c35d0669398e78c813b1dcd398609c90148f7f1ae43df88129cbf0e7c72ec779102939663ac830e9caf087469acd35062d394634282669c9f0a9c3bb4e4b831606348ee4e478caa19640fd4e4585fe39061a983469c77078c15a809c9007125c401879e8f2b00d406780648f171e2c3ca4e39a306101271bc489080938ce16393808d9b0f1c21d4265805e0ac40f282830d9a1d1c1324e2f855602fc94d42b7832a0adc9b64e2b8316039408e4e278096064c9124e25828e04ba710c52d235908b6156822c9c3f0aec14681f104e5387629e84370a553866536868e9c2b18445be4e13998a18645594e119992186455a4e0f8c223312706c0df0b39382e3088cac9c0338043b84da5869e3692700c74b0a4505ee8e3817a9bff1a741a786b09bf712d465ac6850cb5243e3609194920f1a1427648318c6618d441849038336370a47bc6670d1123b601280fb03ad23a61b583a091af4154830860b20d5233e33d88bd8d7e1a4a45ac0bb005201ea455c8ab106522b60388075043a0a7a455c07100ea0b84442c211053522068448f6d04fe429243fc2871eb120fe05780a300ee01c441f487b83a60eea37ec6fd0e86132243cc7430df921de3fb875902dd21d6286886f861e216e3af88010d1921562f885cc909f12c4265442b80ee01cc29d842a8cf319e48e84841895e13d42654831899620a618786dd8ebe1eb229bc07100ea0a72215c4b70a6904d60388075053d006e29b80ad0156006c2158397003202ac09a91cf107601c40398fdf084a380229bc42b0036227c00c80ab026a02b41c686dd105222e441d82f50156028c03b807310821dcc19e815711c612f41498749106214dc0ee88ef118e204c2a281b90e9e161c223901a908301cc40a883111c620e60ab8fde904b0d64412483180ee01cc25e8537121e15148f14829815e02b405580a31c0a1a9c35e88cf0ae6077431688291072055c470482980ee01d40398fd31fd63fb47f78fc31fe215f430588e88dbb006405581350146220470286a70d7a233c0ee86dd10ed10ae44f82850036227c41486bf085520a60558019026a006c702890a885722041b7890e850b10ac442836510dd006e03a889f050a02bc056807700e618b400d8829106218143038fd4906301cc7f4482990f60dbc483401b913e006c142883906ba055c414801b0156006409a889f050a20e41ae80a300ee20c4149853b03ba22ac6ff4285850a006c05580ad072e20a2419c9030c26213a416c2e1053920a635786a7084a0ed23b1c8f70c1e240a142c01b113e0a143b1886e904b084414f47638d5e01c403a883310820a7414f82cf03fa0e7c3c0875925e2) (ReplayFast.packedGroup 6 0x142c27a8c80a67b33544c484ff18e9336666c898d09fe31e299cc97d09e22662270c23709c14cde33393358cd63472999c6670cda2ed2997c6bd1b514cb605380a50729410e81b90490c16410a995c3c5080d10b612d842d04a917d62fa8d6289c319c427053298d820252993c1151f554c962a28f26a6434c3c18b4c6d86d60e7a1eec3dd18d9374612183308f3b45543ce46b58ce2154c2598dd10d6931b61ed8c6ca637128424f80b69a0f269c2808d06a62f13e42898994960f185458353158d02196c76ac5b11da94c4e924802489c31ebc89784b30aa6138435c81131ccd4c462a98be895732ae42704be98fee1fd43dd912f17d2148a804c667201120169368805101d4c3e104821700494c363429200a61712fc6d95307a386479255ac6170c1e2ad2981c0cd05564a3297fc3dd07b631aa632c3dd07b6319297ec15f0e16156297cc6710966154c6e886b8a0b7416c6a74d979b2e1ae297bc6252519494e92986130c1e2aba97ac54b0a9e3402976cf2723ae0c424c8c54b0a9e2642971d1e11b4f369c18752e189da121c2b952d3a5a631bc27d8970a5af4b5c63f84f512e94b7e0548574a26744cc34652dd8a2231e283dc4b120f6174296cc4bf0cb54b5e278850b13254b4e27b851113054b3635f84ef0a06381464152c9892631da6bdd19b1af60d1a963c2b906894b16242843c995712f4932427383d609ca544c50d213d173e2d585ce94b3296430c86111531296665586131511295e52b8a589d73049c75c52c3802a008c1f94db18cbe16ac6d848af896222ba7a3cf4722514ae628285090a1a25d2959ccf30c262a6a7a3c5070a16324a58bc2ed0cda0c8257dc425229d2bd657a8b011652140c58b4af595f63d1c2878af495f72bec2848b12a25326bc4be85031319413624285749efb44a47be904d25654ade94c8344a2534ae489492b6a573334467484fd18e14ade64984f11a194ace66c84f718f12eb6333866d0cd22eb2958c4ab08c54abe2d7820b0ba14ab61a3834900ea4a62955c07300ea0d22951c51309f2143c4b952a1a542140428a8c7ea54325d427e8992a0434a8487b858120414a862be857b20394a7680f90f50afe43e294cc305060e00925adc66d0cd62d6a8c5d18b08d14a56234929381aa12aa139c2b904e54a46175928aa51f0f1c21e528b8cce21ba708cd6b0c262af2548ce110c22184c5485289a3da148a943cd330c262a92940cd69156f184c55d4a8f951e2ada93fc5fb0d2d49f63088cb2a4f7184c53252798d0608dc93ac5ab0bfa17ba72fce5f0d6d49be2a98e6ea4cb17bc24484029d9f153c27c8ecea4c7184c5544ccb86fe36943428cca919f17fc46752618bfe1bca92fd2151ad1479e27791e69db31a7401283051db149766d2837f199535de29d8d76a4b3153c9035157878e455a92acd550bf2327a929cd550c2e2ad28cad195062549460dc8584a4771a7491d4cfd8a9633f2925c1b12421492634185b30cb5491e2a9854b1a194916032825ca47f0b0c139523d8926160a91dc2ff1bbd48e62a98d06895b12b434652378a7612dc26b83c7008a0fd2919c5af04161732918c68d03fa40d2663c6670cd2331a917c6810cb548b617f83890689393e0648e4ea4571a0c76c4be9a3f205445f446d98db21a2a8dad1b511ed214e1b58852a44f011c1fb52258c3a19bc35a4aad846e2ab290fc1b9242120a641484cea43b153c35a521b8cfe0cb236fc5f709fa1b7c346467785da19dc36852198b5218742ec4bc38ba617341f68bc28e8b1d1433884af0a9e137a8e3c68306613f667ec8d9a9e13471c8934ccb8df23c2265fc07902fd2a3e30886131525295e309861114ad2a365468a8e96170d3c17f837f068d2ab63418f08951f2ab430b8615151d2ab65568619197d2ade55b861919952a36308860f0c262a3252cca590c322c2a906c2ed2419308e3088c22a42f0b3c14c52158a0a427e418909ea4230dac84051f5a3ea1a22906c1fd0619482e26281690a61482603c82a0a3ef47b426651e78a9e479a8f9c69d05fe36ca8eec3cd090610f28e8c2150531471e17692f8a383240430788f4a373150c22a847b09ae12e425b844095171a7454551b188f612aa8d7c1b90362269a800c3572001467681a868ca09f413c9075195a3ea1a3a8c7c5f915fd28762fc8a1ca317110423d846a9f673ecc508518581660e528c0c6330d7145fe0dc891aa2fb323c2898978812701dc26b83c7012533f62a78cfca2ef1db4402c6671009362e1ab8d8aa2e303a4083516f81ee16727f5cfeb1ad145b61af8dd2a2d70dac6e9515f8586456e0d08392a2b3183c6ae431185da0c426e6c65d1b99454e25f8024a28b4ca4346513d8ce60dac35b512b87a6110273dc5a90cd239ea435d1d510d543c60b791f525a143662828509192143568eb86b6a18b0f542e550af836e0b4a854c19f214703bc0b6509f8d1a3d2e3fb87590f4a3d2a847c3d50ba1420e06f84aaa1031d6c8e9507b87aa133283ac1b902fd3f0e3008fc29d5f17ec7574fb985c23ee2838c38b065d402e84f900b0afe428a837c61d1939416e30e8d46a0af18746784f798a0e3de2827c61d1661413627c850f18dd40d673a87f6a0530094183901b8982196a80ac60f14213a662fc8e9897e312bc5f84de59bca3c623e5d1c30f954046458814e9b17)) (q (ReplayFast.packedGroup 6 0x243c1cc8579098e01f476f817500f206b4a008137017a146c38486e71de23b8e014805680fb01140ba80bd020e007c073928f00fa248e09f813b1dc501f6263896f124624bc28d83e900fa1c249fc89770dce07fc02b8eeea51f02f477c8f8d0052061409c92bd038d3fa605280b3094d25be4b7807f12453f8623d928e9f1306b436093be8e57004c3954f3d85ea0cf23e4c1a302d51cb6057842b0aed021e0d686c10a7e021c06d85a28e5700841fa4087835a1b0429f94110b3a021c0398d73069e3b7a043c53f0d8206b4a0881370e56168c0a487c91e7a14fc36081ad282204dc1cc85791f12060c0e3872d0d96168c2ce8175111a110c1f480870c2e29127c4c1ad0d8214fca088149026e1cac7c447c988ba166a395c1ad030a0e642bc81c70e5e1cac94187c8911b11fc25347c98a7e1b042d184d30b3a11fca0983bb02e60d5c1a781a910663b7c9f2888d05461f2422a84a68f93012c29a857709b204640728fe10f923fa2a09c47f05c20b7c25383e3106602dc2b39140a82301742d1529da0424a72a07c5ab0bf617320cfc0ef033d503601b91a4a81700dc0865409a81231344b681b314315026a048a41036226c2a04c1bd037224822c1c47908e6160a7f8c5ab1fe1501e1ab82e1053150163ca8252a807039c09854019ed6404c9ffc1751dbe3f929fec127029d48c691885d2a7f7144c8ce53f9808e08829fbc6bd076d4fd633e8696822f08649fa83170d52045c2e653f58cae1732402c4f910094fce07c802487a71954298853507a64b129f8c6590c9a13b260dc6631835204639e8810a7df0d5400453ed843200229f5c6bd0d25348e2798d2323d54fa628f8fca8933033424c400f877e00cc007524d833649329b0c04926c14f9e2f18570a7cb036c1e0c1a907814f8e03a82c1016d4f860778f308877035423d8457011e005c21d53d3a7a61e02773c53b1dcd4f7e832831d21794f760b793db8dba366a3e9c0bb0fa539fe73f880ca7b3475c0b753d79e4e4f5672e935e9f5b0d7c9e84e619f5a398478d53d38ed64f46177833ca57b4af402b53cf82a24b9a9e6c76b06754f2e2a184d6895b141425653c98cae192419853c785de1b429e2c53b0a5d4f0e29d86b09a47348c3fb4fb986ae3ee26fdc0bf1bf54e0e29c93829c4b039c71247d181aa1f421e1c04b0785499e02592669c97060c7254d738d8235ca9e0c411005a015a6fac06b1be90b7617282dd016d4efe29f85a2a77b06c48e453bb842a39e26c6c3591b194ee61ac86b0a76f01141f953b580c602da9d9d1fd237f46fc0b74a6d94da1a2a8e4c4b1099647248fe53b1857e37a26d3cda726bd4ebe6b486111999202640488f6a75b0a8414f82dd04f14eae2a591e2a75301c403b8468a74f01cc03b8534a74b35d48a38462a74704a49d0d36509d94e7e0948330a69744a49a5411f823e0cc29cec12717ae1964682539b87d2172a932c683046e49929ccc5ad07ce172a9cbc5af041608bc18081faa49f493c00653958cae192419753938b5e082c11781faa7230cc4197823307252a063098a80a71f12c4266538d8a8a16724a1c36512854e2e0d48392a71316bc10785cca70f01140864d03a48e340c6935363a6c6318296cc2ff2619359e34292d894ff359c53f5385833635ea60dc2f71b65306660c84f30a12306a9c1c5611afd4b6e8238f6d05064222313d2db0c4d4e062b0859ca0f318d435c501b8d02406a81bc07300ea466a43fd07910fe40da9bed0b721961acc867536b80ee4daa81cc1a9068d3d7634d937c9ea33d4483e8f63050640f27a8cf5104fa0a1c7ae4f519ea209fc81c4a5d86d60d9452e537f86ca0cf29bed12919694dde23f8574a6e70d7c5664cab8c9632aa65ac4bd19694dbe1bd853285730ae4138419f833e04ba84dd09b1ece0a1c820536d833e03bc096536b878e0092816c57d0d6615ec8165369858609e29b3d37100191d6e198832d034a04ba186c75b06194d96243840499ff19cc67f5363982e0d7c5db535f86ca0e829aec2f719694d5e21c84628f6f1edc1955355a17a438c35990e69d7f039475f53538d0644a432d4bc7a6722f1a9a8c2bb0bdd4d3e1b28b3ea5470f1496e52a1a5464a829a6c33101e703cc32d5345a68a43729a5c68520354d262e68657062d4b7617d82fd004944a61809128950f2a1c5558503153944ce0d3814ea2530c0c01250fba1f625c42898c70a1f714342828974a133199c8994ffda13243ec19c8ffc9d87199c7614bc7978e0dbc5b450bba17616048074f4789261622681c54f1a0533a67a3912925ba33a29a3cb650c3a2d8a9a2d0e10d6642ea9a1c68509820c0c32d5341824e0caa02acf1900aa3daa68ad13d1a2a1ada969d0bd21420e6c809499d86ca0cea4c9c35f12c126464c8899d0aa6264a7bccf7925a5266e4d2854713354cf66738d0b09e232425accbbb06de2d6299cc36b1a2b0d945a94cd98eca203a66ac0eb01da196a54bc3030659265e249899694ff19a468a499787ae140c88048db8702236a4c4c997267913d666c93390a1613d46424925924a14242868922924b29fc28a892492f32624284850d12f1262663a85151311260e284851513052a0654b850909e62a0254bca9709fa29fa616cc2d0a1213cc6404c2d98ea13f466a4c19983213f46164997a682265c2788978a683) (q (ReplayFast.packedGroup 6 0x1a3c0a087130ffd428e35486af214551ce17b930c8673430484483391fcd4bee3338d389ecb0d6410880089ebf0d5417b93ef25f60eca7a9c021002e041a6f3c077090a379a6e5cdcb1eca3d4c13e8f5ea8e332cc30a8d2aa8df151c68e546d9a4a4bd469c546b869e0ed28c9d1930ae9486e35f88bd2436091c1d94efb832e0762674c2ad19d1398e7318efaa8d30bb44375467896a4ffaa32d1fb099d4ee633193b8a5d31a749748392a62312cc98851d7a3ae478aa31c2612441348e1ea8d22a2af0bb472c87f7225941fe3538463254e11a281fc19712b140ee10a8ff092db11648ab495981d205b24a1c94312da0dac1b789589b97372c83f8283207d372e143827f20751f661df8dca8be71f642f98ca49d4700b42088ea2a8c30f14012545f87a21742a2ec3c50f71516e253854109554b5607092d4844b0c74112533f8bce17b432d434d9c821be41a652d5857e4b5295cc0c3027e015a8cfc1f904f103ce122817281e303c407950fb830e0aa43be4fe184ce45026dcc3c91b713e460d3812e9d47031c02c4ce980da3a8a115d19f045530f622a8fe096c330f49e8415d9c564cfc0ae4b4b99d243ec95c85150a1e2612539c31700860422534ca4719de302c8e48d2c94cf14342898ce094bf2e9c62a835f1815297652e8b6106de2f0252ec36b06ca2d2a4c9c99314be29a41b78a7a93272974533835f14e525b64a1899312d918ae315825c9287250c4ab4efba0263bec09e8f90a6c72f1c9b14bbf96be0dbc5df434b86a60d2a549c615152534168948d04a8b304ac483400fa31a003a001c0c90005515e0cc812ea4cf01b49334aa38e0e2a8c3d548c981762322a2ac03d021d514e022810ea8a30abc169544f808226c21a5c34b03420d12a26c1cb075925160e5859c9287250c4a24b4986ca0dac5a4544b8ae64dbc05b53bb81ea05aa9a7c36b269d30de5c28be706be30da47ec1b923f91d8e25a922e88171d8c41988c1081617c42fb93bb11f93d6e10c8ff09e8712bc27984ca913301dc03a807306920d3435786590a6901fe130807e904b01c403a882480ff01dc038807500e601fc7ad8f43084e055c44c54498a860fa49d44e0d9c1a3c9aa23c42b00320044084544380ee01c4233440b8816242a9b7c69b015e02ac03b807326dd102e057801d0be2510c9fa840aa88b01c403a86a9053d499e1579266a88719ec2f886969f4f403c09c8fa69b4f0bbc6d354418cfe1a5aa1fc2ff206d50f603a807305fe0d2aa1dc0ad01460ba20e1c175038520b6038807510660d5c416488786ae221aa1cc07500e60d4c1a44d2980ea01cc1a88d28a86f35d48a384668f93008426187490f9214baa1ac353286209bc95b5433896e0f8c6c15431804a05a49564563886e158c2974fd187de3f42a17c29f01a7034c047542d8b5e083c62d542b85e60c3a9e9c36527a64d7aa14c6ab0d4a168a991d3230f194d6e20894289cd3088c12947d7833634122e0c7d71cd218dc2e0447ba6b617ba22bc45701aa11ea4bcc60f12f150a675b9427808e26c2a12c41508363acaa11c1e328430a9c04e541f88ba1c12a0ec23d04a54f0606393c0a8371aac35290a383963f062b3859c9a831aac35281cb0352167257ad0a31af529b63368a6c950f198c32e866115ea197c54381ff19da3f046a049b18cbe19843f3499b8c7a190c0ce819909d926464c8899b136150663418334a42f41a47d7831d2181097e1af9121073e097c90b541799aa0092a0ac74928273b7c29747fb802a1feaa08c0c50d89500606b81d8a7ff150c1f484d6a6974d2c01253b189164ec281cc1a320714fe6178830ea787012406282a502bd1fae3f586c49573198434d93c28f17152c73744318ce22ae435c429d8d5e0a721f0c3bf08621e2c1f053e5a6ce0f1c00653bf896a2f5a95ec53f251f011426b522186de0bd419d51a1850e02fc8d04fef81d203b42984f8f830606240c38fee9f130acc1154f0d81760162777c2c504f13b9623e84089cbb08dc12a44e38c72138a706ce5d11d11d4e70685988e6f00bc14387371bf51cb61aa83ba810f1c043a9407d817a021c396807d1cc7398c09f81391f553a26744813f02723e92744cee502763c324b7c01d07e9248e0148080903b039408c407d80fa207448e48b199aa041a40ec1ad017a1cb4043814e8e5b06b4360853f014216722adc51d02d901f6360853f0cc237fc03e432584fe0a94168407d8cc214fc3608f8900fa02f404381ad0b3a134c1cc85790ab60d540508edf08fe01140ba832500f206b40a7810701d63bc439694008fd74884168472d8042146c20f872d23123e3a396c029017a1fac744455b8a7e1b0433080bd010e05d419286b08a37248c77c81391f1911ee23d84a687a71fac0e34325a5d6156a03ec53f0d8206b42ce804502ea02f404383990af219846ff8edf0ab6025403e8175026e041c0738923251d01f603e86c10a7e02f40438175035a16743308dff1dbe156c04a890f1f120e642bc84c70a363b8c37387010e12071c0c08187030a4ffc28b84d91fbe14fc360859d1dbe11fc2698661103a053c458832506520e142bb872d0cb64c6c1e9481d903a25bc4ad892f26361f1c1c289468a371b0429f80bd010e05d40d6859d0cc237fc76f8ef080fb1b0429f80bd010e05d40d6859d0cc237fc76f855b012a) (ReplayFast.packedGroup 6 0x7f4120824f04d51bee1c781db1286403c85d8fdf1ece05d448b426b871e076c79f826b0df60bb4a758c5d1ada293c92589bc8df71bec6a789572402144c5db46fb9e7e0c4c3af88010df62ecc92a93fb1ec11bee4a3894b279a2552135d0e51f5e485c7f3908920d2405c09d86fa83e3387435783530f9212f49d386a91476135c8b794f1040e11642b58c49053607c413593b504a51ec63d892c4a9f3091ca79cf9705351ec625e94db282603ac3d852c58d5e0d4c1ac87c90d461ab470e92c5147612f4a6d94131aea039c11b87c914761a141988303020e010c01b8258a58b12f492484049f0326ac1a986af246e12f4a0949ab897a1abc1a98d7707ce0fa44d54c4985b60b8ca254a3b897a4e9ca7149aba58a504a4b4c969189228ec0d889aa92d726b44b581b9123935666a68f81149d315625e83530d5e504c62a8d590886135c1f392c5a58a53c625e8d7f09021ed26accc551ab21aa41fcc67d07f13566308835329e23034a79861108860d5c35786a91ab2293c62e8d6d1b4e06b40dc93811a9935661ab8cf30a0a35642a285611896353ca7bd3d91cd953cea7994f70c22427c67954f78c2235a2a7ac3d528c953ce30894f186b22cd2758c3652011297e5968ceb213e356a52eca5d14bd315635483590c2a3154758856129df2cb46758d3f242a38146ad4eb18886356625e86af23ba14ba62ac6a90d5e0d4c8b784bd09ae18546ac8eb10a8a3152758c6af06ae0d4c1ac86a922de34fc25e8d7f1fde120408880f729b63ac48a781a114ba4a728b7d3830ac245ba5f9c15117e5480e1b293d098ab18541ac835306ae315469f8a4506b20d5c6288b2d06a606e46d38c0698ab185462a8c0b148e350c59781b902de1d74393874f240605faa76c64d0c8a194c32c919ea9d749543078b2d174a326469f866d0a1e21ba50eca1d1489490679e833b103a490475054e98cae1934329865903f23e5c77785ee82e305c429a44df8966154c26f523d8a9e48f2a73cf931a2d2e3e3368667171d53966818d3a871b02cc05a80af253244a41c654e381f6040401241c38306070aa5ac53f29691d162788744a9ab06f4a6a547b860651ea112c2b304494876338921c8ec719843b147c988721f22192c0bf06494f0e03693c2893311cc24c4cab8caa32aaa56c641295951f62a0947c8ac714e42b1540d82925032771c0bb1dc53c360148f0ca49b0af49264a7f8d0e29fa5a3c53b168d4af625a92bc822f180408b54e189121a6c8d5895d0019507e06a941ea69b0c0c9a653ad86ae4eb2981c4732605537e33586de9957130c65553578a7a4d5a9aec66326b932d634d8cb494ff199c53f44f592e213d2924c301249131f663e8c8d0a9e3222233c63f1d9a119a315c62b04b54f16068870482db12d49e2816ca3d3010c8f441c3817a070aa6ec2bb1bd1536e083810b008a35da40ec18b1039536623a84450afe38dc3ce87a0924709fc4914e8f80820f1c22c83f4875702fc74743a5874a0eac35854d7858a225aa56c6490cae193ca04517f8d7e52b24b4c969036606f45094969a2fe25a2a6ad35f2612527a3dfc54f0f7d51d608a9474a9a71dac79e5193833a464aa68c1b91c19533e3008696a99b08e40fd54cb81ce04baa64c26f2335531e2d58c5aa98b0f5426754c3842a530662d865527fd52fe11b832aa97b197c89c54bb8a822a2aa5cc5ff076d52de2809326a96b4efc25a92d795f6360a36dc6db1e854b2e0d8912d23a34c249af508b82ae0d94a4b4fa786ae0b848e84f79a95e447c1a24d639a72055c5284cd19a76055c5294c6fa1163dbc13f90a69307358c30e8d6892e73e9c78847b78a7a10e41f28468825b1edc09641878312061c404497192e213f44c1497192e214042868c6e92e325c42798972930b3de496b8c71130a13fc668522b80da4b2a61ec4b708561a6c330856127060a4c95e80e9078e30f43da83ad084a120417f922b1ae942ee85d90bc95f7166457d859ca96716ac91754b184a652be163823ca95b0d54a5549e982ae06c41af91fd13d23cf2a55c3170c9a472aa54c4b509ae529e02287e8a94b0dfca51c2ff17ed073e0e7949ca9431e9426653fb8cce4fea0a1c04b0092050aa4fc51323d54f3628791ea98e7181c9e6497798e614344bb52ffa5fe31dc1ec8caca93b0b9c1dd549b827204ec77054999ea616d48dd8015020d3d7632f8fd31eb9525e8fc9205901a1dac3dd920482e305ac0b881a30a5d1f6623b87d8a92b01e413f887ea927099c2015491802a007c084445f814e117aa47c01f00464b0c5e183f6a91b01144474dff8d8237faa45c0d712055226117930ca2a703b48a940f381e60caaa43c56508fa0eb2989c1270d0a08dc3e5913706624d0432986450cae0e1c1ff92e126a6074c030814ea60b0bdc60d9312847744a409384b517ae1984682930d035217ac99f823b260a025a6acc6150c223562a42c1b31e8d504ea098870a9072d7410e85d0a9030344a3fc03d011d50261338406a40350240ed90128f971a0411b92012682049c96c86590ca6191432b84ed108a121c0d483ff016e4d4c15e80610086094a290c5850f9614822facd031aa117ce2f985f50bf217dc6a945f58bea356aa3ec63d0c8e243aa3dc37f161603bc197507182460bfc838547980864fbaa3bc2f717ed38660d88e18a8eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c25a8d83257a017408380e70a3525861bc9012914f1abc35483790b4607c41a98567245205741ac835704f62f244b08bfd03623f240a9810b096a360c95e914300ba507c08390271dfe3d3407580bb005227a422788a9114e2f8403d82a3263527a635686a308ee40c4134914c90d3114c237807a86f305740f883530d521a8c35686af06ae0d641bc85671d8a034406e886908be0e4c2b2810b1ea612d46c192bd020e469c0758a050ebe2004506912713d2305a506c56516aa1a146ef83350bce1012502c35706a6159c1c991d306262d540fe868529e60cd24fac1790e461c7c8de91c3251121a62b3845f072606b4914856510d24ecc6224869821606b425a8d83257a041c8d380eb10d23fb40ab8b431a7627a633e93f7176e196a434c4b51b060bbc1af93b317361a1419a93e7076e34ec97d886e86f305740f884d906b20d4c1ab86af0d5a1a8c1bc85450ace15949148af1164621a44a08adf10ce06c48e4815716323f2495e845f0b223b1408391a71bd20e4c7fb80b901c627a48fe8f8d1fba3fb438f82a906c6470c95a846f0a490de60ae81f106b20d4c1ab86af0d461aa4592859d06e206b40cc819b27e245cc5788b2315be47240ab8b191fda377c575415d86b20d4c1ab815d13c2272c4e683791e2a277a1bcc6af0d522d5a1b8c75306f105760f8835906a60d5c35786ad0d461aa451a8b410a8a05741ae83712012381450243718d5e1aa45a0835706a61a8c356835903e228d42a283711d621aa47028a4e86e31abc3548b410ace0d5c1a986a30d5a0d640f8815d108a075c2d18393057a0e3c5c98a0d096a360c95e941f020e0a6c9a18a130b8e40520aec35303e22d042b392290aca151435486a30d5a1abc1ab8359146a24742bc8b7f0b46042c25a8d83257a0174083801901ce03ac0ae816f0eae1d7c3ac912f0ed220043c091eb06e2285c33e93f7176e33521b8c3651e4e480c9af8f2506e23ed20aec4d913ea2e1480f8fc902ba3e525c2cb851e4a04e47da4b8587360dac74489e307221a1415d833496ff0d4c0f88b410d521a8c35686af06ae0d6451a810b0aca12d46c192bd020e03ac25a81ad0d5a1a8c35484e90cb62edc1db8a0305de369c9458a1696831aa435186ad0d5e0d642cc87530b3a3b14523c19916f2042a506ca0d1682282a0aec36b02b928d651a8a0705de2dfc2b28b41145612d46c192bd020e0c3c075875f10022e1432d8bb7076e294c893868f10de27cc3348a491b62287c2fc8a46976f17742b84b858cca19f43468a5296ff16643a9859d03ae06645a08a2b16f312d48a78d8296af251c7588b4f835a4e324e0c9c1182e4ef469d4b4387421e043c187590ff22d3a5a0d1fb109d2c9635786ad0d461aa43a9859d032e3b12575d37315bd2b8e0fa8eb8958741e49bf45d78bae021251dc35f1e79283e8c78b3693570d941af89f2911f28242818a0e8eeb06e49af45698cae4e4221ec4bd15850cee0d88da683e326ac2b485610a8a0d4c19d81f1097a1abc9d3835906ae1aa451d8e05024e1dd443883cd111e195c21e8f5d1e7e53bc3078cf324be3522447cd75024e1aa47028685097a1a8c4fc8db106ba53bc4ab860f193e3a646b447758ad615a42b08685097a1ab4351852d277605ac65a826700264d942d589f9111e2114255877519812b4e177928a94770d640f8810a944b0f6ca3249ffa2ee480a4eccb2513b206e457549f98d5a1a8c99f833493570cec25e83530d5e35fc2408906928f47448f546bb97ce485460b43f9837a06c44ff433b98aa0d641a983570d5e1aa419d83f9178a1aec5128ad313f2487c90889ab17b11aee3578c4918023054501921f15b50fe619d835306ae1abc62a835907f2317c4a3836f15c61aec2a291d702dd251e1a986af128e40ec70e87c908090fe61a986af06760fe435d85451682158451d8d4e96834f647934a3b8d5e0d4c19d835f07f21aec2a28a3b161f39fc7934a3b94a225560dc90808d7712f44aa43f986760d7c357835318aa0d641fc86bb161e274451d81b90a8a23a46bf878102a2534a35dc35306b2315419d83f90d5e12f43e486bb0a8a2b0ea78852e8d772ce4a6889dc87f31abc5868c49164d0cee1ac8ac906ae0d4c1ac8c5503e2251c56186a906762d0c90a83f916a50cee1ab835306b231540f8894715861aa419d8b85242a0fe45db433b86ae2d9c1ab835306b2315456184bd0d5e0d94177830f1b4e1d5c0dc912f0ed20cf419d81510a6215144f686070d752b0e35786a9197a2dfc5ab8ac316822de42b0859d035a369a65ec6af173a31263e482930ac253c24a3c35906a60d5c3578946944b28945878be116fe0bb41af830f0eae1d643b487811f5a0e840a881b9270632f251dcf2729a22034584876b279e4e0a4d5c1ad2701251e4a38957a2b235aa4a3cf9d097a251c2a289559afe14bc24084ed0d0235d24a3c947101a1d6479f91d30f61252e94b870c928f3c9c3d8cba50c1e2eba0f8c4bd0d5e0d4c35481f1076e504c2ff8d7483e31a8c35686af06a60d647c087c903e21ec425e8a3b282649246ba49178c1e26e237dc60f136509ae60f934f194507c61a98f81097a1abca0a8f8103e226ac70e86af06a61f2425e835906ae1aa426b916f29b653c48dc83eb08b2076c00f80e701d215ac62486fb1cc6019405382790536) (ReplayFast.packedGroup 6 0x102c61085150bf217dc4b28c3f189e4c4c0ab8a5d27a115662f882971f7512762f88357142e12747dd8a10893b17e45044297893a0e74502844f0d521abc1ab835303e245342d181ad178a05bc3ae8297142913a697d8798893b0d5c2d58f9c889f0d641ab8aec873b0d5c6198f1506ae0d4c1ac81f1001e0e7462086af0d5216740d6827b093a113c53c93b315dd113e2848bb927662b821cec35718be0d5c0f88c41073a15141ab844f0c7212c4505815709d214941ab86a91c0a30d41ce85450ab20d043b988151cde181461845598c1230c2274c35906ae2b943548e05186a0e742a287c10e961dcc40988ff1cde181c618444f873a0d641ab8545089d127650b85091411113e50a8aed02ae113a24dc1570962113a21dc157096210ea227c523184a1ef221dce011e790e761a9835717890de60ab94968597055c4fa42978e4e47f4620405d842a330202ac0ad024e4af450283c5052d003e1bc805d21461aa4357800f0b32168c2b281d100aa0d5c1a981f12452063c09381d1257a28141e282cb072602dc9a0807508164f9c7fe437980ba015409386a91c0a1a14357800f0b4607442cc856521460d641a98357031e4af450283c505960e4c05b832f10ae229494888a8859702b414bd12906f1063e1ab835306b2063c926839317260b1c986830328aa3c1414d418f824e0d6435686a3272a4d049a193e3021e5154782801129ba0a6a02ac05d001e0d4c0f8835906ae09ec78a805482bb011c2e487e680ab1aa4851838f0d5e168c0d685990a8a48a402a815d167a2b3c7ea8a7882bb2d447068adf1faa305a02ac1ad00aa05741af8dd31fda4f5c668415d80aa05745cd89f302ae3f920aeceb106ca27c45cc81571fd9015602a8b6b16d22b4c56040559fca42f404f836f02ae311201ac09f0f2d003e1a981f100ba428c9148fe50d520174357800f0b3a00d40938424806b00d402e86a90d5e003c4a2875300aa04dc2bc81f109b20d648d5815d05b611f405b80110032043a0aed0b3215a0a5c7d2403580ba1aa4357800f128a16743a98151026e15e40f884d906a60d5c01a839d02ba11f48d5910f1f6e240c0c7881d21261c3438792350e620e3c18c8393058e0b2c83980010fde44440f3861d0ab90e76093838e82bb3eac26c813703162074387873102ba438a14bc18f09d100d602e86af0d52003c2ce81370af207c426c835704f600d421d8291052e0e740c6844f0936156424e909709d23e822acd0531f3213a628f84751d56207224ec13709b207943d58747250620747d5449ba12641447db81e515462072227c4d90296434c154818d1e32012406290e300d6147c23a92fc873b43e48799091031e147c23a85590f861c2c94193c3103a3c948bc8fb4806b00d485e415d8a3e11d42ac403580ba1aa4357800f0b3a04dc26c8f6b017e4e7401a815d084a3eaa0aec2a91bea11d48714087840e084c012403583e246ac869400f82ba3dac02e80550b22404c2b285670af207c41ac835306ae09ec038843b05220a5c14a941f01aa0e7401a80b728aa0a8c0c1813709b20084071812101d60de41c792d3010e3e94025800e810f03241688087038d0e760a7812128a9003e035907d207a42b48558fa503ca003c40e409f9356027c50c415d8b22015402e857902b909a68d9945282bb04dc26c826902b90de6342925b1a0909a61ac813704f60484809817503060e74013810e80ab017409b83530d5209eca5a8a051dbe1644a0f826902923f948098f6b02ea0152134c6a9296a3b7c7f28a05283e09a47b5428f815a0e4a134c6a9296a164409b857909b205767d5881d25061cbc0e19012813f0dbc4f2405d83e213641ac835306ae1abc35686a30d5209ec28d92bd140a041c7a9801f0032038c07380eb01d2027c7c6815d22860174a0f84e91fea3be47a4844f1f9105760258a05257a12d42cc85a31fee159c2b2845f11da1e241c98de90172035c7a48fed1fba3be41548191005221a47fa86cd08863b6c7ff82690809027e28d8359257a041c07580e7140a05740f886af0d461aa413d828f09d216642b2809f0ae217743b1409f86ae09ec1ac81f102ba146c147845f0d521abc1bc92bd020e039c27485990aca159c3c483530726258400f8f53003223b406b8de900d603ac25a8579013e22d42f488a6813f02e426c8daf08462584035809f1efe3d047708f851ec63dd43f2804b083a127204fc78f013e16844f484490f1a1bdc38b849a93d343d415490b0914f42b4797911122120124981478f92c2229c237878e92c306340c58fb48f1f3ef479a9117031611dc3c748b58d5a1a8c134862e914f01ac3c78f351dd6112402587028f1f01ac0248029253621a49418fbd21ea42c4715836b244513a68a48b78851f4af408380eb01ce038c00c8a05096a136435786ad0d461aa42ce85a30ace450c02e941f09d2453466a82690b561fa4221931b05460a3c7ca90271dfe3d34025818b13d222d2147c06b02ea060c7a08f7b1f0e3b84a4d847701860a3a28dc35902150de61ac83570d5e1aa41bc85990b3a291c1b8437982ba07c426c835906a60d5c35786a904f6159c91483790b46229c4b0851b134a055c3c7810b140b12d46c1478fa2860174a0f8ff51df23d24022810701c6039c7c6844f8f1e1c1c365844f0f19146e0d88c4502ae)) (q (ReplayFast.packedGroup 6 0x63e0c793bf15990b4e292858700de111c23780cd10c20b4a158c1bf001e07c41ac835706a60ac44958937127224b40ab8fa90e4e1e143ba894085630ac40df800f03e20d641ab833d15d22c740d891fd0e4e1e149af8b2a867b06fc0f8835906ae0cf457394d516450cf60d9851302ae47f4391871f0e521fe438891c30ed21f54346868f0286051490385890c6618d420e80c70a9a1524293833d068201bc22394508477141442741bf801e0d644eb81bf0a1e273a0dfc359001e275c1a989cb06ae273426c827b047627241af82f5224e374c1b687f7100206f40df876b0ef2448479e839f054a1c2a11dc23b06b20d4c4e58357139a251c4f0423b86b2273c1ac800f13ae0d5c4e681bd1222209c357874713a612d408093bf090e135c1e2823b08091d1e1ac800f06ae07c44ea884f0e861ffc8ff89db207627642fc88f713c11cc658e85051621063e58c8365031e0de2386c01112dd1bde1b282ca8d9b382c67945a58b5617421b8d03b14390c8e2fc85f7146e40ec51c42b186a60d6456d42979a5e2b7a0c7cb130a962c42007c6cd052e16941af82f50d521abc1a9800f031e3c540f884d906b20c8c1b8830f0eae1d6489787610ed21e048908f3d1e1e33443398da71a2a3c9c67f931908f20ac409d8ebe86e32cec59089df02ae4b9c3b887730e4e20541b88b4f1e4d0c8e36682970b4a07c435486af001e13641ac827b0b720c8c37b470b9296207237bc66d06be29b434581ad0fee1fd42ce876b225e151479e8e6d13c2055c591432384f6136400782970d9a16942dc86f70cda0d7c17a86a90d5e0d6438585150bf20c8c3868e6d0a8a16740d6935f1c0e1e043c1876b0eca4904190470d965e40ec599432385ea2034407876b0eca0c8492083228e1709ec26c800f052e1b342d285b906b22bfa37bc3590da317dc57f45b98cda0d7c17a87c7061e1d5c3ac87610ed21e0458b8f3d07420e7c1538e4b01ca04ec064894b0231169636683530d521abc0c7829706b2169425a8a0515f6151438645a5852e1b3435486af06a60d640078f1506ae063c3a3838f03e21bdc08585a50e6215142ce81ad029a29b41d08f110efe107c8d5912f21721c2c89e45a58cda2ff456f8be705da474c25887990eae1d7436885f10b721d0c2d28c0b218a1332398c2970e621b323a3cc1715ba48448e981ad0eae167489793248e630d641a9870d982a2c3c56d470b8c0a2f3237bc66d06d62bac61b8bfd05da12c48e987990eae1d742f886d10e8616942dc84cd218a2972366c29706b2063c0f88f150d9a0d4c5a846cd8d521abc37b83650e16151438694f713e22e640ab86cd24051c3656289c906f22b2a385c6a90d5e16740d683651b4e2b144e48acb02ae47f4333871f225e1da435b833f0c0e2cd237bcb9b13e62b340ab816f0eae1d748e187690e4e23fc0bc81ad0b3a1514292860917611b363b887730e9620548c085228937159ca2c41d180e20a6a0c7c6a903a2063c50294b5078a159420281d1031e28141e280fb257a12d41a990a306ae1ab43519249004a02b41c982372681113e1c9939c85970e8498492d0831f0d5c1a981d121460d64227835903e2063c24d81ad0596294224dc35706a6074485183590936113a24ec6111619113e24e8303089d126e0c7829709361aa4702854503e20d640d685e986ca369c1d087810efe1c8489791f906e1126e1a981d12146049c1ab93f1089d0dc659091fd13bd0b2e59c82ef061e1d7439385e883a3063c14b800f03e20d641ab86af0d521724366837103a2151416589211456143452942cb859626944c7849b12810b2e0d882cb0a1a34ec9d98b3a85972c641658cde86e3063c14b835906ae07c400785c90d9a1abc35486f70a8a07462ce83710256074237bc3650e1a1bdc398850d0e16274a37bcb2113be24fc0d886f68e1b53dc386898d123e268c0ab84b11c02480a386d4f70e8d1b3634284b5257a041c07384ed0a8a1b3438694f7137a1d1e6d381b1149d1c361b2870d127e1cc64888379126d1c364ee870b86ca06c437b8b2127aa47e237bc36502ae47f438f912f0ed22b0a366d2bd020e0c0c0738b390d0a281425a86af0d5205bc3ab875d0ed21c9c3668921134a055c8fe93d1035a0d742d189f922991b360b78a510eba1c9c0d885e9a3fa34e22e4c6a91c0915a608592bd020d063e1a9889f031d15760108017021d15665ae85a08a3730243078c0e873b022c0ef418f8d5e1aa40c78567025616740e8d3f10fad063e0c7868506b20d4c1ab81d1257a3d4c083912901ce4e420e8c51b031f0d641a983570d46428c09381d1073a113c18193f1093a15940c7449da7fa00dc08741d18d5e1aa40e885a301b64ff2227cbf7261a0b1c1c9439d824e1a1495e8a050ad2168214bc6a306ae0d4c1ce844f052e156435486af03e23c5450292bd04f6127418787570ebe1da4400855d0bd2285c62188b90b9117a6187875f10021d74393875723864b4450c8c4523fa055c0d6859d0a8a148c31987988abb2f249688a788ab30bac17682ef1bbe2cf224ec35706a63c5413d849d14f215645e085f917711276205835706a607c41ce86a31e2a113c14b8a05257a05bc3ab8769093a157462185c998c2055c9e88bc70b43377c1e291288abb0d5c1a981f1001e3c542278297093a05bc3ab87690ab2) (q (ReplayFast.packedGroup 6 0x136413d818f12be014431c82ed05e20bcc22381b9055e0c4c03d82b10f0901ee0dc82af0626228445191e107460aa403d87cd0f9e1c84388817902fe05040a980bf005e38ac95a83c30e0e148421486c880f706e403d42b18e261c9c3a782b0855f1d743a7807b9a5e305a028c8a103720c3c971875d0eb21c4c393874f0f0205e40bf83a302a602fc1548bd10a22521492881450a92014403d418f8d5e0d4c2e48007036e0b4c0c78df906d906de0078357189607c41ab82d3000e0d4c35481b718862ef434a8c2f055e30fc60e850314490abe0db81f106ae1aa41a9800718861a546178bbd05a6307428194f51f8506de003835718ba1aa41ab81b70d2a30ca0dbc00f06ae0b4c1a981b70a062ee44478157276605bc2be93070ead06de169800706ae09ec0db85c914f2055c50b41b78d5238142588a79142e22dc1a0884f27a223fc3d187ad055e470c394875f0a461f7c0bc92f10a92153430481b703ca48aa19ec6dd109d0b4e3548e0506b2001c59b418f800e003c0f8835905a60cf45948b21031e152c59d418f86b2001c1698353067a2b740c781f11642055c1ab8aef001e2ca40dc91df15ba2bbc1b28b3a86831db43b887a70e4e1d2c42781790afa479219ec357000e0b4c62e800f000e0b4c0c783530682300c19e836d96a6487c60b433d83e20d4c169800706822fec0c7800f180606e4452836d0d460cf44af8c1707c21d743a78d2f088f14445e843e1896a0c3c1758db10a350d061b6800f000e07c4169818f068206e41f083f99b4e34ea1f0c18f03e2003c00382d306da0d041bcd1bf11f90d064778d2702ae0de45cf833d06810de68e991d514750db6007800703e20b4c0c7835306f20db21b8c4b1109e47943ef84cd0a061524304844b0b7e00cc1f0436d86da300c5fd8be512be06e428383710f9a34bc4e04379801e001c0f882d3031e0d4c1b68c0317f62f940dc83710f020e8445286bb26264ce21b8c7a5109e140c5e8436d82de1d5c3ae87590ed21c9c3c0836302ae349c3ba8d3a86c7480c7d48d5086c34f4c67d434182de1d7439391fd036226b219ec6af0d5a1a8c25a9249052d0b4e35494b8831f001c9308a4e800f0b4c1a0818f000e0cf428788770bee17e41b0835718ad0d861ab903b18a10c8e8fa816e85a70d040c7800705de003c0f8816f0eae470c3b4832306c20b4c87887990c664bec0ab88ff0a4e18246a542d383e2063c003834106460d8400786af0be2102c2fb85f905a6142428a83631a7a338c4d49389052d0d8e81d8d3e85a70d040f8818f000e0c8c1b0816f0eae1da4007885b25f6055c169436182de1d7c400875d0e4e4f346b18fa88647063c0038341001e0d8419190f114810d860c7800702de1d7c40083410a1e4f3434791ff06e229221a0c18f000e07c426c86af0d5a1a8c13d833d06820db41b18379096a05bc3ac8781105e279c1fc91e106c224521fcc365143d0de60b787590f021d74393877511fa32321b1c18f000e0d040b7875d0e4e0cf40f8837911fa0d8a1bcc18f067a4854514436d82de1d7c40085b9224d0d8e90a816f0eb21e04513877519bd0d869df829709ae0f14924936486830d5c610433d801e0d5c625818f000e05bc3ab8769001e07c451e82d302ae3492169d2031a9d06fe6fd9285253d001e1a9800f18020b4c1a981bf031e001c2828be2800f0d4c84f89fb0372001a169c1bf06a6063c1ab921517750ac60d98145028205e40bf8589018e00ac71584530bad06fe1ab8353037e2f1214bc4b529c60f1426b41bf83e20d4c007818f0d5e1ab435181bf052e143c4fb429793fa20ac25a829707f2244c07d810109ae0ac43fb8759061e0bac176931513c61a149df83c926c90ac68f58a06852f0a5c4378667140d0a5e31a868d0ffe1d3c6978a06837f063c0dc81bf000f001c0c6c3a3228a1e0431a8e58800f0d4c14b8007233a199c60a400783722d0c15485bb05621a3431a830f0eba1c9c3a7817902fe21b49288589031a11c422983ab000e1cda158c7f70ffe1c843ac874f02fe4fe42c484530e6d0a5e0dc8b4305520d4c13d868f232a1fdc3ff87210e9e05e40bf92510b12063401780bf08e2114c44d807a837f143c14b86af06a6144c287895b01f612d426b8045031e1a8c0df91d90f021e0c3ac87f923a60c3c18986350d1616ec59f855917950a5e1a98888837f0d7425a86af09ae0d4c35686a306824d3c5e9418f801e07c41ac835306ae1abc35686a3037e0ac40c78ad9159e2b5c14b8ad5096a135c169850f15a10b4e0dc833d0742374c3c28abf0e9e0b4c9df433d90ae0d741a08abf06d62b7a169c54524a10a5e0dc850516ee0a5a0c7c359001e2c9c15881bf03e20d641ab8687031e2b9c0dc82d3067a15142f48b22867b4efc562835f1ba6143c57c42d3837e07c41ac8357031e2b9c0dc800f0e62251c591418f856206fc00781f106b20d5c0ab818f03720b4c19e8ae50a0a213c8e291e4867b0d5c1ac800f037e0ac40f8818f05a606e442c86af0d5a1a8c25a84d7067a0d741a08ac106de2bc21a0c101096a1a142d083c50cae2b8ca71433d86ae0d640df837915e10b4e0dc833c831f47f4391871f0e521c9c3d391c30faa1e1411d818f05a60cf62a58af085a716142878ae0831f055c3ba83a107460d7c1b18361031e1514928850f05a5) (ReplayFast.packedGroup 6 0x141e62886831a1e29146ae8c99046e13f42838d2b0aa610c484582ff180d141e6878c9909fa08dc028840b0be21a6c29c8cab10f62cb45f88ea519d61fd4330912f2492538c8f9850691370dfca35488f8d3632ac60d48898c36054a43fd1e904b121ee3418237023e198c07f93048863154c259832d06620d740898430823f0c0c08f450798a23574603850717e627fa402c365213101460288d3e8f070dfc5564051948a01443c186870be51e0e11b8aad06ba0dfc6288d5d23b220143c18d0f0ff24b64a4f89b290ef099c990405180a23da452140518d0e17cc0288c071a7e31440dc8c990a1e251c6ae48699eca494a028c5f1180e34fc64c850f1aba47ac92987f71eca0b843ac8b2d00a2397242bc2f710ae039c1984859835a0d746cb44f98a9e13e47614857a61e4fba427cceb242a2cb2106c35905ee083418b484985f246a410482170e62198c34e9153262a03f407c882a908f454c917482f83aa5272415c2f9069e46a43c8c2170f2203a408446f38de6318a413c36f2756152c0ab9204902712d429f92d6901f15841b047ef8a82168a3f2cc7d0a96154c63f47d78c1e328a3e7c36f225e1da48f185451e7a054477347c785c2501480047c38d8221ea3d5c71119311e9e1b782f50cce0de4893916d0fee1fd44008da303121dac3b0877908f248841909319019233a23cbc54127711e4e1758bf682f705ec293478f896a4c523b8c2db03551db605391608ecb02a405981d68ebb2c04497850115ed1d4e12c825501b201923a3c2e70f251cc617c8d8c8e23183c64f470b9932185c54246dd86aa0b8410886dc8de74b2463846dd84ba37f41dd43dd98f20f7464d46c9888a319a0f8c1dd2021063e0f8818e8d7701c4a2a8025224a18ce1f193ca81e303c409745ed8a0251d22f4c21d2691173e1aa86c103a60ed2241c21d05410ce62a09328812b14fc04a426586be0e82118d3df1f5507fe0db90fe83e70b0ca7641bb83764514062814482db19f4a67416582da05940ff863f228207cc35584630b3507ce0ff82450462059403885eb0c7e07cc2f385ed06d907fe118816500e208d412280630bce17b42f5816d08020ce405b81ff04c90a6e7cb829884cb01c41b686ab2836166c367846283ff0594030823100e2018c11a8401016e17b42f385eb048a0ce41248237048205b42e78265053606a46f3817303fe0db214dc061046205940388025098204843da41ff9d36388c7458e870b7a29720b2c231046a091403180610bd609241208483080618cc01280b703fe46ac0b2856b1be1099601284c102420c1c81486ad20721ed20ffc241048a120c20181ff0bd21be20ffc061048209242f582450de618cc118802501f205b42e7829b04ca1acc35d86c9141e17e40ff8a848d930a6c557904318de21fc13e86c88d7709040b682490b9e1bcc35d8d5a8d93182c84e46bb848205b412485cf0de617ac0308245046218cc13286b3004a03e4507829b157607fe0ff90428d6749546b44265853600940718dcb219a3db48448f0321ae411c8768847077e0992319c07500ee1aea304c0731f99120e0b68249048211f424185cf08ca33022ebcf7d21c916ee35286ad07750ce604b936684d7353486c8ce683e7025c006416d82da175c01d83c5080a02a4535416d80760f1412482410b76091430485d7223e4cac9b28405228e35d43f880af016a02cc11e801f03e6523c0b684b509da371c33e834d029a521c13583e90be60ce487490c121da3c0c3598c1084d705cc3fd859b271218cc554909b25b631bc82d81b71a8a17dc135463382e64a748058993292a21fc13e8f4e8baf1824122803b078a092412085d70c6602bc11894e28c670f142eb85ed0bd626c420184b501f618cc0fa802526d601d403886bb88160a6c6e58f03109118ce04b93e48c13091401d89b1078a019405180a9232210142f585e704620db40ac93e48bd3003c15045d79cf20fda2ddc03b0b76019401d822f078a08dc71c932b098217269b28bd68b770f1464b803b1362028c0549129080a100c19782390bce484c2a445b982ae4be22d0c0ab1a520e4a2ccc353068915363358b8e8a93359c9a54525898a130c01245238322499a290c5a3033a166228dcf0528a61742289c4610e090cee4de8c1318ba2cdc19d8d6c8a0f301c6288e6d1ab913ee69f8d0f0a9e3572229c85b1659112e1178252844b064418e8efd0449111e03a8f0a8853137440e409f814a02cc2554035806a027c50343f9a472350a1f0c54b0a8e321a1e1c66111b90de6893913122790dc69b2917286db00dca0b43638ad635fa1b0c4bd09d90d062f982d38c064392158c38f253235ea157c0e1095507c626c92a1192613ec4be41b7930635b20c7d2a1133232142888d0c82a7193432b85ee80f701ec6618619156101ee30b8a9280a307f4978400f8b92001c527800f000e07c42e481b705a60d4c0288c031a4e055c0b787570eba1da4393836280a307c42e480071a6e1724003835300a2055c609405185a6014426381b70372001c0f885c906a605e4391871f237a1e9c8e1876900f622bc35d92f106e223fa03dc16f17f501460db81b9000e07c42e4835300a233745f2815706a6001c2e481b717ca0d84169405180a206dc00381f10b920b4c0dc837907f101460f883530b92001c5fd81b705a6)))) (q (q (ReplayFast.packedGroup 6 0x17dc003892c8f1f01445b945558c222bca003c78f2076001a1b3c61116d9001e00387aa82a7054c53e86111505054e309861918d1001e0a985f906ce1e3c3e784fd0a2a40ec13d80512666102c6aa8ba511ea23cc68789b3000e281408187a71aba287461e8b2d18a20dac8e992111a561d5c3ac81af036a44bc3c0913d0aaa4bdc1cf47cf8f1e40ec3c783670bf201446aa87cf101f31443ebcba511e623d413d85071ab91f3e0288ba5266617c436086dd0f9d1e9e6b989b28f1f2a442f8815324a616ac9cd436786ce40ec2f8836702a616262d5939b1521125628a850f135912461f3836985f61ad21b3c5f900a22e9469f92530f1e314413d88f311ea2914287912710021de43ff874f0cda47640dc836706d245142c4849509224a323c7c5f902a635742fc850f00a22e94336878f136644fc3fa87a7180e1cc43e7d46916591e9e897836f27561f3c695478f8bf20b842878051174a19b40818b2d0d1a0bb43fb87f50eb21d8490685f104ba0954111832106ba186e0a68172899319843c74453896a18cca71415382a640ec95984530a12256a229c45303fa054c02891231e1249ec5d7445390aa054a218c4c9163d054e0a980510d0e17c43d586b30bf2114c6ae8d0f19d62e9447a88f324a609ec2188c510a0f0dac1bc8507201110c65d287ab06ae0b842188d3f0d821b7459691570f8626ca229c5f909fa1424669415390ba1f5c4bb845324a601445d28211224e1fd43b0873102a5141e312850682a701445d286670baa17c460382f506de4264190861b0446054c8d487a718a1141e89388010ef20de423c916b18da06243774453909e217c283880f08a624e40288875174d24e602885f916ea21d633682ed10e9217e427885f12f2250242fc66700a225dc49c484f909e1f5e3eb8d5c909f213c42ec97712ba1eaa427d25304f625dc427898323d61fdc3fa88010eb244bc3bc8c511e4e0de423c916b18da062406482ab23a6217c42e928c930701445d2484f800e0b843e1884f1a7d25de2fc87aa92bb1424675494192ee1454284898692732cb4a348ba492432e945579463180d244666a8108900b00945ae8d668da70fa4105c20b09f3383c6b040f18982247a028c0f112ba01442f884f912821b422e4cadb1672201457644f98432530449040f192ba014407883e90b92082e2fb893881e31b4c105895d00a203c42fb8c9f1906329c30e850109f23b0c64885450aa614fc6458fef122103c63699337041603c402885f1193a145491846d38b9217dc3698c9e9273260c64f46d392ba0144a3389828b93082c078895d00a2358464e8515132603c46b2866700a217c4918421b8976252a105c0f10b9203c499586d30bee329c64f861d19062574028840b1272086c105912509f2360c64846d381e225740288d610da6264e1f48e0e8da703c40288939042a24b22e4c95d00a217c42e486d3136d17269cc85c8928316ac4a0939924c91b463688b30931f2cd44c6c61314b525fe07c8b5c92bf1864667495d81e2257c4ae8cf10bee31da4aec95d17e234724aec97f0bee320c4ae8c9e93071844635495d80a217c4309895d150925fe68980510be224b44aec2151a46174a369c5f712f503c64af80510cbe102c34185ab046e49e4a708daf0da6122405b895d057e25fc078832a92ff17c434182370b56102c08f8255122b24544a54293a3ba0a4a4bec50d18ed25be84f92b292c326e430989269227244c5864427961a2cd42138b1e92bf01444a0840b12be19542d6891f16ba252c2f880450ba5257e02885f11f76250449685f712b7327c3098a849283197c2d5927907fe53849a189409297086c10580249283102c2f88ff12466086c012493f83a61f0c461c3b50b3a230c2d149398be2174a49bc5ad0b5e1ad2496cd610c262aca42ac5ab10a909ae287826a922324442f893990cbe102c2e586550c9e19248f447d39cc626447c18f391f7e1f4c7fd492b8f4a133c52c4123870e048c19549218be248cc205821922a217342d686b5276d247e34293a2922b0f142e549138c222cd22e4c4b50b91244620585f10ba617341f78b5c91ff102c2f888fd8ba60f945e148ef8a9e4942476c5ad06e123768a38464917302a405981dc916f06c48a248b5934e14144c345398a721ac21fcc3f91a4122be712832a82e312dc29d817101d214d2453c0a525bd228e330869b096e196a450d28f0049227e1c4838b016d024e94780928d6b041435a488f8a86222426b83e329c5222625c94e290f715d40d1853490d31434284892e90af4af41fa8a048faf17e43eb480f960617e4597450798f617e46774453936a17e44bf4431a3d61d143ff405180a217e4388426184c2421a028c6870be610c434280510816326411b83ff148a141c4d985151aba199c2298c51101e06c433084b5257a28148f589472252200460387791db20e840948e6688a708dc3c1885708a6301a407c68710d2297a283c685024e203c205931288631a1c2f98d5d10f6343c28389b30a021a0c335840b0be208dc3c18c0710b62cb417b88570862223c695487b8a0e26cc6288a450362343c89688010ef20e841ae8d5d25962ab460346b581fa0092283c50700a21b040e9889b180e17c43418d0f148a357464c823709fa047c31f887b1a56055c21888890d6921ee29c8cab02e1) (ReplayFast.packedGroup 6 0xadc003866d0db61a243fb87a50c3e30ca36fc2b70db620940c6800f043227f236dc6db000e19b434486378fee1d6431b46db8db6001c33686890fee1d6415b818d042a003c33691d313ba141c49e46db800e19b434487f70eb2474c57643799e4e0de44d4916b18da188c312818911f623e4377467799f226a467846378c26474c52d45f7934e44f459c45ed8c52439a1a6c61314ed0ade15b8187069a3dda15bc0070cda1a243fb875923a63cfa0c6c18d056e17b45c089510db62e222f6c2b71a2e063415b85ed030e17dc67989b9000e1a243fa87af132518863078b6e856f0adc0c68b8b17e22e0a2edd11f04a50ade2ed82b70c410c6e257866d0635188689387f50f5e184c4b0899315410ade2f682b70bb6449c3fb87a50c3f531472b42b7856e17b60c6810a8bb706344c589cd19ad162615d823c8a0f06c44c142b7856e061c1a6c60f13550ade5b38007069a43942fe8507139a0ada283c60f12c90d3661d818d16b6001c34487f50f5e1ff439e834d12c6259c257831b8b5239ec2ed831b1bb50d360c68b5b000e1a243fa87af022a376c61942d384de391a15bc60f1871082e14c82a1223e50120c6c2d316ce16242fb80070d12063415b82d313de1fdc28386110eb21fd45648bab0b52082c8f687ed278e0bac17889530b6e17dc003868910021de43ff87130fee1d6439081b11c320e8c1ae8313028a0b3c39b81fd009e05dc1298151069a2d42283c5f7000e1a243ff87130ffa1cf43fb8759166a2ea44a88b6510de06c41898777028a18dc2ed81fd059e013c73442d3831a0adc28382d31faa184c52a42d385a6063415b85890bee141c00386890bda24b42d4861f127917b634487f70eb2474c0d885ed1635141e7ea8b3485a716242fb80070d121fd415b82d30a0e16a44ee861f8fee1d643fa91ed0ced141e7ea89da89c7316ca248936856f063415b821910662a4449b8c5a85a71ebc3b08a13123628b4271836b14990ade0c69252837b183c4a641bb942a06f451e418d94060b4c2c485f7000e1a243ff87130fea1ebc5038507031a16a45b98b67159227bc5c5895310fa1b7c70c885b036221bc739861f056e18840a081bb044e389a0c6c215158e253c4f58b6310b606c4308886f028a06345a68b7b05d6013c1678353285a3de412945079faa09ec4318aed10c2141c59c4a07966a3f545d74a0385a608541ac89ff915a27f64fe83e707de4b7418b49fd81fa041448c42d38b12001c34382d2901f203c8d78fb3188d27ee20383cf09ad23b62d588ec909334a442444df8ce2137a491c0bb124527e62b3944c8f9314f43e441c98d460a840e4829e93db0a9c8d049e385ee29ca4efc0c921f5275e20e935a91332264a1849a58a7a50523f5c0c50fd524664569482916f50e4a1a4885a5564ada2c4c1870b12042a407ca11123206f451b4589901e494c2fe8588901f061c81d880f166a3f544a889d71745203e307880e8eef2cd47ea8b6512a222dc4f646d3808a22fa30dc73105c208444d289e3117e07ce3988884830f277c36981871b1a1cc410882e107723e5c0f9861b04a5061e36989df01fe0d6441289c107fe277c7b2854d0da61cc46c682eb0422040c81d85d50f56061c61685091eb1061e1c780070d121fd4400912f0ec21de48e089571f3a1ec41b5916b06f23c9c63690410642061c06482ab08f2078c3bb4235846a0b6c12949f781123dca369c9df0e621b4a4fac017011601148c549d7800e183c7cf8baf13ae31624f9c1b111d1278e01e803729f2094a442c2e1020a2212369c9df0da6278c4f449f187fe4b724f4c21106b2363417d88bf13cf022c4f2c2a1053e0b6c13c488584220ee47cb8d8d0422094c3ca8065110a029ca7649e393be1b4c41289e19b1a041432c863325b91b4e36989df9eb6494a4ecc36b1c310eae03483aa84d71a1c13549d79c3206c41b585ed1a39275628485151315168605685a08cf30bdc34182370662198c094930b261d138e08a84e30cf11e463c8865093834b744e044bb86aa196425d89cf89724c824e6d403296d272e98b8d069393085454849c585c22a424e0d3f3003e4c8214dc35524a61cc410882e1053526de3548298936b184461549ab9aaa354c6ae89a98c3a0de24d3cf57166926961aa866304220b843988d8d29d20a624d1c3c31981264e08a8dda930f2e0c286895293071a348a287f7059e1c8465f82a092f32a6c7548be292ef27bc52589c5142a3aa4501495d83a6173c4a0d011034a053a49cd03b152121d6366850510e923fe95992630c2614147ea8a6491e72e2c2808952916b0d5c17087c290eb32ec3088d4890bf33ac2798d0e90bb2c9c2828b14909f2f8c61b836516b11f3e36684f30f4f32c43088d168f1f0bb45a846d3a07633021fcccfd07f11b46305922a85370a6c12b45f78cd217da2f4ca671169082e1058a610c1e298a105c6130c2e2e8a003c6870be2001c10585f30f9e0d642f445f78cd619b45c3420b800e17c410585f70f561b4410a86d30ba51b464ad85f7800e17dc2fc8d53041617c43d382150ba60fa427c420b800e17c43e7884f0f561b4463b82151f76174c1ea80070f1e0bb43d5882909e614344bd820b11fe320c42ac12111d9213e3e7800700a217c42fc85f71aa62cc45d58cf1042a0bb428485d307aa20a23e7c95b0f4f)) (q (ReplayFast.packedGroup 6 0x233c36b81cf194e31dc83792cd21cd073e09b835505b2073c108824d0486023415a42d98a0613dc66b42b5a1ce3c6485090651ed60ad406282d914011d766858d4f0aa651b2377d2f528de51b236fc0b52551025604a8b348db30c5c021916684c706dc2f6409598b202541318d6902060d5435f91cf23de45fc184895d09df1b646408c7509de323a36cc6d91fb613c468446d99f463392336d28105264eba131cd6904c61b5a184c14d0611098e1aa91cd0c9a03fc8bf86bf026e073c6c6824d0486093c104808d21420ecc8328f191ed6098c91f9086812b31643368d6906aa1afc36b91ef22fe38148e589890c96191c326809503e6082412683bb0766464c0cd81d9014e225c6e3903f0a76024c5a3466d98b235a44dc86bf23de3814a018baf264e345a31bd0df1e2e105c86346219cae087436940958d7e02522fbc04302120084203452186aa4fbc17b867f13c622f40738dd08a0b43641358c76869b2d748948dde8637486461342818a424c02132c51509fa26520dec2ff0f9244a20a9cdb31daa4d4a064c0c9175e03240a98265050206f4149927a850303241408b8315922dcc284909e8597512462d80fb02022d72149c3590dbd0a06064826524f6054c31081bc84cb03243d841bd9c2a032618d82cb052603243368153000e09940de868b0fee20043b58779069a1c2c6068d6b22420a0498c434d820619b4003868b0fee1e943b589c315321c2c5378a3b02a2055c9438f4327062a7a18dc29301920994165866d02a6001c0de868b0fee20043b5877902061c2c1a68bff06362a9a1a6d2b30a0a292c0dc916d18190c6e1af912105020e7a165d253052719b4064826506b206f439880070d1620043bc87f70ed63034108825e84cb03240038e85166906f662c80c9863606f41a685f70526519c13286d90c6e15e433680070d1620043bc87f5225e1fdc3d2876b09b21bbc309884d109638441b58c6d059644f47938625019206bc31192fd150a12c428484ca8ddf1c2c4bb46d98c6e19b4003868b0fee1dac38589788c6f001c33686370d1509962fb834d0cda06f4003868b10021de43fb876b0db21c2c309897714e2099455446d9869a0c6c14985f728ce184c47f8a5a8bef494c1a6c2930636054c007834d0dbe001c0de834d0cda1a2c3fa912f1d0a40ec2fb434d8cda06f4003868b0fea44bc3fb876b0db2183c4ab834d180d1b6639886d884cb06e4132434da242181c89e41bd869a054c18d8293037a003c7bb86df915a03fc07c891907ca2702286cc3d14090d9e25a93ca85272a4418d815306ce19b4003868b0fee1e9466086df020622b410e82930c221b3465980ff12fe41ea1b3c36702a61b7c081887486cf26d489388010ef2184465d8a2323b20dac667431b8cda054c003850d0d161fdc400876b0ef20c6c1b386ef02062a040818359043a097c3988be309e62fb2377c36702a60c6c081860f10bd0d9e37783670cda001c34587f70f4a184c9598f4315411bbe1b3831b0a1a1d7433680070ddd1d76286860f0fad1c2e10c86508ddf1a2c40087790fee1e943b58359043a097c3988be31e862fb21b3c3670637054c36c831b0cd21b7c2aa8b1509e62c6a36fc66909391b6e3d384fd18d519de66b84fd18ed0c6e33b898d0db219dc36d903b000e0c6c58a46778db21b6c286896f213e40ec33b431b8cda1a2c3fa87af0ffa1cf458d831b16611b6e36c81530cd2155424e418d86a640dc0c694e28db319a479f450d9eee06f41b381530cda001c34587f7183214341a64621a89250b444493fe8aab51241f493ff255e2222286c7a506b222b410e8e57062e0f5417e82fb01fe009426783e518450d9e081815286970d7445b41bd800e3a14576418d860a09bc8cd834b12b1054e0c68153037a254428a8b70837b054c4dc818d0a2a054c3368007037a1a2c4008779143627cc65141bd983e054e0c68153130e054c1b381bd0a1a519c30889488a1b054c479818c837b054c0de836782a606344c3818d0a2a054c28688f328ce0d9a286c18d0a2a18840a9c1530a1a0634309892482a714344b0850d031a14542aa86d928ce054a36cc18d0a1a14043098aa08aab063428a870b0a1b063428685550c3f27544bd45558aaa0d6436c86fb0a1b187c0c6850d0a2a31da30fc55506b2187c36cc21d13fd187e0c685150f5515560c680070aaa187c74288691265187e3348611126224bc27e893528ce187a334c66d000e3a022aac18d000e1554334850d0cda1a2c40087791d0a274c0d888e9163119a6286866d1d022b922aac18d0a2a19b400386870d161fdc3ac86690db2519c8e985548db3474c3ae46698cda001c34587f70eb2183c8e98afc8c3f183c49d450787ca4d5a1bcc5ab0ec50ade475886d106d08a60d881ba831b0adc5d782b7031a49ea102d34716d50636003818d056e0de4007827b0f6216dc10a903b04160b3c872904504a2091c78c90650056078c10287330e7208a477a86690db10de65b382b7856e0de400389b9149627646b5437998b20ade33680070db6061c34487f5100244bc3bc82b70a0e184c1bc8e108a0f0d3415bc18d056e1b6c0c380070cda1a243fb87a50dbe003c30f86ef043245441ea84cf1316141c51446ef8cbe1bbc32a864f0cae16b4476924301664622377c2190ba2531433b461f8dbe) (q (ReplayFast.packedGroup 6 0xb7c17382e10f5602dc3ed8369062e5234126863686d3023c424809d07fe21d423291ab0a7a15ac21e428b86aa0a2a11ec3550906153416f86030479073e04e88ab0b61027604791cf013a0bdc04786850cc6099ca3c93ef0412073c0788e38839f4fbc0478679030e242a04ec09d239e023a04ec4a3013a0b7c0e783c706d2086410b824d0dba1eaa264c5d709d90f1e04e88ab078e082435a83c504320934251884a878f073c04e82df06d322ac8d4823d0cae21d42e88602847b46a412c82fb0479073e45584a3011e0ffc0e78369078e08641f8884a878f4edc2d2884a86d3023c45583ff039e128c2fe83f10f56061c2fb41cf839e0da43b1409d878e0274251848304320fc4301884a890722ac1aa91a904ba094c17d8603090603fc4e083c51a6902761e388ab011e198c3b08043062a08641049153262a03e45a5880b01390f1e08183c705f60c5412984c9090752bc241823c89930f1c08288ab25ba0ffc04743c781fa04144558103011e0d5418b91350992082430183c690eb0114951485f8b461674070888c90171a048d146dd901618da04ec4a307e20272315c925153a142c49445d78166490a2cfc02107ed027604e87aa8b1323b42e8455fa7de19441cb44bb8b12097204ec5d7013a103c2088f3a813b3cd420b9114812b38ec04e82a72169023e04a810306aa023c36e80a301fa12ec01182fb264112ee04a810306aa023c36e82e701ae0eec35380a30976135c1e286b4878f096c3b4862b295e1b0424142e5833e0caa0f9c56d03e6264488941f390be26b2047c09505ca14fc04788bd2351023e0f98833012a0b9443a80470a7e0d54104866d0b621ad404783c72652157c006807d0c4e0ea42cf48bd8ca64ca243ac09505ca07cc6c1883309750b9604a887523520bec0f988330d6a0f1443a917f012a040c0c791a90cb24f2c25186570ba20b92444c18f068121d60f984ff8432494a0c7c4ff031d21a69e59449224907ce04a810303e5120e241817286130c2464f485f89262602425c6370f5513fe95084fe9083150c234482b84c2438a09ed065027a3e6a3b0c25d0bc6094a37dc3f700420422359d32b0c6d17de6668cf7132e35322ebd1052202107479442e59bca1eaa14dc04512210a4e02283f6851746a417d875c822b40cc7aa828320a902561aa811505360a2c4c480950dae20ac172876085170a6c1aa85f705261f0c12888b505164a02149c3550526175c9a4811505260a6c27785f70d65175e08a829b0bee0a4c2eb8d688bef1bec36b42d9822e494a14dc29b022a262404a86d71056439214dc0950bee0b642e788b505364fbc8d4825905f62104a57429b812a086414d482f985a346467a84f1194117de04a85f7105e4fbc8d4825d04b20bec17082df047a21060c39280905f045427785f7012a086435945f7812a045c14d4095822a0d5404a82930da617dc69a882e8bef17dc149c355012a22ac07f89c1022a45fc417854d152246a432686530cb20d541708292905f1b7c6b4409587320c2c08a8219012920ae0038d688d671acc87247e592820ed204ac6df012910fe235843e85cb093c8724115822a1a1c17284f5000e1f9487247ed8042005c08447e5822a0b941aa86df043222fc0228d348f53133c9594483814e02c40ec42e5822a0d5417284830bae46a400482fb029a061c1458173295e0952145c3550bae0024328814d0f52001c34382df21ca3df436085cf05160e5a2ebc0070d0e0d5412587c30bad120e172811506aa1b7c24180090ca203fc0a687a9115627042a6808f1f722a42241c24f05cb04541aa87e52352002417d82e5030e097412c82df04790b961aa87e501fe045436f82e5115627042a689c52902120c548454d87ca34d2172c1150dbe0d543f291a90ca6153436087c306720b94548454d86aa03fc8d482fb0c9a194c32c86510012001c34386631efa053c808801b01624fcc8cf854d1a6a1a241ea83e5280e24ac3fb47e58432045414d86df8d0e061c301411587320452145c6df03525134a2d894484e70a2c13947d788fa0aba3d4c0a7014a03641cb8172852703fc32886630526120c14c808f014e467a3bbc61312510f863f28c7d07c232523b4c25b295e0eca3b0c037117d071e06181c68ebb52c41d946fb849e45fa31bc6370df610742078f128df73c7420890cc8ddf346c69b85531ad91b7608280648cdb1b0441744ff89fe144427b899889ff26bc27f8d0c8c374384868860b210916c61aa84bb27960f8c07e852186d24c82289c1e313da5082130c6ef0eb9073e2d885b30d6904560e7866d0d82045427a917f0a26472a08ac66d022a098ca4883550c3620ac55d8c1304ee098208ac6c1022a045c7c941158a42045437d88410f461da43d4873d119e045c3b085f10dba20ac30789211ab91d863078d5d1aa619c490c46fb822e1bea08accd719f2262ca018b83022a233c31490571f6119b64c285f71a9a26f45278d1b19ee35b442091db24b117de1aa86bf239652ac289c67b0bed0c268378ca6839f073c16c8ca505b2346c67b84f11d2e183c6ad86c106aa1f0c55b82e586aa395c10e829305ca2d1428992c30ca24eb216cc3550f861b0499794ab049625720e7c1cf0c1e19b46ad42b5892633320e7c8cf0c52073c82d933d21cd073e467862906aa1afc8bf830901fe) (ReplayFast.packedGroup 6 0x34c13c8f71211a00bc0f282030e661bfc39c86e31d42280483682451e41082e150859b0ec107fea178298839f020c6c68cc10016009c07f882513820bec0d58103071e1eac09880c904160bec10881cf07fe180c2f981fe84173df42b6828b21f1073e3148eef05320b6c1fe862c826329749b1884f039e17e41ed84cf0e861ffc999868881fb03f40988cec8413166c2ed41cfa6c61424427408385b2020a0d5c43d0f9200649f9413187ae0f6c66140fd87b20f6c65740838016017e0649280804f04c4013809b0f2a017c06d8083117e084410c86fb03be2a32041c131004e026c02f80a30a7e020c10482190d6a4494319829c81070c5c32c8284804f009c17c84bb0ca2085c694869d0262002c04181090fda03a46bd8347016640e40cd83ad0416100a041c0270ca2085c6948209224a1ad431982190705009e013800b0156028c0eb838f288e006c0398e631286206c40b8839103d009e005838f0262198c07e80271b1a0844310865305fa22fc36981050fda00f404181cf217a13d49f88567090e4d9411a81ab0ec1073e4a18e6309fe163c0ef4083917e00f43f686d326da1094a01924301064e0c05280b3075a516c8c584a6804f03f43f6802704320c5c36985a50b9e1592013c0fd0fda04c414980270d7a472c3238490804f002c07e87ed071e04c433181cf004e1d942ca859726ce1ac2105c66327e245cc990901b228d009e07e81310b9e398c01385410a41009e005838f01fa173c73189430aa2073c3f69491026215e43318a8d0942117c0098027007a085c99086590416407c7da8f2510e6239c241816a88bf12843f68109011a03b4074891d11ce082e27a858b0f6a11a20e7c7ab01fa18dc29c800b0eca0e3c97281cf08be198c301915d0bba17841058217122114e600580fd0b9e398c2d84521930218544d944ff94ba18545be8ccf06de2f7a248ca8d08cb15046e6443f8d3614e2142d2a309ad041635e94aa81fb04c429f80fd020a10fc26b82850fd21244518443f8cb2273a142c3e30a41082e12e82530bc6180a098c00b0262028c69485a10136511c00d80af0156076c2b9820b12e639841428893112222a2105c8191042208c40d8817104e207a098c43f0262363417c89e90c423302098c43f1b1a084432c82f90abe0bec00581db020a1ad42b5863309fe04c4930820b05b6034c13c829e8263196431984a305f611941ff813089ff48dc0b8443f89fe10fc17c8790887f13fc005843f013600dc0848021015203249409261080910fe005838f0192076c33185cf1cc6250c21f8551022e49842eb8217021246ec66a867d130a25ac80f45d7862e22fc00b85648b9f524400586d924860c540528483816215343b084828b63032421f44ff89fe0c5c929856b8cae12442e84565880e4d949f8455f81361e540f9c0d9054104c60108131031e398c3d5863303e5153605880a505d112ee9b687f3068d120e174941c88cb180c25d8752887f1ddc4dd443d8f9214f49b78024887706dc87543c7a07e42a40a743838e622a321b6d31f1a590da667b8bb3149e34dc21d8c1286ab22bc0b94339836e446a193c56d10550abe66686151ab50a761088a8c82733c7480b81391f5d0a2e68185f529ca151c68f423d835213b2047cbad0d15002e04786530d3e002c8d4824b1bfa1cb2047c00b011e0d54331823d27de51e417b8685048251cc19880650252028c43b423d851622ac89a82190cae08f214dc3e70ba10a2e929800b011e198c45582111b1a0b84326865705f637f41b691cf02e60a2c12a83ff295d0a2e8d4800b006e023c4f88602847b21d42e841e999c20f5c65b409d87b20f6c654400b86aa0274329831700164a9404ec23d27de023c34282f7013a0a2c14d833103d20d543e19479046e0a744f180f1804203c214ec663140a03f41e48e3885370d5436083b3011e0eec0ea87c327de1a1417b8f150cc604a436c8327096a28146ef81ef1b72171c21686df12150a2e047823d0d0a0274360828b07523d7a145c23d013a1b0404783550cc6361c9fe868505ee4fbc1aa86d9047e0cc211ec23d042202741458833047a0d54360808f1e2a086410482af0c061da2145c23d1066027410c829b07520a74145833907e10a2e419823d0536093416f821906d20e0c1454369813a20cc11e829b049a086419c87ab0c6e3fa46ce429b849a0b7c1aa809d0cda086402186c1011e173c1da81cd016e1594409810900420fdc145c7ab0e9a18da11ec09d011e0a2c170823c851722ac36082af051508f604782df047a0ea414d814f024a157a14dc09d115608f41d4829d2352195c326866305361744929429d8d8216c429f885e847b0b7c1aa87db2352027433688ab0d82023c1da81cd016e10043a68d7510ea1194548409d82aa02720e7c6a10d3600349f2843e801700343188627047e002a04ec08f239e02747b2809d06aa4fb4929409d839e027411e829d1aea0d5424182190422082410b86030fce41fc3b4429d813a08f41b4807500e220cc14e883e86d3023c11e82af8cc61d8402183150412211c2ee85e704b508f604e81cf0fae0da4157823c86d3004403880771066119445687e6847b35d416f82e10fb608f410c82170fce119404f874c847b35d48d4823d10ea2372157c08f08020abc04784010d02073c1aa86631eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x156618094888aa3198434d84b70ab247cc2a8449b8a8637e2147c237024e4d0496c913709360a3c3e54563846e1a0c0b994bf152e515a241d125090508ae11582d08abf004400e83f72751156634d8661096e1f242a8d24929c514e62db8f9c8a4315049d38563016d074603a81d08a1f007c180822f0eb5142e6f9937489ff3c741c18f6c89f31b0449f4491800e12442db895689e70d5c360913b1b0512463078027166a4b443fb8759092108ee58f8b1504762c9a277c2ef0f1d0d6e007835a89c708dc2da44df862616fc8fb44958a3a46b2248d1d3175d123e1048cc089074a3c26b872b020d10c61f4886887b316cc21841c5897218ca0e0c69b2356493c0068487045a1a7c35081a90d461a7415e938b1186102c32981c50c8e0e5c74e8330812f4ba4059869d071e08dc21a81c1012d0eee0138806865f00f435d431f8b56215218dc6710f7d0a7681c85748537185458641e9853a26fa04ec09d03d1082649c820884d30cbc54a42118c92047c5ae420984220c6c1dd821104d2082414d8495063e18448be43bb842209a41048027084a0c6e36d86110f4e13f464f42118422009c1dd800704d2197c1ec848f199e13e45488cc70d0e1b0c34788010ef21ffc3a787f5225e1ff439e87f70eb20c6c241853b1515123e34386c30d1e1fd48978a9109f2003c55c8ccf0907332430e8cbb0f1632ca1ecc21104120eec003868f0ffe1d3c1348483053618441ec87a7193e48f46a444838d1e1ffc3a78611193e35244b48f46842308446678211004e0824134842509f233242d4861d0f4e537c635421187b2009c1048269000e1a3c3fb87f50f5e1d64212865f122618443d3816f181a137c34e82ff042234ca18dc48f0636120c248816f17b22f6c90e448f9852288465c877517b9120e247816f16090c6e308831a884b14fc6fc842484d3120c13487ce89232c2447789d0891f2f543088bea84d3009c0858209004e0ff413485d08907009c00386cd0772244a240c0270215117e25a83e7123e0fbe1f7855885374efc093936511da0a6a21fd28f22e10eee4e283ba85cb0bfc1a7837f1b4a1be417243bb84120eec21ec5fd1cb910c618094cc87f712d494783fa884b4af425a83fb9ea6247c08343bb84120eec548835705320a842cd82531f2e0dfc0b993c5295a17421eec3dd04a50eee1dd820907f62a441ab829905423e5c2cd825287f70bfc1a7837f1616332c1508bf702e6034477d43bb877608242e886570c9216bc1fd8a9106ae0a647cb936906590ff609388ec87f71b041a7837f07650eee36083bb15210f760b9814b06550eee1ab82a1278a0eea0acc2e102b10f663088d6a87af10c458a43b990623d2c344420981922a448008fa720760b841044383a64628021b4c6af05410d160d180b6865f186455e431f98d6143c65d43179966186455242fd8c3e27544be42f98d8210fa16ccd1f145e2fbc4138b8c853b140468e4277a63608cc3c487ee846b1a4485484ec83df07bc24740f9a38e039c3ad404180822792013c0f9004e3d9416c4233a63645d207cc0271eca03e49404219859e48220c3c241062e019207fc0fd07b901fe482883b114a2144463807f11c503e607c8f65004d03e60c3925304321a1c005802727da0bdc02886510d5e2a4427180f922a2174495793a90caa19242d6808d04ee269411a84370466091c14e832f0902039c2988b5d0a8a03fc01e82f908d64e0c246908316963d449698a7b236a29d207cd25304322a44271802727da1a8c1a2831f01f251cc11782fc863f0f540288a7f050a0c7a1a2d2530432009c54884e3008a0424073865100160d142e19395108a0ebc92243458d0e494c10c80271522138c02282f7021203b41ea93ed0d460144331865b26ba199427a831f8d121fdc3d287a8811b462c01e92a7011a118c054912a862f211419642fd85ee002c33180ff28ee16842a483d100490b96172834685f715b43e9423585ee0cc499d823485f3195414e939509023e44298429da2b64e2c298423585ee0cb40058651263a08d2142c67709e61424641423586623ba41294231863e058a10bc1b102f104160828b49177d08466ba8b4726ca375c6d5420ba33625640d0c3450342466a102c0e1075e4b1c174411786d6357a048c50b19ed017e8d58090804f017c08b8026840744cc80841f19172420a013c02706b2494a0f2d1b108d1017e005802706b2017a0e7c0b5230906ae67c905719e504166028c4d06be2e82069c0a7015218ba013c0270e621c2c9294083815202cc0f84027804e03fc04180d3115a395c1e289c081a7009c04182110206363417d864d01fe034c0828cc113ee06ac41289c1039e52ac34b86a70016363441281e50c520bec326865904220e3c1028203029a052412883b904f202c405a92e10ade12ac277902120b6430a102c629001643f4101814d02920944124823125a60812101c20303e202cc2044203a54635d41fd92b083cb297430787b11ad60dbc60641cfa4c2034a098c4890c5d034e005838f01924d8c06981b70c52180c2f990fe81a7009c04182110206073c6c6865301a61e5c07f944513821f2400580c926c627c4377836881a7020c013810300160e3c1f887ab0262032407e80d30c0617cc0db8629220d034e6c682fb042203fc09b830b0baa082c825827b05b6) (ReplayFast.packedGroup 6 0xca40078135005e16bc324903b06563ee41708fa7011609b45ae82330c421d72195c0970652003c10a8135078600bc32b903b01920cac150808b01e22d72195c027048e4c340854329a07600bc2d6840684671e54124811f019237f46c9402f842a40ec04b865f0ba200bc0ac819f801e4caa0acc6b108c20a82017c65f012e08542e883b105b605641b680af016608cc1288c5b0c02009c221827b005e003c7be810b1ed63c6409b8382805f197c04b82150ba20ec4170860105b605641b680af016608cc17181dd08da0ca4195824704a20f947e9903b08861ac422d819f26560ccc0648d6d036e4d149aa8f6f1e3e412487590c3205a00bc20d8802866744a41994233812e197c119829522710db610a85d107ca40ec2024329842a17441f2903b080a091c17082150ba20f947e9838d06520db464b833086db0b840e74329848e0b840e78fd3042a17441f282e1071a02cc04b865f06524d348c1939304de2e4a195c2150ba20f943dc4159a07635d204bc64f0d361a8c81d82151f7618a42e88097001a25b4150825102a9025e32986470d3a0564974838f012e4bca192c21513c90c862be905a843306e43bc87290746086483a431b896e14ec0e2928f116d0c269b1849114b90bf65d9849117490bee28e856c85d73df41a042e7890a0eb216fc0070ecd0a2614483a2855f197c40242838506095465282af091e31ac30a86191932085454242af84aa3294157835d05be31dc17383b905fa0a147428ca716e6199c3c9879885cf09540038ca485bf1c4464c88c10592256a169c86b02dd0abe3888c991182256c15782c9a85a18b49ff42af84aa3294003895b0e22326432f88c118ee2a241dc897b1d0a0a145b983fd1fa6329c333837721e21e641848bcf05d61a742a4820f04550a9e2ff936484ab1eac111c5c516e60abc111867b24fd088e16782b91842009c57f822304aa18048b242558a8a329c35386bd1922153c2a58c83191612f46ba852e8447329c1b582ed054e4bb411181fd0c02095215cc6010dad0abe4ad821516e60abca0783090c520b8485342af804e2bfc653867318420dac4298e5f03fa503c18442a78ce60c8466c91e2854b180434c4283804e2bfa13ac7a50eb2137a138c75f02dd092e10f88b68473087c107802484530dbc18d41bb837606cc1148c4a84571a74924823905a50106023804084433c6c28f8ef0831f063c1fc8d1083cf18fc772932b08c5075636094bc839b07343ce8e36839b11bc22287a0833f121c9b2919124e9063e1fc836c83074e1472041618026167a09cc543151903ce01f843d0bb503961f485d2817b1a9c70140998c5215b4130843a809b123c157403f817a1b0401f8d9324a500fe6fe8099075200fc11b82531c4a1b948e3403f813202f48f780e5009a00fc173809a807f00fc301842d01521022026c03f06fe0e1c18c80f30e8e180c2f9846d20d2096478e9017009a3784061908900da058415692c1253606140c18faf033e3f9a079c60304b500fe3608d9306fe0e6471986c7007e1e541228249048217cc7b690172112063c8528faf208e0a94025818504e900fe1bf86c11b261b1c719822f0af200fc1cc8247047e17cc80b8f1d1f5e04e482380c3005606141e9403f8c0617cc12e8139007e220449340e5813202f48f781d507520394301842c81cb37f41178099017a0e9c1d486c123de0d0430184f504ba14fc0f382130786120a04cc0bd0d8247bc18c88870132226c0b983b505be1abc2d1859d07220b240d394bf065603cc73186030be61b1c80b8f1d1fce063c8608faf2112030c0728522813302f40e680990d0608dca5f8a97025d02666fe80bd039a47bc11083410c0617cc27a8e9b0a7e0262110c6c1110e08ac1958253025e007c0098220845708bc0f3c6030aca09720c7c46d081102f68f7818f07320c6417d87951ed60ae41c2838706fe500480980bd1112175434182370a1e41940f3827b05c24284153822a83cf0e6418c8271210e079c9608751064a42841258251208a439414180510b9d0ae60c782b906810bee8f7818f05f60d021bbc0510ecd0bee34187830a1e0ae41c282fb04f2421a17dc2b9070e08dc832878307320c640b092c10ea20ddc2d894cb0222041ca6d803d05f50dde9ac81d901a242841928f6a857308dc83286830a1e1e0c2ea8399063242f4a5f85631f12067c17082b90e7e3f941bb90868b8b1804a20428b8ada0a2a1ecc26f07b10ce65ae85c513cd0a2e14583388c5f005410f808b275918b632a8fd12249189e34d853d1b15178634285e08bfb153c2fe46219f4e51ec13c461f8a7e538c89283e709ad17f63389225102248622fdc2cb0411113e21c844e887b49e4244843d05be18b221ec2370b561a0c32f85fd24f253849a689150879086e0e294c104364ffa2e5d4ad2656172a2fbc67f0bf61a4c7578e790d3e16ac32e8237269a0f144a545f587ca0fb4894444f89864d5c29e93770a5d03e634180f886f74cbc05780ad015601dc0398e050d3e1a9c354837b287e113a0f2c1e509450b9692e868505c91786181939e8bb73d4c20345d785fe0dfc1a7921a8b9f2aac49481b3138d0ce631483388b630c0c073856a8b4313c425786750df9119e31f846708d1165672384d6856b353415a8ca48adf07e40ff456b846e471a2b2c0430441)) (q (ReplayFast.packedGroup 6 0x38149fa867d0d4e1aa435f80ef1e0237f401b80650292093c80184ed22e617442be92610d9e12fc6ba93a520c6418404e86f318ca1b22077c4d920ce4194066905f002200a471e8e3f005a1054096900301de15ec83181e5013e1f42077c01120ca419c26c80cd20be00b420a812d200625d428c81470f663e6c1b0927301dd04b62be8dcf2571015e83280cd20be04b402b9002825b37f47128f011f36105426e8c8280af033482f8011005218fc83083bf08ea04b4780802d082a030c02b83e10dc214743bd94d9085e418c22184a4825b02044c280cd20be05243678f9b20c613742068c82819b01140408e3d1c7e1f9c1e283f3088603347e5810d003e038c07580e71f3604b42d5901b19aa19ec7be9064825b062c1e280111aea101c20293650fe2418426c80b508da419c40e851f0e0e495c8aa816308660cdc13c88d6821b009ca2940cd810201143f3807301d22d7402287e7004e146a04dc4d909ba100c243906681030204831906501363e6c14180b9809600a420684190836417c8348f01049e0944a2e8dfd206641648359003019a11cc1558581030a0eac7aa870508861164381806f20c1026e832808120c600a405c841b1e02052404d40b9a0ca020483180a120ce15ec00889750292043478080b90c7d02860508d77232d04368309067168e322485493e88173419404090630836131c00884d909d6419c2bd89750a2e051c38480b9200503be40e903f1f95034ea3f8f54818320747e540818052452a008c0812006004483180c108fa420a060c081200604fc780813d1c4a00a409b819901ce075c0058568814b0b1482a40318216041c07684d68023004409b87950022020480192e5007a520478080a5026e00a401881990f8a45a427981d8814b00440409003005238f471f813729024b942308ec5033204f2018c13d1e0100460088081200604f46fe8f008023004409b80812006066409780191c7e04cc014802701e6075a008c0812006066409b92430bc2020480181990062004482f8137005201140eb810707520bdc09640318022417c09b80291d92004482f80270102400c7808253008e469c09e40119eaa030409b802908a20044208840f1e0241a4127806504a240cc00b9059050e37ec3dc86f520d61b5415582d480233d542288031027e029406980ef00ee41841df83df004e131c00c8011026e0432077cf0108a20304040900301ae372475140d3827e3c047aa871501dd029609f8f0120b23d5405284510de21e7c3c68dfb093209ec13f903301a641aa09fc037026e00a403240d788e611c483593b120cd020606b80811e0204dc01b80e70277009c08340ef8dd63c3206bd06502763e6a067c027021d02e63739378815311bc830402980520a0a052d2bb1e1900a60149063015238f471f90650836103420c8f0120be41a406c80cf01ae0f14a2e90591eaa400c201906b0b02136415580a520ce04fc0c49189033e139c0258f9a814b00a4831906508363c0406c9059083241a4206905f28ba41ac155847301ae400c2c080cf1eaa01a405c80a501423e6c025813b030a1c0c3cd844901de418209fc02920c64194206905f08363c0401d83c5014644a494c80d72006160406c83ad027e05cc082905c833f00a4831847100d202e438192fd0886112428e91ad20c104fe05280a701464a64894839681df05d47e580e91d81037e4648dfb04f609fc81980d3a9ae4152014c02920d6036c070825b0bbe034a040c13f20c900a6832819f20be038482c82ab01b63c0402480d51eaa00a403480df200602e420a92b90dc20204833847903121df2040c0b901c2036c06a8f5501be400c0cf905f1e0200a420a92b904221b8c3659059014e03bc7e581751246020482a827b112d03be37186cb0dc2067c82f80e120b20aac06d8f01009203547aa802900d2037c80180b90466277c3be905d030a3e6c0778235089a4f848304235810a09fc6f590548467029405380a308ee4184710852d26364662108c6e90daa1b8c36592bb20b20aac7808049206637ec1668287089a05d416890611f9606bc0748e2f1e6211e4833419f9d9a02a41e2919101c2416415580db1e0203547aa802900d2037c8019065027e067c0508f9b042211dc8308455228615842514211830a02e4934419f81b63c0406f900320ca04fc26c80e120b20aac02480d51eaa01a405c80a520ce15f423c81890f364bf40ba851d046a3f2a0acc35d1559039610a8208805f00bc07282152076067c2e940e5842a00bc0728159090106ee0dd896a82b3085401785d30cbe025c358846102b214f409a94bd04660fb47dd8649088609ec10886930515084609b80070192084412284fe85170854072903b11fa0db47dd423386ae0b840ac402f842a40ec01380970cbe1804017823306520d5c7dc86b1297a0f0c09a808b0a7a2d74145831f02150ca681d802f0b8616b4194853d27490ca681d802f0b8616b41958333042a0ca41658233005e16bc300903b012e52f409a833906db0c7c145cf7d05150cce32f8a8b0a7a025c1a994bd042a0ca4165903b0c0208cc01785c30cae098c7be8589024e049457a4329a07600bc2e185ad06520cae35793a48653009c04b83c3021508ce01785af042a40ec194800f026a08cc19c832b01e20322195c5af1f4e4da44434233842a) (q (ReplayFast.packedGroup 6 0x29c4ee80bb1bfe2c9c59c88f70fea184c8978a5b019a2b2406b8b1b0182059c1b140c19c3a0d3c32f853d1bfe030406980cf1afe02dc16e85450112478c150835d0495035e47b87ff0e9e1fd4897926d0a9e3b3c802874506e60dd48da8583215d034e1a7826d07020d22060c169019a0d3c32f853d1bfe1a6c06080cf116e08e41d287550531033e29e83e50a0e10e422787b70a564a4a066c65f0a7a37fc34d82ff161636941bf816902ce09bc06088b7055e0f9422740c1843e022c80040bb9e7e029c59a853d0cbe1a1c43280c9131a2a2c3618b390176059c1c58e4481770d4c17f80bb0b3209bc136931b0a0e22641f6839c81770bfc0038b350a7a1a6c32f835d07122024827931b0a8a16ac6d8850724163f4c29282390455029e56d80a715920bd40038b35167223dc1b787f718e6483a053cb39014e2c9c59a809d15b6001c34787f713ba263440087790ffe1d3c3d287210a7a3cfc58a88650cce1dd4576862f037a02ec1ae80c1095a40142a28b1b1afe05440bc40c1813a2c540d9893d17ee3d0c58d40bb800e1a3c3fa912f166a1a6c79f926d209e2c6c25e8db0814f2cd404e8adb000e1a3c3fb89dd131a1e9429e8f3f0d36147432f8b1510c2218c2bc890f15da2ce42e48eb10dee188c31281b5035e3d0c97e40a5842a295a04ec09d14ae0294596809d01c9029614d809d9e7e2cd44c688650591026e246850680fb014456440758336500202fc0a7057e11ea02dc87b0ad9015e28e844080971064141402989260a0a008c02900ae01d482f80111f36039c0259063019a016c7748f0101ae034c7aa847108de01c401e927728aa419c8309169021213ac1e6820d0405016e29f8a0509ae35dc71283ad034e1392025c47d00223e6c073807500ae38f471f804b0806464450284e71dd2016c834840b10fd016e03a905f20ca00447cd8057080628147748f01082a139c20280e71c7a38fc8c485dd013a17443d5404b80ea015c1e78d8300f9004603a905f20ca0044025802101d23f2c052805f1e0200b402d86e124e6026c40e405f809602ec014805700ea03b46c18481029a0eb424380e9004204bc2018f552706017ca3f40bb8096029407580210026006400f8e3d1c7e45048a388470b561eaa052c0ed01d6008403a905f20ca38f471f840d082603ba025c07520be419402b804b081a10548318f01006e009c087853f140a135c25c91408097044c03a80571c7a38fc0258fcb014a02ec7808037004e043c29f8a0509ae192c32c8fe1075a121ca4940bba00601d482f906500ae15e40088029009e02e40a786e70e02070c7aa8071007a49dca3f810913c2041a052c07520be015c0148e3d1c7e02948338593033a16442c69063019a02ec78080d701a63d54239927728fe41ac3cb8843088e51542ca832e817700dc0a6813a814b012c7e5906500ae15e400884dd08521c3c8c6871b0dce145c26380a51e02053424040a580ea417c02b8011005238fc9e08ee320c63d542cb927728fe1e5ca2a404b809601d482f906501be419c26e8193019e40fc07b8d770182053478080a520c611c406940a581ee01d481f8d77018205347808057066e14740148e3d1c7e11f430480a5021e0d442c740a58546015c2bc8011007a010c7aa903300d23b8c05d86e125fa4afc23c8db7014a41aa067c0df20ce064c83284dd00ea417c02b85790022400c0678f01005a02e409686e10dce49cc380811b038e0c641cc80c8819f00dc6418a05019d037e089807500ae068c79883cb1dbe25648308d830a3a030406f814f006e033a06fc07520be015c2bc8591029a418c0e68f008183042c08480430ca102e601692b881531164a3f407d804e157203ac04520ca015c2bc801100520f1407180751e0201946fe810d0292131c7cd809b00fa418c1d680b90a2e320c3d989f90ac249cc4ac80c080fb01d47809065078a0114014806502923e6c04d80e3021a015c0548f551bfa400c03e8103002238f471f914116f214342c5856706b6256419b8fcb02ea36ea03ac0a91eaa038c1e28045002238f471f804f01be418c766914d0d020434269811908864ffc1c1827b0776096408a918700ea07dc012411988fa00a425340df81523d5407180d7088611248ee906081af0044832841b1dc61bac38b86e70e021b8c36580bb00ae15e424b847108e611bc833906b20c23cc403b80df1f9641640e180d7200502a68328011283e418c08c8f01018e106c28580a88233507c831804501c600a4a3f906500ca04340a485551f3602e43d540e3878a01148328057002200a400f801901c6039c0748f9b1f96062c0998f5524ee51fca0f809b02321c3c38b80a91e0201946fe888f075a0fdc81d93648153507c831802928fe419402b8579018e106c0544133878a04be0738f9b01d23f2c0c580ed01d6038c83280570af2004471e8e3f01360464941918d0e5e1b9c0e190031bfa3c04771841b083e03be831906908fa4622069c0570af2004406940a988861164054849680b73c04008805a81a74f0437587170f420336014844308a2034a04ec3151e09015e066805720be41947808081882a0a0a02bc0570d9e418a02bd065019a417c2068dfd2006160402b80810a0a324a02bd065019a417c02b802922c6418c206825480af1a1c83280cd20be0204014906700ae) (ReplayFast.packedGroup 6 0x23d404d85868183242429e804d06a63734905852f087201d6484806700de01b448082b70e4a183c3a088f50c1a08e4a0788fa80cb1a6430088f480ab02f4484404da5d63c8a020c66116963a5201ec115164d00e600783c3168a52a200cc3130209005601e8019002a00bc0208685096a198402680391bbe0f440f740398d0a1a7401c8154809b00f400c800b084a013434f8d93110e01d40aa404d803200bc02094991bbd00f600a8213007a08dc2f0403d827600660178041001e4efc243801907fe00f434f869b03824d9c11693710a6e06a442b805504ed00f625a8661267e4c3200cd3bf090e19846fc84050d42394200ac03d003200540208685001e12d433084d702021a8409a81ff04ce07e4a71403d8032005401787fb0e1a0f14a714019802a049c020868506ce126c1f583e3003205941984015805e0104342800f096a198409a804d00ca005400b803d054227940e4923b0b6a4cfc200833505c6227a032c02f00821a1425a86610182377c069806503ea138a032c0d3018201340078065003204a40208ddf005e16d425a8661230e28140978637050504be3eb82568253013402080c11bbe034c2d9837081a7010406086850cc2099a060c04d001e019400c84b5018100660078135005e010425a8907078a1514243936507ea006434f869b03824d9c3c38299058608b40d48276803312d4330801902a5013602680450279030635084d6809b00bc0978d77018201342a189f4818304a409d402f812e04bc007821501824af40178b45007a034a017c12f0d4e150c01793ae8183003c10a81350082025c6ef85ad096a0304078834c825f04bc34f8694825f04bc0968041001e12d46ef80c10b8e04d422f412f817a010434284b50cc204bc09f81271c0a0dec198869f03ea0a5a09fc12f096a4a3c096813d804e04ce00c8106825f04b40208685001e12d433086a70d42150c3498ddf0792461c2da81ef002a15ba020c65700823f1417b82ff06020c0c0208cc10a864ea40978453020d01060208301060604cc038802507c6194c1f78cc08267010418182f70266041c45a828f084904ce18083030266330418082ff001e0c92099c4b50a8620fc053404186020bfc0078040825f003c045804313c901963ca81f300c904b606586a71c09006600c8027021613542d883fa8033007c00c802129c646cc0b0812d1fe203c2096c3030026006400f812d261a09040aa412d8cbe17d42e38548821b0f2c21f40f79ea6042c2029365096a132205ec027017a0ae479f40bd8d7e38148e5810d017a04cc09691650506335c3008d0f07b6169c176866501ee185c68086151542189c658412d8d7e459405e813f021a17c44678e05027a36ac097812d19cd04f6086828302660bb409e86bf22ca18046ae813f021a17c44678e051b5604bc69f85fd1aa904f62d383db0b4104ce35f916523de18043d840bd82661afc8b291cb0c9638141418d831aee15b413093cb017a128c09e814f082a103479b414fa206106c795413f86161afc4678e050bb504f66c18d77064d04ce35f8132817b094426b8dfd0179043635f91650c02233c6b286bf1c0a233c8e58665021a04f46a38d1315660a0c2a784f71b262164443413d8c2e354a086c6bf2396192c0868d830267233c702932a821b233c67881330d7e472c4678e0523de0434a3e892c821b384c32e835705f2331430a8d131756354c698822309e20432099c027119e2cc2097c1d30d7e459470291ef0b3a1abc05e82510fc904b667c85fd19e5046e142811b025a539c2aa87a6825b13f4141411b83d225c408d810f03fa001c34392d10fee1d6418981188237046c4d985011a1d046e30789170a02345a08cc027020904560b78c00811b3d4c046411380a21a2a087d4c10411043619e91d281d71af407540b9882a02e2084d449043504160068b36807300e40c3409583c60252081c2190f5903de2588879271d03be18981fd043100be10a802f041103b602892d081a3251c600409985c207441ab83990bae2c2c6d2878306fe09bc1d9817320021b04068819701da0764a5283dd0132123c00394a50f062c2c7be82eb21ca033412483c6813304dc314827b036e026482490a7218605a415487eb1e3e018412482eb16ba1732076c0d1032e0764314888f091e128c15a81b721c1027604e8089086e227a075c6bf020903966b6836518b9038e19d8a4e81bf316c10440d78886123a069d0010d85033e46d889f0191030632f94b2814f071445040a588a63d4a04ec3530e921964a64852480fb0d4c15089b7011609bc012400d931e01f459c800725a21fd489780a5163e1e2c9378b271636003c04e800c80fb2cd4302807c801b2ce405282df06ba0034053842700f9029e0538f3f0cbe030489c86c10b910276211807d9672199c0538adb014a2c7c04e8b1513ba055c3ef87bd0f821fe43b9868b25ce01f2053cb35014e027442e80070d1e1fdc3d280a50475029e003869d013a2c540528b1f09623cfc32f8865014e032417f898d06a62ce433392d10fee4c445f487a51636151434292ef127a049c8b982672686030411c908f07ad029e79f865f0d3a0d3c36091390939029679f80a7014a0822060c09d01762c52053c09d162a029c05dc5090505029e0038b350a7a3cfc221865f013a2c54430886310ca)))) (q (q (ReplayFast.packedGroup 6 0x1b84048409588fa01240208e7d1da6393406282ab012a144c39d92c11b82455406a8457289e129c75e8eb508861f6423b8e65013206046e140559b3e0154768409d8082361420a8e76805700ac02080670ec1024632e866128221454048407f80821ab425584a313ee035402c8e7d1c9a144c6e04059850619841358a8680ab0a0c06e802d808a26c2015c02d00ce00cc6cf8ed1229a037431480411b3e3a0c71a8ead1dae3b74062802b0552065423c809c805b019c02086ab0cbe1914356865d0cc2190c23f802d014602ac05693a703a240dca258127091e01fa016c02d0bca164402086ad0d4a0ecc3b6402d808200cc7418d9f00ce38d4062914d1d6e00b470b80590dd21b5402a825680b3016405c80d880ab01047418ead07360aa432286ad1e0e0b5c05f8e6b04f6371416086c701aa01541a340338cbe1974301402d805a363c0198d7880cf019ca138e8a80cf3624095828280bf197c32e80668083010408b80af050603fc02f848926f603846c740af818e3a44020805f09124dec07f80af0505017e02f865f0cba17cc07fc0ff04a23a6a07fc1171b11017e08b805f0c8218f42f78041022e1aac32f865d0cc2091411f8da11b3e35e4003813b08ce0fc407f8d8e8277001c08b80410c7e364432f865d289e387c6c78d810b7a182c6ab41178506045c095c4151d29045e3558041022e119ca278e8a822f197c33083f11d160a0c6f184111d2103862098d9881bb107c20a8eb681b33ad420b8ed0805b00b40158e28818f091412880410c8218f423e8ee5266217ba04fc417081e365202fc2511b11010602f80d90082091c74d840b029e1f5c09d813c8083054c200805f008220b43a3404182a60a0c06c805f0156010409b813b013e3a44063812a8083055432e804081b3017c0a982511d3610042058747027a102c141865f0cc204ec030809f0fce3a44057c40f1d15017e057865f0c8a1ab432e80dd00be038410283af0251031e12685d51b12004471180c70d8a1b842ef87391c763a7a02fc05f050609447488d8908363a5202fc0dd02a650ec2a6805f05d2036408b814f850604ae74d8e91083a362202fc6410c7a02d402f41178a9a50ec320863d01c24b549a882e881bb037405781170352069431e864309d9045e16d839481bb02bc06e8e870192053c095865f0cba045c629414f8cba198461a836b19f504ae32f86610cc60a0c1ed8e8b02c2514a06ec0c90cba2eca057c0af0256054c31e86450c8608dc11e9418815f18f4322814f02a6191405780dd046e4c340eb40af82a6191432e8237261a02bca148040815f1aac32f866101c21d34057855f094d055635586a513363f020a9c65d0cbe180c09f414f857a0aec196413f8cba197c2f98e9a827b1984331810a82771aac35684f8826b355430e8d5c825f1984774412986123a1a079c02701e502fe05f828705a1034e0698a70824f15042af40df804e0032046c0df0596150c1f4808c811f0304047411586a61db445c860903ba060c1c5834682270f9ca2f40ed8c5a083c1ec40d38c263032066c541012e3aea060c05125a2030499a81128183030400a805125a22af4066805125a23772066c0c128ce030400a805125a209a402892d112bd0306028868f25a233e42848ca68027004c727409d80264d8204dc01302bd0266009929a80eb485466d406f954a185c695406d8c1e34ca035c31325f649c2034c2150bf5019e2ef8602807f009c01f4065a7b60c4a02ac47f0689013635982828027004c307890080272404009804d0732032403287dd0ff20152032c013009a0e64064806511f61a0c035806f11ea24342d580ed0fee1dac3dd80750d3a0bfc6d8806711be1f7c29488cb06f2234a033c013097a228c4698bf111950196037806d0c1a2432026c013009a0194968890c80cb001c009405581da2432026c8b32382009c02687f70f761d6402a886323a621f202ac8631202184c426805503fa0c4a02ac34f0d3a004c033806b00de08240ea88eb121a033404d404d913a009c3fb876b1e1e0034009403f802a00fa01cc10b0cc222c2010c2150131004e02a88b30042004c4264021804e218c01088eb1212185c01c85c511e900e643e883710da1c9c3c28723237a06e414483108043242430b80648027004c035806f00d20274472883d0042034c46640219212008404e88f10d7a20f400988e5009a01ac03780690a7e00e446a84b30182149a04ec021013a23aa069c7df01831f04394817c813b004c46f89090d7a02743f0874b0fc61dcc32e805500d601bc3ef88cb0a7e2a2c03a409da3822404037806d0c1a40ec47d4021906e0154009806b00de01a4013802111ca22ec433886d03721c8c0bd91bd096212cc46688d5002a474c441409b972a237a010c06b00de0084436871f23862e5400988de804301544594013921a24040098055004201d6035806d113a0cfc4594021802601bc036876f0e82183c30688fb00ea218c010889c80eb242403a88f4804323d4484806b00da503c0fe900c8027004c010890080eb0874a0740218c222312009c0551166242429e804d06a6373400984c5098601d2009c0c101360d4c02a806700d601a400f801300420c1c0b48899207235ec04e8f44813703042a289090a7a01341a98dcd106e23ac48082b700ea06e4394860f0faa) (ReplayFast.packedGroup 6 0x35240478cf3002a0a0c68b895709ee19c42a78a4b037205646cb408f8c1e0d4c34e803f08ca35242eb85390506009c1ed8503166a292c75384cf011b07f4081403f8c1e16dc7f5803f011a33ca01fc5b7287a3fac060860f06a60bfc00a8d17007e255c9888551000500fe1a985b7287a3fac30780151a2e0bfc06089572622000c25b866b004e041408d869d134646740fe8299007e2ab44fb826d0d860e2c290408d81821fdc2db8275004e3cfa033c54100cd0216269829280ff0a042d140118022502203ac011230d01c6008854880df00448cf406d80224922035c0111515019e008890e80c700440fa405f8022099a02cc0111b65014e10a805280170164084800a80b3014c4e4800a80a7002c087800b000e3fc4023808f0ffa1cf40d58bad19e633c42d485d8808f001c020c2830a12009c34383b90209004e29e80028017124400580131749002e00586870cd20bf201dcc07069649b2005c49100162cb2016c2ed06d60c32006c5110505000e94380030082003435e8d36801b000c69b8041001a00b401d9470801b011c0018d370076009c58f800d24c234c2006c041265e003469c838f0cde34ac5cb8bf909de169c1af82711e2a18ec40a8d01217a136c35c403b854a0102015c3db0505000e015800319b602ec84f4003804e00ec24880c10fee000c24781fd1cea2c1a001c00300a62384447405380a62682001c0531342000c01d8491060216dc02c806e80072fe4015803b092203043fb875925e20bbc307800d1a72310440087790fee1dac9af93190006267201dc027163e00ec02f94c300be0104029848f043e083c470861f1341017e18b80530aaa268201dc06f0076014c4cf88d928e2223c18080c1100201641388bf480b307140c6405380a60a0a02ad0350181014e02980551a6d014e519802b25f6145402c8047036246745a191450d1a3f5442d886f03fa0aa43fb87f50ffe0bc417980d70e421ebc3898143028a050439b8053032205dc0b187190e3a49ac9418227013604741be85571ce5016628a92fb146600ac00684910bf2030419187f70ffe1c843ac86171cea1c4ca1581fd0402035c02c81b1188101660a2814100a605fc0bc8085031608c437640559466011c020802b265e34e49258b96808301046928027163e2fe40068c41146606e46d38d38808301046924047801a3102020ca330082009c58f800d188225541b58d3880832e5c943828311c2010469b80470bee01b46954047808234dc13d800d1882349451981b90cfe34e417f8d311a6618a430e901903b61db445c81f1022a04dc838878921c2018c7b7849307063c7a020cd250d0e009c943800d0d861a741a98105242a34cc66d83c324f900360069286805b0044a5d400d805a010400686c106fe221a020c06d008e010405e8d37001a033424781fd005a0144035400d9a4a00b405e8d3700a234e4006802700aa2c7a006c00d00b234ca006c00d0af2098202cc02d017a34dc06087f5225e34e491287831a6101568788bf8808f02f406f8d36801b02f469b8027001a00b4023801500de02f469b802d00a2009c03581fd011a123a023c0bd00ea34da020c0bd1a6e00b40288bf505de13a201dc4911a5500b605e8d3700562e5c00382ed09d100ae0138b1e80270c6406440118056011c74880db008239c401d8e9f027a0a0c74a865f0c8a1ab432e8661005a11f474584131d36093c1248e2300220154772863f08063df42ea8e8d077a046c41787c30a26508c23b80fd0c1636d439d84431cb64554217851d0026052c0e58789291615ac967826d0251004e0208e710d561a94704859d002606042bb4055808239c4711802b1d2a104c74d82490022078c09b865f0c7a1914356865d0cc2190c26c930d025e3754276814d044a16ec74381a91b860a6472d80c904fa2ac41ed8a9c808f0a0c74a840d005a3a2a01dc05f0056011c745803b1361011e74d828308263a52019c40d050500ae14180470066010432f865d00aa35f40158d8f00b2095c6bc86030baa144ca278d6e80b3197c33080550056363c1e29226805700ac02a8d95081a366202ac02b00aa0164a128ec680b3015432f866107e200ac0198e49008e1aac1e2944f244e50dc6de8e2d0baa144a02ac0470066197c3308411083a01647298e4307e2513c0ae945d088636b470d80551ca90166208805913ae3a2c330815c80b3011c20d80330082197c32e82570c0638c42ea841b0822508c39d86cb1d6a197c33083f1088637eca278dc0808f0104738403380b20104023803304b901660238243027d011e02385e31d35011e0208e7100b200ac32f86610506027c20e8eb30fce17ac1f8944f008e3b2c2218dbd00aa38b202cc02b0cbe1984141809f1b1e0fc4a2787e70bd6110c6b780471b4235e402ac2ab037d00ae01585f100ce010412e402b8056019c02086ab0cbe1a9432e80550c0617540488d851af201646c7847d0bbe178c6d08d7d284601fc289873b1ade455403880d508ae129c6c884430fb2360416189030782167202ccd791b3201046c282830d56197c356865d0cc20fc422e84430abe0a846b78059050e37ec24f84a10c561bc46a092c1016e508c1638d7c8123019c14180911c6210540168e28812300b4141802b0cbe197402a86030baa177c2f18095082a027472194230e72)) (q (ReplayFast.packedGroup 6 0x3f3c7eb8ff31ff23e3c06182ad0da102ae0558049020601ec06180cd0a3e446487b90950c16056a066c00122160c8488640ab815608840008ded20b63cca055cf2d0a3e3cda052c16d198101ce0b69252804701cc03b80a4802b008c2e28014814b02ac052407ba056409428f8fc6802b0054a338022802b00540684023804e008c3538e050046150c03d4023819a032c9308df9004501ee00a807a819b0054067403b815e16dc03f84c70146033401d8059249604a406c40cd86160334094c555005d049e25180d3022f045c868411d817a00c405e804e823701048db8004813b029c04e4117a1ba147c7f14039876e1a7c01c41158be204549fa8ecc822b00941f4914d20760342089c099223a02fa062c0dd013901ae99681cf095501a606280690a8e01aa001c1510005043e20882828213104c141410388360a0a07fc41f050503f627b828281f3140c14140038a62000a077c533000503b629a800281d310dc00140e582ce000a071c439000503862b0800281bf05a400140dd8a76000a053c4bd0005011634d800280470114099401d803a008a052c57510e215ca043c543014d008e01180a4800b183c002407d810e1dc403e4005800a356a06dc00505b1036600289bc81af001407240d5800a098a069c005056903460028a8e819f00146ec40cd800a038a064c0051ab101ee002807a818f00140db40c5800a491a060c00522f502fe0028d1a8173001468640af800a3172056c005147d028e0028a4e813f001455d4099800a3532042c005173d01fe0028d6c80d7001468f4069800a354202ec005182501660028bb280a3001467b404f800a00bc0668fea808300146b44031800a4a02017c005275d00960028fea80170f94a2f40078686457a002c007001604240028a908017494c002c00500ba123a002c007001600540288005042a00bc141802504ca1a1c87282430dca03e41a0402f800e002c00a8005042a081c0178025111e01cc2158835287a225402c8fe4805f001c141802509fa23444474005813e001c2a1800b002a001403c8466800b0214003800b01821ff439a80510506150c0138005005e00c41ea8420805f0014003800b010a07142a180a3288644a40348027111e3a5c7b58f19045e0f0c14881fb281a4f22002c0070a86028ca2180690016005402780050786119c14a802f0896223a017c027000e02142a18031014601a40358041001600bc03f8e8f02e20262051c007038a002c00a9140813f001c005801502350216003800b002a150c045846680d3001c005809f046e511403483eb07c644a400a80f9000e002c04f944500d20f8c34f8041111e0214036409f800e150c005801503cd01a6003800b002a150c31f8463038a4502029c1351aa5011e25b800280830424003402f808200bc003800b00420dfc6d282ff05ca2fdc37c85fb04e60d52020c0070016494c0178007098e009401d402f808203043fb8759005e009c343803f01a500be01780418016001a017c0df01821fdc3ac816f0146001c0348215013e3e9a003c047000e0a0c02082152076082401780cd04d606ac2f6402f99f2001c0208053207600bc0d58376805f001c0208c3300a600941b2802f17c501060128cea805b00b42be92ec800f001c02092b2813f3e5c3e34099804a03043ff874f101e027c00a89cb031e161404c409f804a203c00185e9013d028e0128c06813f29a46978098807f05bc0824025804a16dc6604025814602bc55a8491013e00941f18015007e101a012cab5015e124406082ff10021de41678025051a36940568598804b2ad40578491287a014406087f701be027c1ea85c103fa0fac1f18353053e09bc01282cf156a02bc24880c110021de40748b0b1c8a02b61ae839f0a71027e2a18ab5015e124404f849101be03043fb80ad156a02bc1a98491287a0a8414c808b04de44949e5409f80d60bfc1a9943d0d0e02ec0458089051a02e4231809f041502ee42091b908d502e617f8da5245a068498d86c2815f124406087f701be1d64307816f181902b60fe8e748147124406087f701be39d43ac830f0c72183c2df94a119e5027e9ab88b7086e033a04ec52f0005026e77380028133311c0688d42812b37bc884408f89e20a0a02cc157000500ee0178ceb002a00ec66080558a86079a01dc35319820054687828300aa34fc27b8027165a00ec2eb8c5109f6291492887cd0faa1d64077403b802a343c1a982ff1ab6030401d80032622357201dcd5b01821fd4897869d1a7e005468782ff066e12dc02c8d7707d600ec4ab4055802a14fc02a81e71981015600a8d0f06a60bfc34e8683198211946ad8d5d000e030408d87f500aa1384001405586a61a742328d5b00ce3144a1e84b7286601b4a7189b3063629141ae8e18805f015401783530d3a0a0c0108c33011e40ec67885a9012a33dc00380c10fee33e40d587210ece537c1ae8cd714523914a518151042e262a04ac4651c15023e0178021011e40ec33f82ff0d3a05b4008408f99ce0d4c34e8cf7018240ec3fa8cf903561b0c366912f0f162e44001402f842a00bc0478113080d01566aa8cf300aa0246137939680ab50f431693ff011e00bc02a82ff0d3a19fc00840559ad2009c082820903fa0152047d43d05fe1a740768db0807f0d4c34e85b70c1e00fc2eb84650a72) (q (ReplayFast.packedGroup 6 0x4cac01bc00f01e200040138037270e502c01c40378002003c0788003006a1a9c246800d27fa156401b8e39079a1f9c2318cc0807300e401981031e2500e6864810f1e310036006802f00710106244848721964df42bd8d4e805f005c007802e802f003c002400d801e003400b9082801b0034003401780261022006c00f008205340068013002d01060208f19021e15c486440418066040c2b88f12801b003c2044003801a003c00185ca805f00bc01880270aba101a01fc08f01fa339a004c00900d5000e9fa8002807b4cbc001403b8012073a01cc009117100d66d4800280633814001402f8d7a000a012c67f0005008e0048c32804300241c9401f8012314200ec00916cd006e0048c4a802f00240ed40078006498400190db002e3a4c6ba801b1e2e020407f90c721be15c499580b3090e19f470286a7013a045c2ad84c1024203d4003401b8006001486d801700c2006c09890e1003a4cac863810921be180400c401d8006006c09890e102da1f9c00c90c68037000c05a84090ae205b4863862921c20066029802b0355005e0019261004e042c002c00500024cac4fd401580122bb2009cf150005003e9308002801b1804001400ba52a128a004c0bd0005001e02f80752741001600186a722ca000c3008139000a001c25c8001001100162a184d10e1a1cac3fd800528c1001e0008d8309ae4f2c0034009800617fc20340078006009c35391cb22ca498433f80070b36093c1288368800f000c05e84070812020c7a9400580064a3c3538017000200dc8a084070bfe000c349867b0099000e0138031020a0014012803b0005001608e80030002001c00280090016036c05c400b80fe002c0048007001a02141b785b90159003602c88270145002e002805c801300140038009004a000c02393fe8013000c00080d30132017403f80bf00b203f41144005801e000c000834f006200bc002800b0012229c8b1811a8017000c00594c70049002e00e80250006087c21840058006003c0178027020a0004211800501c60094a6381fd00260c4a002c003001e00c40178543107e01041a7800b001a03a400a94c700090056001801d224a4ffc012400d8006150c41f869d00164a641e1800100ae0a7404d80e501be01f2005c54307d6022c05d4007801e1a0c003800d24b9001e00a80d3002a003c34180030002006402280dd008e006c0058009000e016c245804100de186a005c003001e0064341800100ee002c11b8123023e05ac826809a8017000c00c80450015006e022804700da037400084a90012024c04d4019802a128c001800100d20bec86e4015801e000c2a1883f087a0092009c7572386044a007c02f0006000402a4009808e0312003c0b123e1000e0178025023200540518003000e01740ab80d716c1001e0188015000d000e0048031001e025c00a8013168a000c003805c8007029c06b86c316c203840014015806240ec04b8067002a0352004c0090082184c02880bf013e0264051801900ba030400d80af004e04146cd808d00c9006e02880990082184c04f800d00b2009c7ec81048033002404c80bf00a2009c9ee81048013010430980bf013e013c003805d00fe035c33880090d6e181c01382d302090026057880d102a1d643b58779007e0d6410e825f0012016200ac09901f20142006c5d700820084002400b800203ca003c025023200ec028800d05fe0c2c017807f000e39142cc826d002a007c05f800b0192479c04c400b895e002c3d6808f0995002e017854102a2028c1a9943f06161ca43af817902fa00640d6807903fa006c234800b0166015c072401fa946042a00ace4506160fb47c5400780fe02bc051802f00a200340488353287e0bfc34e835d07160e2400a839f07420b3c0d680c90362150406c801b07da001c05f83fd00e1001e1ea835d095e19c404784cd1d4e1e8c0fe912f05320a8435c80071ae215142a980ee80374c6c2a081df08c6022417380b6802b01fc18587810efe1d643d2912f00320c3c8fb81fd0c6a0f5435b85a5018d0036057807f00b240ec1b5867323a6031c86a4001801a0004012400d800200341f4802e801b032c00a86af09aa003400f85d128be195c32485af0b56008c00d94e30d6a03da011c015097640dca71401f801a010c07380dd0a8614fc0008027020e04942ad849509d6049a006c01f0a86003200fc8ed09aa3f1200ec01f060a07b40f581a10ab50036068800182da04b4a5384b50a864a3c33e8001004e00348d284ec801b07149b285ff0cfa1a4c35481c5003a150c00a8001090e008c9b280a10a8a12d494793cb004e05b405e8039021a179c00681a9056100360ed86a9255a00f40248943006a00340d98f95200e0c743d8404983b606ec80f9023022a012c80e403d81d600f43ab8759225e1e0402481bb0741012662691e316bd007600a867d0d7a4fac153881280033c549308073001e09ec07d8101096a009c33e80bd002a02942a1801d06ce4e8441f8125028e05240438e0527ea07841038df70d3e27dc14f829900c602a4a0f87711b7e11b4442811101da222ca2e807b015600040248ff71fda3f247fd857f01d50006000809520b64442024c0490a3e40bc88d90f9212e41dc7c780c305661b42055c2211e5d01ee055807b1de63bdc776858101d501ee024810300f6) (ReplayFast.packedGroup 4 0x3c00180350d4e00f40008007229a11f46ba800a80070004003802f001200340028011002e004c00a836b201e00fc2518003004e00646738b1519d6335c2be802d0c2e00c485f81fd15361aa44fb916280330014008802f002e00040038009002600541b58003001e03e469f802b229a42da00acd4f01f233e2009c003217a0dac4ab401180061ec2002c001000e003c00280131dc9001600e800f000a006c001801f004e0052000c0110032004c01080011a9e006c1b58b9c8003004400c80010006009c0118d5d176a33e40148b388047006400880010006009c012801d003e005600a802300530bb407c802b10510096008802100060dac3d840218022000c0078021004a00ec21a857100a6439c01990ce804b0084001800f004a15c4314805321fa00cc877402580420064009848d001a000c243929d1a7d008600c80210052000401886a700221234006800f217600ec6ba857108c632b497f80f92191008600c80130c1e352200cc00f26560044246800d001e006480984091b56122401d90e3075a4d542bf8d4e80330044246800d001e00cc2048dab00760eb40204011801e009401a803d0d3e00dc01c80190066102400880b50166010417f8020803300e40078037000643240028409091200648734039801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36070 : (runProg 6 (evenMask 217) (s36070,get4 s36070 0) p36070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h100 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36070 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,Z7405,(R u1 Z5 1)⟩,⟨Z884,(R (R Z4975 u78 78) u117 117),Z884,Z884⟩,⟨(R u99 Z1808 99),(R (R Z5569 u56 56) u120 120),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u84 Z2707 84),Z6296,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z268,Z4364,(R (R Z7643 u28 28) u92 92),Z268⟩,⟨(R u54 Z1080 54),(R Z5249 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2013 71),(R (R Z5676 u100 100) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),Z6524,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z481 74),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7808 u108 108),(R u74 Z481 74)⟩,⟨(R u121 Z1276 121),(R Z5361 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,(R (R Z5793 u56 56) u120 120),Z2252,Z2252⟩,⟨Z3388,(R (R Z6808 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z705,(R (R Z4856 u56 56) u120 120),Z705,Z705⟩,⟨Z1581,(R Z5469 u117 117),Z1581,Z1581⟩,⟨Z2472,Z5982,Z2472,Z2472⟩,⟨Z3615,Z7030,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4024,Z7458,(R u65 Z32 65)⟩,⟨Z915,(R (R Z5008 u78 78) u117 117),Z915,Z915⟩,⟨(R Z1842 u35 35),(R (R (R Z5595 u56 56) u100 100) u120 120),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2838,Z6360,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),Z4413,(R (R (R Z7693 u28 28) u92 92) u108 108),(R u7 Z317 7)⟩,⟨(R Z1128 u118 118),(R (R Z5282 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2071,(R (R Z5703 u100 100) u117 117),Z2071,Z2071⟩,⟨(R u126 Z3198 126),(R (R Z6568 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z523,(R (R Z4750 u78 78) u127 127),Z523,Z523⟩,⟨(R Z1363 u28 28),Z5395,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5817,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3452,Z6848,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4880 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5493 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u108 108),Z6026,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3696,(R Z7234 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,(R (R Z7522 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R (R Z5041 u78 78) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1923 u117 117),(R (R Z5629 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2951 121),Z6416,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R (R Z7739 u28 28) u92 92),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5314,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R (R Z5740 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3306 126),Z6664,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4798 u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5420,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z5841,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,(R Z6913 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z779,(R Z4903 u127 127),Z779,Z779⟩,⟨(R u1 Z1677 1),Z5515,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2584 u58 58),(R Z6086 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3741,(R (R Z7297 u28 28) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4301 u56 56) u120 120),(R (R Z7591 u28 28) u92 92),(R u84 Z181 84)⟩,⟨Z1032,Z5216,Z1032,Z1032⟩,⟨Z1968,(R Z5652 u127 127),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4640 u56 56) u120 120),(R (R Z7762 u28 28) u92 92),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),(R Z5340 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2212,Z5768,Z2212,Z2212⟩,⟨Z3351,(R Z6727 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z623,(R Z4825 u127 127),Z623,Z623⟩,⟨Z1555,Z5437,Z1555,Z1555⟩,⟨Z2428,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2428,Z2428⟩,⟨Z3572,Z6986,Z3572,Z3572⟩⟩,⟨⟨Z811,(R (R Z4951 u78 78) u127 127),Z811,Z811⟩,⟨Z1735,(R Z5541 u127 127),Z1735,Z1735⟩,⟨(R u99 Z2647 99),Z6224,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3808,(R (R Z7356 u28 28) u92 92),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R (R Z7424 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R (R Z4979 u78 78) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z5575,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u54 Z2729 54),(R (R Z6310 u28 28) u92 92),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z289,(R Z4376 u100 100),(R (R Z7650 u28 28) u92 92),Z289⟩,⟨(R u54 Z1089 54),Z5258,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5680 u100 100),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6536 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R (R Z4723 u56 56) u120 120),(R Z7833 u108 108),(R (R u74 Z488 74) u78 78)⟩,⟨Z1282,Z5366,Z1282,Z1282⟩,⟨Z2256,(R Z5798 u117 117),Z2256,Z2256⟩,⟨Z3425,Z6830,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z4864 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,(R Z5477 u117 117),Z1590,Z1590⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5990 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3620,(R (R Z7178 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4064 u78 78),Z7476,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5018 u56 56) u78 78) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1882,(R Z5604 u117 117),Z1882,Z1882⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6370,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4420 u127 127),Z7699,(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u120 120),Z5710,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),(R Z6588 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z535,Z4782,Z535,Z535⟩,⟨Z1386,Z5401,Z1386,Z1386⟩,⟨(R Z2321 u61 61),(R Z5822 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,(R Z6859 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),Z4884,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,(R Z5499 u117 117),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,(R (R Z7251 u28 28) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4240 u117 117),(R (R Z7530 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1006 84),(R (R Z5050 u78 78) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1928,(R Z5634 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z6430,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4560,(R (R (R Z7744 u28 28) u92 92) u108 108),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z5324 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6680,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z574 74),Z4802,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1497,Z5424,Z1497,Z1497⟩,⟨Z2403,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2403,Z2403⟩,⟨Z3522,(R Z6928 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z790,(R Z4937 u78 78),Z790,Z790⟩,⟨(R u65 Z1694 65),(R Z5520 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6172,Z2602,Z2602⟩,⟨Z3757,(R Z7303 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4312 u127 127),(R (R Z7595 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z5222,Z1049,Z1049⟩,⟨(R Z1975 u118 118),(R (R Z5659 u100 100) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3020 57),Z6484,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4660 u117 117),(R (R Z7766 u28 28) u92 92),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1232 u120 120),Z5345,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u99 Z2232 99),Z5772,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3357,Z6758,Z3357,Z3357⟩⟩,⟨⟨Z644,(R Z4834 u117 117),Z644,Z644⟩,⟨Z1559,Z5441,Z1559,Z1559⟩,⟨Z2438,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2438,Z2438⟩,⟨Z3589,(R (R Z6995 u28 28) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),(R Z4958 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z5551,Z1755,Z1755⟩,⟨(R u99 Z2656 99),Z6244,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3830,(R (R Z7361 u28 28) u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R (R Z7447 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R Z4985 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R (R Z5583 u117 117) u127 127),Z1831,Z1831⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6332,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z296,Z4392,(R Z7656 u108 108),Z296⟩,⟨Z1110,(R (R Z5265 u56 56) u120 120),Z1110,Z1110⟩,⟨Z2035,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2035,Z2035⟩,⟨(R Z3118 u108 108),(R (R Z6550 u28 28) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u74 Z492 74) u78 78),(R Z4735 u78 78),(R Z7839 u108 108),(R (R u74 Z492 74) u78 78)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5374,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2260,(R Z5806 u127 127),Z2260,Z2260⟩,⟨Z3434,(R (R Z6839 u28 28) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),Z4868,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1602 u127 127),Z5481,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2489,Z6006,Z2489,Z2489⟩,⟨Z3661,(R (R Z7192 u28 28) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u78 78),(R Z7485 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R (R Z5032 u78 78) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,(R Z5613 u117 117),Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6386 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4457 u56 56) u120 120),(R Z7723 u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5301,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R (R Z5722 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6600,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4788,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1391 u92 92),(R (R Z5409 u56 56) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2344,(R (R Z5829 u56 56) u120 120),Z2344,Z2344⟩,⟨Z3472,Z6871,Z3472,Z3472⟩⟩,⟨⟨Z770,(R Z4888 u127 127),Z770,Z770⟩,⟨(R Z1653 u92 92),(R (R Z5505 u117 117) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u121 Z2547 121),Z6056,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3722,(R (R Z7256 u28 28) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z156,Z4248,(R Z7553 u108 108),Z156⟩,⟨(R u84 Z1015 84),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1937,(R (R Z5640 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z6440,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4600,(R (R Z7754 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),(R Z5328 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2167,Z5754,Z2167,Z2167⟩,⟨Z3323,(R Z6694 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z4809 u117 117),Z599,Z599⟩,⟨(R u126 Z1533 126),(R (R Z5428 u56 56) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2412,(R Z5852 u127 127),Z2412,Z2412⟩,⟨Z3547,(R Z6955 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z802,(R Z4941 u78 78),Z802,Z802⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5530 u100 100),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2611 u118 118),Z6188,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3762,(R (R Z7333 u28 28) u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4324 u100 100),Z7618,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z5232 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R Z5665 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),(R (R Z6494 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4671 u127 127),Z7782,(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5351 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2244,(R (R Z5780 u56 56) u120 120),Z2244,Z2244⟩,⟨Z3375,(R (R Z6769 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u78 78),(R Z4839 u100 100),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1569,(R (R Z5450 u100 100) u117 117),Z1569,Z1569⟩,⟨(R Z2450 u127 127),Z5956,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3595,Z7001,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),(R Z4964 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),(R Z5558 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2666,Z6260,Z2666,Z2666⟩,⟨Z3841,Z7369,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3992,(R (R Z7452 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R (R Z4990 u78 78) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1835,(R Z5588 u100 100),Z1835,Z1835⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6348,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4408 u117 117),(R Z7683 u108 108),(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),(R Z5273 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2053 u56 56),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z6560 u28 28) u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z515,(R Z4745 u78 78),Z7847,Z515⟩,⟨Z1341,(R Z5381 u127 127),Z1341,Z1341⟩,⟨Z2267,(R Z5812 u117 117),Z2267,Z2267⟩,⟨Z3445,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),Z4874,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨(R Z2501 u108 108),(R Z6014 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3670,(R Z7211 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4112 u56 56) u78 78) u120 120),(R Z7508 u108 108),(R u65 Z64 65)⟩,⟨Z958,(R Z5037 u78 78),Z958,Z958⟩,⟨Z1902,Z5619,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z6404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4464,(R (R Z7735 u28 28) u92 92),Z334⟩,⟨(R u71 Z1158 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z5734 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6628,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4792,Z551,Z551⟩,⟨Z1461,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2377 126),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,(R Z6878 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z774,(R (R (R Z4898 u56 56) u117 117) u120 120),Z774,Z774⟩,⟨(R Z1657 u92 92),(R Z5509 u100 100),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u54 Z2561 54),Z6068,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3733,Z7280,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4264,(R (R Z7578 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5204 u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1957,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z6452,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4628,(R (R Z7758 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5333,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨Z3333,Z6704,Z3333,Z3333⟩⟩,⟨⟨Z615,Z4813,Z615,Z615⟩,⟨(R u126 Z1544 126),Z5433,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,(R (R Z5859 u117 117) u127 127),Z2423,Z2423⟩,⟨Z3564,(R (R Z6972 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R Z806 u78 78),(R Z4946 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1724,Z5535,Z1724,Z1724⟩,⟨(R Z2634 u35 35),Z6200,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3784,(R Z7339 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z247,Z4344,(R (R Z7633 u28 28) u92 92),Z247⟩,⟨(R Z1075 u117 117),Z5245,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5670 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6512,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z4697 u56 56) u120 120),(R Z7791 u108 108),(R u74 Z469 74)⟩,⟨(R u121 Z1268 121),(R Z5355 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2248,Z2248⟩,⟨Z3382,(R Z6775 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z4845 u100 100) u117 117),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1577,Z5457,Z1577,Z1577⟩,⟨Z2454,Z5974,Z2454,Z2454⟩,⟨Z3610,Z7022,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R Z4968 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),(R (R Z5563 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2680,(R Z6280 u108 108),Z2680,Z2680⟩,⟨Z3860,Z7391,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R (R Z7413 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R (R (R Z4976 u56 56) u78 78) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z5570,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6300,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z269,(R Z4367 u127 127),(R (R Z7646 u28 28) u92 92),Z269⟩,⟨Z1082,(R (R Z5254 u100 100) u117 117),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3059 121),Z6526,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z482 74),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7809,(R u74 Z482 74)⟩,⟨(R u121 Z1277 121),(R (R Z5362 u100 100) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z5794,Z2253,Z2253⟩,⟨Z3390,Z6812,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z4859,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,(R (R Z5470 u56 56) u120 120),Z1582,Z1582⟩,⟨(R (R Z2475 u46 46) u64 64),Z5984,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3616,(R Z7031 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4048 u127 127),Z7459,(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z5009 u56 56) u78 78) u120 120),Z917,Z917⟩,⟨Z1871,Z5598,Z1871,Z1871⟩,⟨Z2839,(R (R Z6362 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),Z4415,(R (R Z7694 u28 28) u92 92),(R u71 Z318 71)⟩,⟨Z1129,(R Z5288 u117 117),Z1129,Z1129⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R (R Z5704 u100 100) u117 117) u127 127),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3199 126),Z6572,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z525,(R Z4772 u100 100),Z525,Z525⟩,⟨(R Z1364 u28 28),(R Z5396 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5819 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,Z6850,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z746 71),Z4881,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5495 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u108 108),Z6028,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3707,Z7242,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4224,(R (R Z7525 u28 28) u92 92),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1000 84),(R (R Z5043 u78 78) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1924,Z5630,Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z6418,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4524,(R (R Z7740 u28 28) u92 92),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5316,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6668,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z571 u28 28),Z4799,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1487,Z5421,Z1487,Z1487⟩,⟨(R u126 Z2391 126),(R Z5842 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩,⟨⟨Z780,(R (R Z4933 u78 78) u117 117),Z780,Z780⟩,⟨(R u1 Z1678 1),(R Z5517 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2589,Z6092,Z2589,Z2589⟩,⟨Z3753,Z7298,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4303 u56 56) u120 120),(R (R Z7592 u28 28) u92 92),(R u84 Z184 84)⟩,⟨Z1044,(R Z5218 u117 117),Z1044,Z1044⟩,⟨(R Z1971 u118 118),(R Z5653 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6476,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z387,Z4644,(R (R (R Z7763 u28 28) u92 92) u108 108),Z387⟩,⟨(R u84 Z1220 84),Z5341,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2213 u35 35),Z5769,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3352,Z6748,Z3352,Z3352⟩⟩,⟨⟨Z625,Z4828,Z625,Z625⟩,⟨Z1556,Z5438,Z1556,Z1556⟩,⟨Z2429,(R (R Z5866 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3574,(R Z6988 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R Z4952 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R (R Z5548 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u99 Z2649 99),Z6232,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3809,(R (R Z7357 u28 28) u92 92),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R (R Z7434 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z4981 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5576 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2735,(R (R Z6312 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨Z292,Z4377,(R (R Z7651 u28 28) u92 92),Z292⟩,⟨Z1103,Z5261,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6538 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R (R Z4724 u56 56) u120 120),Z7834,(R (R u74 Z489 74) u78 78)⟩,⟨Z1288,(R Z5369 u117 117),Z1288,Z1288⟩,⟨Z2257,(R (R Z5799 u56 56) u120 120),Z2257,Z2257⟩,⟨Z3427,Z6833,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4865 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,(R (R Z5478 u56 56) u120 120),Z1591,Z1591⟩,⟨Z2482,(R (R Z5992 u28 28) u92 92),Z2482,Z2482⟩,⟨Z3635,Z7182,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u78 78),Z7480,(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R (R Z5020 u78 78) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,(R (R Z5605 u56 56) u120 120),Z1885,Z1885⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6380,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4432,(R Z7708 u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z5296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5713 u117 117),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3205 126),Z6592,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z538,Z4785,Z538,Z538⟩,⟨(R Z1388 u92 92),(R Z5402 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2334,(R (R Z5825 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3469,Z6860,Z3469,Z3469⟩⟩,⟨⟨Z754,(R Z4885 u117 117),Z754,Z754⟩,⟨Z1641,(R (R Z5500 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z6048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4241 u56 56) u120 120),Z7531,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u54 Z1930 54),(R (R Z5635 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2956 121),Z6432,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4579 u56 56) u120 120),(R (R Z7745 u28 28) u92 92),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5325,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z5748 u117 117),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3320,Z6686,Z3320,Z3320⟩⟩,⟨⟨Z577,Z4806,Z577,Z577⟩,⟨Z1498,Z5425,Z1498,Z1498⟩,⟨Z2404,(R (R Z5849 u117 117) u127 127),Z2404,Z2404⟩,⟨Z3524,Z6940,Z3524,Z3524⟩⟩,⟨⟨Z791,(R Z4938 u78 78),Z791,Z791⟩,⟨(R u65 Z1695 65),(R Z5526 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u118 118),Z6176,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3758,(R (R Z7322 u28 28) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4313,(R (R Z7596 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,Z5224,Z1050,Z1050⟩,⟨(R Z1976 u118 118),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3021 57),Z6486,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4663 u56 56) u120 120),(R (R Z7767 u28 28) u92 92),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1235,Z5346,Z1235,Z1235⟩,⟨(R u99 Z2233 99),(R (R Z5776 u56 56) u120 120),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3359,(R Z6760 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4835 u56 56) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1560,(R Z5442 u127 127),Z1560,Z1560⟩,⟨Z2440,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2440,Z2440⟩,⟨Z3591,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),(R Z4961 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5555 u117 117),Z1756,Z1756⟩,⟨(R u99 Z2658 99),Z6248,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3833,Z7364,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R (R (R Z7449 u28 28) u92 92) u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R (R Z4987 u78 78) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1832,(R (R Z5584 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6336 u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R Z297 u78 78),Z4396,(R Z7674 u108 108),(R Z297 u78 78)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z2041,(R Z5691 u100 100),Z2041,Z2041⟩,⟨(R Z3119 u92 92),(R (R Z6552 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z493,(R Z4737 u78 78),(R Z7843 u108 108),Z493⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5375,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2261,(R (R Z5808 u56 56) u120 120),Z2261,Z2261⟩,⟨Z3437,(R (R Z6840 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),Z4869,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u127 127),Z5483,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2490,Z6008,Z2490,Z2490⟩,⟨Z3663,Z7196,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4092 u78 78),(R (R Z7491 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1895,(R (R Z5614 u56 56) u120 120),Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6392,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4459 u56 56) u120 120),(R Z7727 u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R (R Z5729 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z6610,Z3231,Z3231⟩⟩,⟨⟨(R Z544 u67 67),Z4789,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1392 u92 92),(R Z5411 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2345,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2345,Z2345⟩,⟨Z3488,Z6873,Z3488,Z3488⟩⟩,⟨⟨Z771,(R (R Z4891 u56 56) u120 120),Z771,Z771⟩,⟨(R Z1654 u92 92),(R (R Z5506 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u121 Z2548 121),Z6060,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3725,Z7259,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z159,(R Z4252 u127 127),(R Z7561 u108 108),Z159⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5056 u78 78) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u54 Z1940 54),Z5641,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2960 121),Z6442,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4611 u56 56) u120 120),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u71 Z363 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5329,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u74 Z2171 74),Z5755,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3325,(R Z6698 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z603,(R (R Z4810 u56 56) u120 120),Z603,Z603⟩,⟨(R u126 Z1535 126),Z5429,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,(R (R Z5854 u56 56) u120 120),Z2413,Z2413⟩,⟨Z3548,Z6957,Z3548,Z3548⟩⟩,⟨⟨Z803,(R Z4942 u78 78),Z803,Z803⟩,⟨(R u65 Z1704 65),(R (R Z5531 u100 100) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u118 118),Z6192,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3763,Z7334,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4328,(R Z7619 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5234 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5666 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),(R (R Z6496 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4681 u56 56) u120 120),(R Z7783 u108 108),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z5352 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2245,Z2245⟩,⟨Z3376,Z6770,Z3376,Z3376⟩⟩,⟨⟨Z651,(R Z4840 u100 100),Z651,Z651⟩,⟨Z1571,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1571,Z1571⟩,⟨(R Z2451 u127 127),Z5964,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3596,Z7003,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4965 u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z5559,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2668,Z6264,Z2668,Z2668⟩,⟨Z3854,Z7383,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,Z7455,(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R (R (R Z4998 u78 78) u100 100) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,(R Z5589 u100 100),Z1836,Z1836⟩,⟨Z2825,Z6350,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4409 u56 56) u120 120),(R (R Z7688 u28 28) u92 92),(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),(R (R Z5274 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2054 u56 56),(R Z5696 u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6562 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z518,(R (R Z4747 u78 78) u117 117),(R Z7850 u108 108),Z518⟩,⟨Z1355,(R (R Z5387 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2268,(R (R Z5814 u56 56) u120 120),Z2268,Z2268⟩,⟨Z3446,(R (R Z6845 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R Z4875 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R Z5487 u127 127),Z1614,Z1614⟩,⟨(R Z2502 u108 108),(R Z6016 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3689,(R (R Z7217 u28 28) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4116 u78 78),Z7510,(R u65 Z65 65)⟩,⟨Z961,(R (R Z5038 u78 78) u117 117),Z961,Z961⟩,⟨Z1919,(R (R Z5622 u56 56) u120 120),Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6408,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4467 u127 127),(R (R Z7736 u28 28) u92 92),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R (R Z5735 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6656,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z553,Z4793,Z553,Z553⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5417 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z5837 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,(R Z6879 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z775,(R Z4899 u117 117),Z775,Z775⟩,⟨(R Z1658 u92 92),Z5511,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u54 Z2573 54),Z6080,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3735,Z7282,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4284,Z7582,(R Z165 u20 20)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5205 u56 56) u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1961,(R (R Z5649 u117 117) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2964 121),(R (R Z6454 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4633 u117 117),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),(R (R Z5337 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2190,(R (R Z5765 u56 56) u120 120),Z2190,Z2190⟩,⟨Z3337,Z6708,Z3337,Z3337⟩⟩,⟨⟨Z618,(R Z4814 u100 100),Z618,Z618⟩,⟨(R Z1547 u78 78),Z5434,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2425,(R (R Z5860 u56 56) u120 120),Z2425,Z2425⟩,⟨Z3566,Z6976,Z3566,Z3566⟩⟩,⟨⟨(R Z807 u78 78),(R Z4947 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1726,Z5537,Z1726,Z1726⟩,⟨(R Z2637 u35 35),Z6212,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3789,Z7347,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z259,(R Z4356 u117 117),Z7637,Z259⟩,⟨Z1076,(R Z5246 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R (R Z5671 u100 100) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z6516,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4699 u56 56) u120 120),(R Z7792 u108 108),(R u74 Z470 74)⟩,⟨(R u121 Z1270 121),(R Z5356 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,(R Z5788 u127 127),Z2249,Z2249⟩,⟨Z3384,(R (R Z6783 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4846 u56 56) u100 100) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1578,Z5459,Z1578,Z1578⟩,⟨Z2459,Z5976,Z2459,Z2459⟩,⟨Z3611,(R Z7023 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z859,(R Z4969 u78 78),Z859,Z859⟩,⟨(R u99 Z1802 99),Z5564,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2694,Z6284,Z2694,Z2694⟩,⟨Z3861,(R Z7392 u108 108),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,Z7417,(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z4977 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5571 u127 127),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u54 Z2722 54),Z6304,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z270,(R Z4368 u127 127),(R (R Z7647 u28 28) u92 92),Z270⟩,⟨(R u54 Z1086 54),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2018 71),(R Z5678 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),Z6532,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4716 u117 117),(R Z7813 u108 108),(R u74 Z486 74)⟩,⟨(R u121 Z1279 121),Z5364,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z5795 u127 127),Z2254,Z2254⟩,⟨Z3422,(R (R Z6819 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4861,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z5472 u127 127),Z1584,Z1584⟩,⟨(R (R Z2477 u46 46) u64 64),Z5986,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3618,(R Z7032 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4056 u78 78),Z7474,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z938 u20 20),(R (R Z5011 u78 78) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1873,Z5601,Z1873,Z1873⟩,⟨Z2840,(R (R Z6364 u28 28) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z320 71),Z4416,(R (R Z7695 u28 28) u92 92),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u100 100),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3200 126),Z6580,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z526,Z4774,Z526,Z526⟩,⟨Z1379,Z5397,Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5820 u56 56) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3455,(R Z6852 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z748 71),(R Z4882 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,(R (R Z5496 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2507,Z6036,Z2507,Z2507⟩,⟨Z3708,(R Z7244 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4236,(R (R (R Z7527 u28 28) u92 92) u108 108),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1002 84),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R Z5631 u127 127),Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6420,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4543 u56 56) u120 120),(R (R Z7742 u28 28) u92 92),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5319,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R (R Z5744 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4800,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1495,Z5422,Z1495,Z1495⟩,⟨Z2401,(R Z5843 u117 117),Z2401,Z2401⟩,⟨Z3519,(R (R Z6922 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z782,(R (R (R Z4934 u56 56) u78 78) u120 120),Z782,Z782⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5518 u56 56) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2590,Z6094,Z2590,Z2590⟩,⟨Z3754,Z7301,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4304 u56 56) u120 120),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R Z189 u67 67) u100 100)⟩,⟨Z1046,(R (R Z5219 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z1973 u118 118),(R Z5656 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3018,(R Z6478 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4647 u127 127),(R (R (R Z7764 u28 28) u92 92) u108 108),(R u1 Z398 1)⟩,⟨Z1222,Z5342,Z1222,Z1222⟩,⟨(R u99 Z2226 99),(R Z5770 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3353,Z6753,Z3353,Z3353⟩⟩,⟨⟨Z638,Z4832,Z638,Z638⟩,⟨Z1557,(R Z5439 u117 117),Z1557,Z1557⟩,⟨Z2432,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2432,Z2432⟩,⟨Z3575,Z6990,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R Z4953 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5549,Z1744,Z1744⟩,⟨(R u99 Z2651 99),Z6236,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3821,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,Z7438,(R u1 Z17 1)⟩,⟨Z895,(R Z4983 u78 78),Z895,Z895⟩,⟨Z1829,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1829,Z1829⟩,⟨(R Z2745 u61 61),Z6316,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z294 u78 78),Z4380,Z7652,(R Z294 u78 78)⟩,⟨Z1105,Z5262,Z1105,Z1105⟩,⟨Z2030,(R (R Z5686 u100 100) u127 127),Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6546 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z490 74),(R (R (R Z4727 u56 56) u120 120) u127 127),Z7836,(R u74 Z490 74)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5370 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2258,Z5800,Z2258,Z2258⟩,⟨Z3428,(R Z6835 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),Z4866,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,Z5479,Z1600,Z1600⟩,⟨Z2484,Z5996,Z2484,Z2484⟩,⟨Z3641,(R Z7184 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4072 u78 78),Z7482,(R u1 Z39 1)⟩,⟨Z943,(R (R Z5025 u78 78) u117 117),Z943,Z943⟩,⟨Z1888,Z5608,Z1888,Z1888⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6382,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4440,(R Z7719 u108 108),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5299 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5714 u56 56) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3206 126),Z6594,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z540 u67 67),Z4786,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1389 u92 92),(R (R Z5405 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2336,(R Z5827 u127 127),Z2336,Z2336⟩,⟨Z3470,Z6869,Z3470,Z3470⟩⟩,⟨⟨Z758,(R (R Z4886 u56 56) u120 120),Z758,Z758⟩,⟨Z1646,(R Z5502 u127 127),Z1646,Z1646⟩,⟨(R u121 Z2541 121),Z6050,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,(R (R Z7254 u28 28) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4243 u56 56) u120 120),Z7533,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1009 84),(R (R (R Z5053 u78 78) u117 117) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1931,(R Z5637 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z6434 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4587 u127 127),(R (R Z7746 u28 28) u92 92),(R u7 Z344 7)⟩,⟨Z1177,(R Z5326 u127 127),Z1177,Z1177⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z5750 u56 56) u120 120),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3321,Z6688,Z3321,Z3321⟩⟩,⟨⟨(R u74 Z583 74),Z4807,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1499,Z5426,Z1499,Z1499⟩,⟨Z2405,(R (R Z5850 u56 56) u120 120),Z2405,Z2405⟩,⟨Z3545,(R Z6942 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z794,(R Z4939 u78 78),Z794,Z794⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5528 u100 100) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2608 u118 118),Z6180,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3759,Z7326,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4316,Z7597,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5227,Z1051,Z1051⟩,⟨Z1977,(R Z5661 u100 100),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6488,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4664 u56 56) u120 120),(R (R Z7768 u28 28) u92 92),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u57 Z1239 57),(R (R Z5349 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),Z5777,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3372,Z6764,Z3372,Z3372⟩⟩,⟨⟨(R Z647 u78 78),(R Z4837 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1565,(R Z5443 u100 100),Z1565,Z1565⟩,⟨(R Z2448 u127 127),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3593,(R (R Z6999 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4962 u78 78) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R (R Z5556 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u99 Z2659 99),Z6252,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3835,(R Z7366 u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R (R Z7450 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1833,Z1833⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6340,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4400,Z7679,(R Z298 u78 78)⟩,⟨Z1116,(R Z5267 u127 127),Z1116,Z1116⟩,⟨Z2048,(R (R Z5692 u100 100) u127 127),Z2048,Z2048⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R (R Z6554 u28 28) u92 92) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z503,(R (R Z4739 u78 78) u100 100),(R Z7844 u108 108),Z503⟩,⟨(R u74 Z1322 74),(R (R Z5379 u56 56) u120 120),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2262,(R Z5810 u127 127),Z2262,Z2262⟩,⟨Z3441,(R (R Z6842 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),Z4870,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u127 127),(R Z5484 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2495,Z6010,Z2495,Z2495⟩,⟨Z3665,(R Z7198 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4100 u78 78),Z7495,(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R (R Z5035 u78 78) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,Z5615,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z6394,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4460 u56 56) u120 120),(R Z7729 u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),(R Z5731 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6614 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),Z4790,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1393,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1393,Z1393⟩,⟨Z2346,(R (R Z5834 u117 117) u127 127),Z2346,Z2346⟩,⟨Z3489,(R Z6874 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z772,(R Z4893 u127 127),Z772,Z772⟩,⟨(R Z1655 u92 92),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2556 u117 117),(R (R Z6062 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3729,(R Z7261 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4256,(R (R Z7568 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5195,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1951,(R Z5642 u127 127),Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z6446,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4619 u127 127),(R (R Z7756 u28 28) u92 92),(R u71 Z364 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5330,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u74 Z2180 74),(R Z5757 u117 117),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3326,(R Z6700 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z606,Z4811,Z606,Z606⟩,⟨(R u126 Z1539 126),(R Z5430 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2415,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2415,Z2415⟩,⟨Z3550,(R (R Z6961 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z804,(R Z4944 u78 78),Z804,Z804⟩,⟨Z1712,Z5533,Z1712,Z1712⟩,⟨Z2613,(R (R Z6194 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3764,Z7337,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4332,Z7620,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u117 117),Z5240,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5668 u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6500,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4683 u56 56) u120 120),(R Z7787 u108 108),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5353 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,(R Z5784 u117 117),Z2246,Z2246⟩,⟨Z3378,Z6773,Z3378,Z3378⟩⟩,⟨⟨Z654,(R Z4842 u100 100),Z654,Z654⟩,⟨Z1572,(R (R Z5453 u100 100) u127 127),Z1572,Z1572⟩,⟨(R Z2452 u127 127),Z5968,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3608,(R Z7005 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z853 65),(R Z4966 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z5560,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2669,Z6272,Z2669,Z2669⟩,⟨Z3858,(R Z7384 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4004 u100 100),Z7456,(R u65 Z30 65)⟩,⟨Z908,(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),Z908,Z908⟩,⟨Z1837,(R Z5590 u100 100),Z1837,Z1837⟩,⟨Z2836,Z6352,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4411 u56 56) u120 120),(R (R Z7691 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R Z1126 u118 118),Z5275,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u56 56),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6564 u28 28) u92 92),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z519,(R (R (R Z4748 u56 56) u78 78) u120 120),Z519,Z519⟩,⟨Z1358,Z5390,Z1358,Z1358⟩,⟨Z2295,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2295,Z2295⟩,⟨Z3447,(R (R Z6846 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),Z4876,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5491 u56 56) u120 120),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2503 u108 108),Z6020,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3690,Z7221,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4119 u78 78) u127 127),(R Z7518 u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z969 u67 67),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1920 u117 117),Z5625,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),(R (R Z6410 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4468 u127 127),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),(R Z5737 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),(R Z6658 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z555,(R (R Z4796 u56 56) u120 120),Z555,Z555⟩,⟨(R (R Z1470 u30 30) u61 61),Z5418,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z5838,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3501,(R (R Z6907 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z777,(R (R Z4901 u56 56) u120 120),Z777,Z777⟩,⟨Z1659,Z5513,Z1659,Z1659⟩,⟨Z2576,Z6082,Z2576,Z2576⟩,⟨Z3737,(R Z7283 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4289,(R (R Z7588 u28 28) u92 92),(R Z166 u20 20)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5208,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1963,(R (R Z5650 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6456 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4636 u117 117),(R (R Z7760 u28 28) u92 92),(R u71 Z368 71)⟩,⟨Z1210,Z5338,Z1210,Z1210⟩,⟨Z2196,Z5766,Z2196,Z2196⟩,⟨Z3339,Z6710,Z3339,Z3339⟩⟩,⟨⟨Z620,(R Z4822 u117 117),Z620,Z620⟩,⟨Z1553,Z5435,Z1553,Z1553⟩,⟨Z2426,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2426,Z2426⟩,⟨Z3569,(R Z6978 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4949 u56 56) u78 78) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1729,(R Z5538 u117 117),Z1729,Z1729⟩,⟨(R u99 Z2642 99),Z6216,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3805,(R Z7349 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z264,(R (R Z4359 u56 56) u120 120),(R Z7639 u108 108),Z264⟩,⟨Z1077,(R Z5247 u100 100),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5672 u100 100),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z3047 121),(R Z6518 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4700 u56 56) u120 120),(R Z7793 u108 108),(R u74 Z476 74)⟩,⟨(R u121 Z1271 121),(R Z5357 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,Z5790,Z2250,Z2250⟩,⟨Z3385,Z6787,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4847 u100 100),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1579,(R (R Z5461 u56 56) u120 120),Z1579,Z1579⟩,⟨Z2461,Z5978,Z2461,Z2461⟩,⟨Z3613,Z7026,Z3613,Z3613⟩⟩,⟨⟨Z864,(R Z4971 u78 78),Z864,Z864⟩,⟨(R u99 Z1803 99),(R Z5565 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u84 Z2696 84),Z6288,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3862,(R Z7393 u108 108),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R Z7419 u108 108),(R u1 Z10 1)⟩,⟨(R u84 Z891 84),(R (R Z4978 u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R Z5574 u56 56) u120 120),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u54 Z2723 54),Z6308,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z271,Z4369,(R (R (R Z7648 u28 28) u92 92) u108 108),Z271⟩,⟨Z1088,(R Z5256 u100 100),Z1088,Z1088⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5679 u100 100) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3071,(R (R Z6534 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R (R u74 Z487 74) u78 78),(R (R Z4720 u117 117) u127 127),Z7817,(R (R u74 Z487 74) u78 78)⟩,⟨(R u121 Z1280 121),Z5365,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z5796,Z2255,Z2255⟩,⟨Z3424,Z6823,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4862,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z5476,Z1585,Z1585⟩,⟨(R (R Z2478 u46 46) u64 64),Z5988,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3619,(R Z7033 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z4060 u78 78),(R Z7475 u108 108),Z35⟩,⟨(R Z940 u20 20),(R Z5013 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z5603,Z1879,Z1879⟩,⟨(R Z2848 u56 56),Z6368,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4417 u127 127),(R (R Z7696 u28 28) u92 92),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5294 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),Z6584,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z529,(R (R Z4781 u56 56) u120 120),Z529,Z529⟩,⟨Z1384,(R (R Z5400 u56 56) u120 120),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z5821,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z6855,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),Z4883,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1635,(R Z5498 u127 127),Z1635,Z1635⟩,⟨(R u57 Z2509 57),Z6040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,(R (R Z7248 u28 28) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4237 u117 117),(R (R Z7529 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R u84 Z1003 84),(R (R Z5046 u78 78) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u54 Z1927 54),Z5632,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2954 121),Z6428,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4548,(R (R Z7743 u28 28) u92 92),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5322,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z5746 u127 127),Z2136,Z2136⟩,⟨Z3318,(R Z6674 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z573 74),(R Z4801 u100 100),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1496,Z5423,Z1496,Z1496⟩,⟨Z2402,(R (R Z5844 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3521,Z6926,Z3521,Z3521⟩⟩,⟨⟨Z783,(R Z4935 u78 78),Z783,Z783⟩,⟨(R u65 Z1692 65),Z5519,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6100,Z2596,Z2596⟩,⟨Z3756,Z7302,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,(R Z4311 u127 127),(R (R Z7594 u28 28) u92 92),Z194⟩,⟨Z1047,(R Z5221 u127 127),Z1047,Z1047⟩,⟨(R Z1974 u118 118),(R Z5657 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3019 57),(R Z6480 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4648 u127 127),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1225 84),Z5344,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 Z2230 99),(R (R Z5771 u56 56) u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3355,(R (R Z6754 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z641,Z4833,Z641,Z641⟩,⟨Z1558,(R (R Z5440 u56 56) u120 120),Z1558,Z1558⟩,⟨Z2434,(R Z5868 u127 127),Z2434,Z2434⟩,⟨Z3579,(R (R Z6992 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4954 u78 78) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z5550 u127 127),Z1746,Z1746⟩,⟨(R u99 Z2655 99),Z6240,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3823,(R (R Z7360 u28 28) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R (R Z7444 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z897,(R Z4984 u78 78),Z897,Z897⟩,⟨Z1830,(R Z5582 u117 117),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6328,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4389,Z7654,(R Z295 u78 78)⟩,⟨Z1108,(R Z5264 u117 117),Z1108,Z1108⟩,⟨Z2032,(R (R Z5689 u100 100) u117 117),Z2032,Z2032⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6548 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R Z4732 u127 127),(R Z7837 u108 108),(R (R u74 Z491 74) u78 78)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5372 u127 127),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2259,(R (R Z5804 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3430,Z6838,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R Z4867 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1601 u127 127),(R Z5480 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2488,Z5998,Z2488,Z2488⟩,⟨Z3656,Z7186,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4076 u78 78) u100 100),(R Z7483 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z5027 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,Z5609,Z1893,Z1893⟩,⟨(R (R Z2876 u120 120) u127 127),Z6384,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4444,Z7720,(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z5715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z6596,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z541 u67 67),(R Z4787 u100 100),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1390 u92 92),(R Z5407 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2342,(R Z5828 u117 117),Z2342,Z2342⟩,⟨Z3471,(R Z6870 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z761,Z4887,Z761,Z761⟩,⟨Z1652,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1652,Z1652⟩,⟨(R u121 Z2542 121),Z6052,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,(R (R Z7255 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4244 u56 56) u120 120),Z7540,Z141⟩,⟨(R u84 Z1012 84),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u54 Z1934 54),Z5638,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2958 121),(R Z6436 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4588 u127 127),(R (R Z7747 u28 28) u92 92),(R u71 Z361 71)⟩,⟨Z1182,Z5327,Z1182,Z1182⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z5751 u56 56) u120 120) u127 127),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3322,(R Z6692 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4808,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u126 Z1530 126),(R Z5427 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2407,Z2407⟩,⟨Z3546,(R (R Z6949 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z801,(R (R Z4940 u78 78) u100 100),Z801,Z801⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2610,Z6184,Z2610,Z2610⟩,⟨Z3760,Z7327,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4320,Z7599,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5231 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5663 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),Z6492,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4668,Z7775,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5350,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z5778 u127 127),Z2243,Z2243⟩,⟨Z3373,Z6765,Z3373,Z3373⟩⟩,⟨⟨(R Z649 u78 78),(R Z4838 u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1566,(R Z5448 u100 100),Z1566,Z1566⟩,⟨Z2449,Z5954,Z2449,Z2449⟩,⟨Z3594,(R (R Z7000 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5557,Z1758,Z1758⟩,⟨Z2661,(R (R Z6256 u28 28) u92 92),Z2661,Z2661⟩,⟨Z3840,Z7367,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u78 78),(R (R Z7451 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z4989 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,(R Z5586 u127 127),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6342,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4405 u117 117),(R Z7682 u108 108),(R u7 Z303 7)⟩,⟨Z1119,Z5268,Z1119,Z1119⟩,⟨Z2052,(R Z5693 u100 100),Z2052,Z2052⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R (R Z6556 u28 28) u92 92) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z514,(R Z4744 u78 78),(R Z7845 u108 108),Z514⟩,⟨(R Z1336 u92 92),Z5380,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2264,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2264,Z2264⟩,⟨Z3443,(R (R Z6843 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),(R Z4872 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1605 u127 127),(R (R Z5485 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2500,Z6012,Z2500,Z2500⟩,⟨Z3668,Z7209,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z4111 u56 56) u78 78) u120 120),(R (R Z7502 u28 28) u92 92),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z952 84),(R Z5036 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1899,(R Z5616 u127 127),Z1899,Z1899⟩,⟨(R u57 Z2946 57),Z6400,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4461,(R (R Z7733 u28 28) u92 92),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1149 7),(R Z5308 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5732,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6622,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z546,Z4791,Z546,Z546⟩,⟨Z1447,(R (R Z5415 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2347,(R (R Z5835 u56 56) u120 120),Z2347,Z2347⟩,⟨Z3491,Z6875,Z3491,Z3491⟩⟩,⟨⟨Z773,(R (R Z4895 u56 56) u120 120),Z773,Z773⟩,⟨Z1656,(R Z5508 u127 127),Z1656,Z1656⟩,⟨Z2560,(R (R Z6064 u28 28) u92 92),Z2560,Z2560⟩,⟨Z3732,(R Z7279 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z163,Z4260,Z7572,Z163⟩,⟨(R u84 Z1019 84),Z5197,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1954,(R (R Z5644 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z6448,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4624,(R (R Z7757 u28 28) u92 92),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),Z5332,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u108 108),(R (R Z5758 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3328,Z6702,Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z4812 u127 127),Z609,Z609⟩,⟨(R u126 Z1541 126),Z5432,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,(R Z5858 u117 117),Z2418,Z2418⟩,⟨Z3563,Z6965,Z3563,Z3563⟩⟩,⟨⟨(R Z805 u78 78),(R Z4945 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1723,Z5534,Z1723,Z1723⟩,⟨Z2620,(R (R Z6196 u28 28) u92 92),Z2620,Z2620⟩,⟨Z3776,Z7338,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R Z7627 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5244 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6502,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4684 u56 56) u120 120),Z7788,(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z5354 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2247,(R (R Z5786 u56 56) u120 120),Z2247,Z2247⟩,⟨Z3380,Z6774,Z3380,Z3380⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4843 u100 100),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1574,Z5456,Z1574,Z1574⟩,⟨(R Z2453 u127 127),Z5972,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3609,Z7010,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4967 u78 78) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R Z5562 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2674,Z6276,Z2674,Z2674⟩,⟨Z3859,(R Z7388 u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R Z7457 u108 108),(R u65 Z31 65)⟩,⟨Z909,(R (R (R Z5001 u78 78) u100 100) u127 127),Z909,Z909⟩,⟨Z1838,(R (R Z5594 u100 100) u117 117),Z1838,Z1838⟩,⟨Z2837,Z6356,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4412 u56 56) u120 120),(R (R Z7692 u28 28) u92 92),(R u7 Z316 7)⟩,⟨(R Z1127 u118 118),(R Z5281 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2058,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z2058,Z2058⟩,⟨(R u126 Z3195 126),(R (R Z6566 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z522,(R Z4749 u78 78),Z522,Z522⟩,⟨Z1361,(R (R Z5394 u56 56) u120 120),Z1361,Z1361⟩,⟨Z2310,(R Z5816 u127 127),Z2310,Z2310⟩,⟨Z3451,(R (R Z6847 u28 28) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),Z4877,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z6022,Z2504,Z2504⟩,⟨Z3691,Z7232,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4120 u78 78) u127 127),Z7520,(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R Z5040 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1921 u117 117),Z5626,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4472 u100 100),(R (R Z7738 u28 28) u92 92),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5313,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),(R Z5739 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),(R Z6660 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z564,Z4797,Z564,Z564⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5419 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R (R Z5840 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩,⟨⟨Z778,(R (R (R Z4902 u56 56) u120 120) u127 127),Z778,Z778⟩,⟨(R u1 Z1666 1),Z5514,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2579 54),Z6084,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3739,(R Z7287 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4291,(R (R Z7589 u28 28) u92 92),(R u84 Z179 84)⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨Z1965,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6460,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4639 u56 56) u120 120),(R (R Z7761 u28 28) u92 92),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),(R Z5339 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2210 u35 35),(R Z5767 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3341,Z6725,Z3341,Z3341⟩⟩,⟨⟨Z621,Z4824,Z621,Z621⟩,⟨Z1554,Z5436,Z1554,Z1554⟩,⟨Z2427,(R Z5862 u127 127),Z2427,Z2427⟩,⟨Z3570,Z6980,Z3570,Z3570⟩⟩,⟨⟨(R Z810 u78 78),(R Z4950 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1734,(R (R Z5539 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u99 Z2645 99),(R Z6220 u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3806,(R (R Z7353 u28 28) u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4360 u56 56) u120 120),Z7641,Z267⟩,⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5673 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z6520 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z480 74),(R (R (R Z4709 u56 56) u117 117) u120 120),Z7796,(R u74 Z480 74)⟩,⟨(R u121 Z1274 121),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2251,(R Z5792 u117 117),Z2251,Z2251⟩,⟨Z3386,(R Z6789 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R Z4848 u100 100) u127 127),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1580,(R Z5463 u127 127),Z1580,Z1580⟩,⟨Z2463,Z5980,Z2463,Z2463⟩,⟨Z3614,(R Z7027 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z882,(R Z4972 u78 78),Z882,Z882⟩,⟨(R u99 Z1805 99),(R Z5568 u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u84 Z2701 84),Z6292,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3863,(R Z7394 u108 108),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36070 ok36070)
