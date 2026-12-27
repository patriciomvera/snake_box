import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s33896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 8191264204709729747014) (lf 57349)) (node (lf 15101075609) (lf 1117015861950873696) (lf 15101075609) (lf 15101075609)) (node (lf 105015911309487) (lf 8412697182392592056374) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024035) (lf 1103492970520854566) (lf 6913024035) (lf 6913024035))) (node (node (lf 1188963496839159814) (lf 774702707851493400) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637815461) (lf 918817892639277080) (lf 15637815461) (lf 15637815461)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 6494019600652427411464) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940553) (lf 1008905281637974068) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 7822284272944942678060) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1008926169741606998) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 8191291194421656813580) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 112159246434380) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322647) (lf 8412634130898297126964) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248956272664) (lf 1103496267042521096) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3293455) (lf 8781650062872800903194) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 126451354222603) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 864793388808405050) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 1103486374122078256) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 83571944325144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 1026904284635775000) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15638077637) (lf 954875276960628812) (lf 15638077637) (lf 15638077637)) (node (lf 925773) (lf 7674512144379207122956) (lf 925773) (lf 925773))) (node (node (lf 14161207443) (lf 981884780365135883) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 8043735273822407524396) (lf 11879686289) (lf 11879686289)) (node (lf 12396716473473078771728) (lf 126452293746774) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9445854497302812360888) (lf 7674755343157132083220) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 116557561380948) (lf 14698373275) (lf 14698373275)) (node (lf 12953526453) (lf 8412697181293080428596) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867162) (lf 1103509461450686476) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 8043555118842196099096) (lf 15369281669) (lf 15369281669)) (node (lf 6644359235) (lf 1026922976333447226) (lf 6644359235) (lf 6644359235)) (node (lf 108203214782563847118798886) (lf 1103489673596534846) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385055) (lf 954857684640038923) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 1026904285441196056) (lf 3288703013) (lf 3288703013)) (node (lf 14698520779) (lf 8412724216084984234060) (lf 14698520779) (lf 14698520779)) (node (lf 7584211049) (lf 7453178237092054122508) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268876933) (lf 954865384644313146) (lf 10268876933) (lf 10268876933)) (node (lf 12550824099) (lf 981879284283686956) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 119855224062042) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 7305766419586253045782) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832279693) (lf 119852807929867) (lf 14832279693) (lf 14832279693)) (node (lf 105016045559979) (lf 7822257256844736544822) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 1103473178237517846) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 7010555475006696325162) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 819738703521300504) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565911115702276) (lf 102263038017594) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 8781695141208057757862) (lf 1103509465611436106) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695903) (lf 94567329038380) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 6863008545114027376684) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 981901274516242516) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 8560054939110678544396) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279781031942) (lf 954868683179196480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 7084369478396991160372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376054807) (lf 1117018060370149476) (lf 6376054807) (lf 6376054807)) (node (lf 3178761) (lf 7453250302382673575962) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 1008926169741606923) (lf 12819095703) (lf 12819095703)) (node (lf 1548461) (lf 8412634131997808754742) (lf 1548461) (lf 1548461)) (node (lf 123160269275294) (lf 1103478676735262756) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506491) (lf 999907981276201030) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 8781695136252470034526) (lf 548869)) (node (lf 2617548835) (lf 123154631475296) (lf 2617548835) (lf 2617548835)) (node (lf 864796144299327646) (lf 1008906380545622070) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789603) (lf 1103512761730449446) (lf 15369789603) (lf 15369789603))) (node (node (lf 1138699) (lf 837753102903230488) (lf 1138699) (lf 1138699)) (node (lf 12416589961) (lf 918817894384107544) (lf 12416589961) (lf 12416589961)) (node (lf 12027736550504854511622) (lf 1008911877164236864) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1908965) (lf 8560181037701221892104) (lf 1908965) (lf 1908965))) (node (node (lf 1204243) (lf 1035926877187244043) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 8412580083304722071596) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 1117012562409111638) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 7010438369321756573716) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393353) (lf 1008918473160097803) (lf 12416393353) (lf 12416393353)) (node (lf 9076626847213796245654) (lf 8265096207105371308084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1103463281961631756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 828755800930730020) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 136348502524016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115557171377) (lf 864793390553235514) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099005867797004484) (lf 1103496269726875696) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 11610988677) (lf 83572212875288) (lf 11610988677) (lf 11610988677)) (node (lf 11611234467) (lf 83571340132376) (lf 11611234467) (lf 11611234467)) (node (lf 127557309087940) (lf 954875279644983372) (lf 127557309087940) (lf 127557309087940)) (node (lf 630829) (lf 6272568601973985820684) (lf 630829) (lf 630829))) (node (node (lf 1220629) (lf 1026920777309929483) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 954857686519414828) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 8412724223781565628506) (lf 15101206735) (lf 15101206735)) (node (lf 2105589) (lf 828753600967917590) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539877081226) (lf 1008922874092453972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136901614280857) (lf 8486511179185817124916) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101305051) (lf 1103473178103300116) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 936849888703545382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 9150359763266782461976) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 981886980865081402) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 1103509464806129726) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 94567328825388) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 9150620972045170425880) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913457) (lf 8781343810401557757964) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235077) (lf 981886979388424203) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 8486511174787770613804) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1026943868799320160) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 8781541974282720559126) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 125353386082390) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 8486340043499488362550) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909938767) (lf 1103489670912180246) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 936849888971980842) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 837753099346460696) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289283) (lf 8265096213702441074752) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 1103512764549021776) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140957193) (lf 94566456066059) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 819749695953223724) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769868) (lf 1008922872280514644) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 8191147079233580695564) (lf 2023635) (lf 2023635))) (node (node (lf 711652314142883974) (lf 981890277923356683) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437512784544503578646) (lf 8486322028001467220020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510272597) (lf 136347898544240) (lf 6510272597) (lf 6510272597)) (node (lf 3293449) (lf 7674638252865355120666) (lf 3293449) (lf 3293449))) (node (node (lf 1581215) (lf 1035947767908483083) (lf 1581215) (lf 1581215)) (node (lf 35738356211759) (lf 8265096208204882935862) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556818512) (lf 1103490771363348516) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309887) (lf 999913478834339920) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 125351842578443) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 1026920779055136822) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 1103489672254357546) (lf 1859779) (lf 1859779))) (node (node (lf 614411) (lf 83571944112152) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 8265096191712208519192) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503843527) (lf 9150611986836148224064) (lf 15503843527) (lf 15503843527)) (node (lf 16040681643) (lf 6124985642184786214924) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812127763) (lf 837769590141796363) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678124) (lf 918828887755554860) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040714443) (lf 1117015860944044118) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404224882845061103626) (lf 1035940071326973963) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416639157) (lf 9150539922645040398388) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 1103475376589717516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 8560054952304818077732) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 8456634379) (lf 15369281699) (lf 15369281699)) (node (lf 17248559289) (lf 8412634134196832010298) (lf 17248559289) (lf 17248559289)) (node (lf 1099005867796758692) (lf 134702926594110) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7527046280383705464964) (lf 819749699509993516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550758563) (lf 981868289167409176) (lf 12550758563) (lf 12550758563)) (node (lf 127557309087880) (lf 1035940071327055948) (lf 127557309087880) (lf 127557309087880)) (node (lf 69826572574767) (lf 8781325796003048243212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840614172431630340) (lf 100064618741814) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959873587) (lf 1026915279752052780) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1008926171754922074) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007229) (lf 8191120063133374562326) (lf 2007229) (lf 2007229))) (node (node (lf 1810587) (lf 1035944469373550603) (lf 1810587) (lf 1810587)) (node (lf 9150449853405433594008) (lf 8486529193584326639668) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101305045) (lf 1103486372243030036) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 7305766428382346068006) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9150395792063801491480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 8486529196882861523002) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 1103512763743715396) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 1008900880973791243) (lf 1695889) (lf 1695889)) (node (lf 846773498580123812) (lf 6715425585324827770924) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388921869) (lf 112158642667596) (lf 44535388921869) (lf 44535388921869)) (node (lf 7583965233) (lf 828753600296828940) (lf 7583965233) (lf 7583965233))) (node (node (lf 14295670933) (lf 1026922976333217803) (lf 14295670933) (lf 14295670933)) (node (lf 101716973740181) (lf 1026915280557473836) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 1117015860944175200) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 8781695096670051434518) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 126450683002891) (lf 6375858207) (lf 6375858207)) (node (lf 12685107381) (lf 864791189785149494) (lf 12685107381) (lf 12685107381)) (node (lf 105784551419033653416149022) (lf 1103509462121775126) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 1071957878195994672) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 7822284261949826400280) (lf 12416589991) (lf 12416589991)) (node (lf 13758931077) (lf 9150539929242110165056) (lf 13758931077) (lf 13758931077)) (node (lf 1621357445551800420) (lf 5460866824533992112136) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5435957257) (lf 918833285130780683) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 819749698637578284) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 1026937270790029396) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7453340366678639755276) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1026926274868150283) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 8264979113515059462196) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510272537) (lf 1103472077786349576) (lf 6510272537) (lf 6510272537)) (node (lf 3244301) (lf 999900282681540634) (lf 3244301) (lf 3244301))) (node (node (lf 1253521) (lf 119855223881739) (lf 1253521) (lf 1253521)) (node (lf 69823216705591) (lf 9150539923744552026166) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821471) (lf 1103509463061299236) (lf 17248821471) (lf 17248821471)) (node (lf 3440961) (lf 1071984267011932264) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1117018061242564708) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421881) (lf 1116992771199991862) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806309) (lf 1103503965905731626) (lf 6778806309) (lf 6778806309))) (node (node (lf 1663115) (lf 1026904286984699928) (lf 1663115) (lf 1663115)) (node (lf 1044936280432230536) (lf 9150539907251877609496) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13356277897) (lf 1035933475868033088) (lf 13356277897) (lf 13356277897)) (node (lf 15973564586) (lf 7010429357724455305228) (lf 15973564586) (lf 15973564586))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 8486421102795223040044) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1117018059967332438) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7674701299961603538964) (lf 2039929) (lf 2039929))) (node (node (lf 12550660251) (lf 1117004866834595916) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184567) (lf 98963563397172) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 1103489670241091596) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 936849888569327652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 7084324427007554584600) (lf 11611185285) (lf 11611185285)) (node (lf 4765294659) (lf 8265096210403906191418) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 134704134553680) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647185) (lf 918828891043889196) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 1008889886931681304) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 8265123241897275113548) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 6493947545257412608012) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108257235091) (lf 100064618856502) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 94566456410156) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1035947768579670106) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 891813891356016662) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1548437) (lf 1117009265149542484) (lf 1548437) (lf 1548437)) (node (lf 1414164371814629402) (lf 1035926877858742324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810645) (lf 1103496267847827476) (lf 1810645) (lf 1810645)) (node (lf 3195179) (lf 8191246172719034187814) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 819738700836945944) (lf 11745419427) (lf 11745419427)) (node (lf 55531042086981) (lf 1035930176393625658) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1103509465343000646) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 1035922479140667403) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 8264952087519248678956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5167947789) (lf 1035944469373567060) (lf 5167947789) (lf 5167947789)) (node (lf 811059) (lf 7010528436916257636364) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 102263910432826) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 9150620983040286703660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 9150621013826612281444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935))) (node (node (lf 1826975) (lf 136348770959446) (lf 1826975) (lf 1826975)) (node (lf 12953559213) (lf 864791191529979958) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373646) (lf 1103503964831989786) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424567) (lf 891817192172601406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 3473791) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 864774698855563288) (lf 15637880999) (lf 15637880999)) (node (lf 125908377247941) (lf 1026926274868330560) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 828744803935240200) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456909) (lf 98965106901044) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 8264979109117012951084) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 9150621005030519259220) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 8781541968785162420236) (lf 2007253) (lf 2007253))) (node (node (lf 1677893641) (lf 1116998269764829248) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841255) (lf 8265006135112823734324) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120868889) (lf 1103486371437723656) (lf 8120868889) (lf 8120868889)) (node (lf 3162383) (lf 7674755346455666966554) (lf 3162383) (lf 3162383))) (node (node (lf 1843345) (lf 1035951068658057312) (lf 1843345) (lf 1843345)) (node (lf 106115691405487) (lf 100063075024950) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 134702523793446) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 8781541996272953114686) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 8560289158177139441734) (lf 90117)) (node (lf 15101075601) (lf 1117015862219309152) (lf 15101075601) (lf 15101075601)) (node (lf 105015911309471) (lf 981884781841825846) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 1103496269055787046) (lf 15504023779) (lf 15504023779))) (node (node (lf 1122437) (lf 774702708119928856) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 8043699234030272217112) (lf 12416491657) (lf 12416491657)) (node (lf 12027664488512300269574) (lf 8412697187890150195264) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908967) (lf 855785093397463048) (lf 1908967) (lf 1908967))) (node (node (lf 1450129) (lf 1026919680147488820) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 864785692227010604) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1026940568519524438) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 8560289126291302236172) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462601) (lf 112155958018059) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 918833287546896436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956256280) (lf 1103503963624030216) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3326223) (lf 6272640672762163413028) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 1117019159478976523) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575601) (lf 8265006138411358617658) (lf 12953575601) (lf 12953575601)) (node (lf 13134550210374361710628) (lf 1103489672657010736) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 11611021453) (lf 1116976279532273688) (lf 11611021453) (lf 11611021453)) (node (lf 10994520702000933650442) (lf 1035911484024733720) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027366537) (lf 8043735291414593568844) (lf 14027366537) (lf 14027366537)) (node (lf 925741) (lf 8191020978444014092300) (lf 925741) (lf 925741))) (node (node (lf 12013756563) (lf 1008906381149601846) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 8265096202707324796972) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473473078755344) (lf 136347495825494) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1153058410315284664) (lf 6272586621870053474326) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194820755) (lf 981901273039798283) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288703129) (lf 981883682330198068) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920078253801626) (lf 1103512759985618956) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293467) (lf 882806693175001126) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 8264916047727113371672) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277955) (lf 102262098280506) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 1103490773108179006) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647199) (lf 954857688331354156) (lf 647199) (lf 647199)) (node (lf 3020201997) (lf 9150611964845915668504) (lf 3020201997) (lf 3020201997)) (node (lf 13893198019) (lf 1008918474234003532) (lf 13893198019) (lf 13893198019)) (node (lf 7584211025) (lf 7674539165976971395084) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147957909) (lf 954865381221548043) (lf 12147957909) (lf 12147957909)) (node (lf 12550824083) (lf 9150566939844758159404) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1117012562812010586) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 7674701301061115166742) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282450497676) (lf 123154362794070) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911211163) (lf 837769592020877366) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 1103478675795738646) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 7305703380186586021930) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 7084387477402337886232) (lf 15503646887) (lf 15503646887)) (node (lf 13758931139) (lf 1116994970625966138) (lf 13758931139) (lf 13758931139)) (node (lf 9076843046387410583718) (lf 1103512764146368586) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 1116987274648551468) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 7084369473998944649260) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 9150566961834990714964) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 8781415867995595816972) (lf 2007251) (lf 2007251))) (node (node (lf 100615582834835) (lf 954868679756480523) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 7822239241346715402292) (lf 1499191) (lf 1499191)) (node (lf 5839052823) (lf 1117019159479058534) (lf 5839052823) (lf 5839052823)) (node (lf 3211529) (lf 7674611231267590848538) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 1008926172627337306) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 918834387058524214) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 134702523777060) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 1044943977549987910) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 1035953267681312868) (lf 2885984291) (lf 2885984291)) (node (lf 864796144299262110) (lf 8486529194683838267446) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892579) (lf 1103478677137915946) (lf 1892579) (lf 1892579))) (node (node (lf 106507) (lf 918817895927611416) (lf 106507) (lf 106507)) (node (lf 15637881009) (lf 9150503878454858579992) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821735768159698950) (lf 1008911878103760960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040041) (lf 5534689831825006821388) (lf 2040041) (lf 2040041))) (node (node (lf 1543675923) (lf 98965107114036) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 864785693971841068) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 1026943867054456918) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 7305586274501646270484) (lf 8523800631) (lf 8523800631))) (node (node (lf 828746454143238280) (lf 1026932874287022156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 8412670159695316156468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 1103464381473275916) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277077) (lf 7010528450110397169700) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 136347495825419) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559217) (lf 9150449853951027707962) (lf 12953559217) (lf 12953559217)) (node (lf 1099005867797004452) (lf 1103503966308384816) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 13758472325) (lf 810742494416699403) (lf 13758472325) (lf 13758472325)) (node (lf 12550774955) (lf 8265123213309972791320) (lf 12550774955) (lf 12550774955)) (node (lf 114362498449544) (lf 981896874993303628) (lf 114362498449544) (lf 114362498449544)) (node (lf 1957999) (lf 7010438364923710062604) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 1026920779927552054) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 9150539918246993887276) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 8486511200076538052698) (lf 15101206733) (lf 15101206733)) (node (lf 2105565) (lf 7305658333195195957270) (lf 2105565) (lf 2105565))) (node (node (lf 1269909) (lf 1026937272333533268) (lf 1269909) (lf 1269909)) (node (lf 12953526425) (lf 1008905280094470196) (lf 12953526425) (lf 12953526425)) (node (lf 14832853205) (lf 1103475377126588436) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 999900283486847014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137507) (lf 7527082313574408159256) (lf 56628540137507) (lf 56628540137507)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 1103490773510832196) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 981879282806915083) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1116976278525575192) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1035940071998275660) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 6272631652368769122316) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136316053) (lf 981886982677020730) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347856932) (lf 1008900882047959084) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933397) (lf 1035951067114553440) (lf 5704933397) (lf 5704933397)) (node (lf 3195139) (lf 8560226081394077073430) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 125351037157387) (lf 6375596059) (lf 6375596059)) (node (lf 846779546229620890) (lf 837769593765707830) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364451415) (lf 1103490770423824406) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326257) (lf 999900283755282474) (lf 3326257) (lf 3326257)))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 8412553050711841521688) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182403) (lf 8412670166292385923136) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1103509466953613406) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 819754091852234763) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 8043600165833586163756) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 9150593983432754987092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 909828289194442764) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 1008911878707740736) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512780695877238806) (lf 819754095744565300) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120885333) (lf 1103458883646619656) (lf 8120885333) (lf 8120885333)) (node (lf 3326217) (lf 8191147086930162090010) (lf 3326217) (lf 3326217))) (node (node (lf 1843359) (lf 119854284357643) (lf 1843359) (lf 1843359)) (node (lf 69823350956087) (lf 8412670160794827784246) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 1103492970386636836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 1044949475108126800) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 125353654616164) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 1035927977370370102) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859747) (lf 1103490771766001706) (lf 1859747) (lf 1859747))) (node (node (lf 1155211) (lf 981868287690473479) (lf 1155211) (lf 1155211)) (node (lf 1044936280432230564) (lf 8412670144302153367576) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035941177349128326) (lf 1026926276613275712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15235375275) (lf 6272559594774731063308) (lf 15235375275) (lf 15235375275))) (node (node (lf 5570224147) (lf 864791188308672523) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 8043699245025388494892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 123153758814294) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 7010510426915794632724) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368998033136959498) (lf 112159246647372) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107974297) (lf 954862085505450036) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610379350219) (lf 1103478675124649996) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 8781415881189735350308) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 136348502573176) (lf 99517413499043) (lf 99517413499043)) (node (lf 17248559281) (lf 918836586081779770) (lf 17248559281) (lf 17248559281)) (node (lf 1892455) (lf 134703329247300) (lf 1892455) (lf 1892455))) (node (node (lf 139275) (lf 837764092583575563) (lf 139275) (lf 139275)) (node (lf 6862972516324592599178) (lf 981868290106933272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127557309071496) (lf 112157702930508) (lf 127557309071496) (lf 127557309071496)) (node (lf 69826438291503) (lf 6051225687487578062860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981059645083369476) (lf 100063074762763) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 1035922479141011500) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1026940569324912730) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 7674638250666331865110) (lf 1810621) (lf 1810621))) (node (node (lf 10403094669) (lf 116557293158484) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 1026919678603984948) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 1103489670777962516) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 7674701309857208188966) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 6863008534118911098904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235375299) (lf 1026922977138868282) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 1103492972668338246) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 1008900883859898412) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 7527082324569524437036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 1117004866230616140) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 8191102043237306908684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 1035930175722176523) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 9150611975841031946284) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 123153758945376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293443) (lf 6272631660065350516762) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 9060614230) (lf 1302683) (lf 1302683)) (node (lf 12685107373) (lf 8265006136212335362102) (lf 12685107373) (lf 12685107373)) (node (lf 105785658223678075989245982) (lf 1103512760656707606) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522869) (lf 7453340386469849055280) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 864774697110732824) (lf 11879637129) (lf 11879637129)) (node (lf 15369674949) (lf 954868682575216704) (lf 15369674949) (lf 15369674949)) (node (lf 1621361843598311524) (lf 6272523563778688778248) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5436219409) (lf 918833289358835764) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 7084387488397454164012) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 8191210129628363997196) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 13745439023113) (lf 1035933474257109003) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 8412553066105004310580) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120885273) (lf 1103473177297993736) (lf 8120885273) (lf 8120885273)) (node (lf 3260685) (lf 1071957876719599642) (lf 3260685) (lf 3260685))) (node (node (lf 1581209) (lf 119856096591962) (lf 1581209) (lf 1581209)) (node (lf 96111964126363120197550110) (lf 954863185017077814) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305041) (lf 1103512761596231716) (lf 15101305041) (lf 15101305041)) (node (lf 3522881) (lf 7674737351848366751806) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 125353386295396) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421873) (lf 100064014762038) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 1103509463463952426) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 1026904284635267083) (lf 1155085) (lf 1155085)) (node (lf 1044936280432214152) (lf 954846692342661144) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15638077639) (lf 1116998268758130752) (lf 15638077639) (lf 15638077639)) (node (lf 15168258218) (lf 7231790286609372577804) (lf 15168258218) (lf 15168258218))) (node (node (lf 14161191059) (lf 954863182198259723) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 918828889500385324) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 125352782102614) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161192) (lf 8191210134026410508308) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698143899) (lf 1117004865827602443) (lf 14698143899) (lf 14698143899)) (node (lf 12416639129) (lf 1116991671688151092) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 1103490769752735756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 6494019617145101828134) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 7527046284777389129752) (lf 15369347237) (lf 15369347237)) (node (lf 5033730115) (lf 954865383100809274) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 134705074077790) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253963) (lf 918828887084204043) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 9150593950447406153752) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 8412697194487219961932) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 828747003226963980) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147925139) (lf 100064014286859) (lf 12147925139) (lf 12147925139)) (node (lf 12550856883) (lf 8265123224305089069100) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 9150621008329054142554) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640382) (lf 936849887629803542) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1810581) (lf 116557293273172) (lf 1810581) (lf 1810581)) (node (lf 1414164371814563866) (lf 9150620987438333214772) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1810637) (lf 1103503964429336596) (lf 1810637) (lf 1810637)) (node (lf 3244331) (lf 8560289140584953397286) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 8043600154838469885976) (lf 12282290339) (lf 12282290339)) (node (lf 11953868503918561476612) (lf 9150620990736868098106) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805189808295) (lf 1103512763877933126) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 94565516541959) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 8412526040109193527340) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 116555749441620) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 7305676342096147333132) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 102263037575179) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 1116987273641852972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 1035953267077333092) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3416479) (lf 828753601236353050) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 9060728918) (lf 10671579287) (lf 10671579287)) (node (lf 1581245) (lf 9150449851752004452406) (lf 1581245) (lf 1581245)) (node (lf 1008928926708908190) (lf 1103509462390210586) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 936853188446388286) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 9150449835259330035736) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289221) (lf 105560633163840) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257893) (lf 7010438362724686807048) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940557) (lf 98961818288139) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 8412553061706957799468) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 1117009263874408532) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 8191264172823892541452) (lf 2007221) (lf 2007221))) (node (node (lf 10268893333) (lf 105562176995392) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841239) (lf 8412580087702768582708) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967193) (lf 1103489669972656136) (lf 8120967193) (lf 8120967193)) (node (lf 3211535) (lf 8191291202118238208026) (lf 3211535) (lf 3211535))) (node (node (lf 1843393) (lf 1035951066443415563) (lf 1843393) (lf 1843393)) (node (lf 106115691405471) (lf 1116992771199778870) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 1103486373450989606) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 8560226103384309628990) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 8781650087062056714310) (lf 155653)) (node (lf 1008911880251703440) (lf 123154363039840) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 7084410014100092207262) (lf 8412724203990356328502) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876195) (lf 1103503965637296166) (lf 1876195) (lf 1876195))) (node (node (lf 1187977) (lf 810731504870522904) (lf 1187977) (lf 1187977)) (node (lf 15637880997) (lf 8265060162915189489688) (lf 15637880997) (lf 15637880997)) (node (lf 12027736546106338197510) (lf 981890279399964736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 936849886690279432) (lf 16712016101) (lf 16712016101))) (node (node (lf 1712273) (lf 1026919677798285323) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 8043645201829859950636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 1035947767908483158) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 8781650055176219508748) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876937) (lf 112159514869836) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925158) (lf 9150503893848021368884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1103509461182251016) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 29140078338053) (lf 126452293746699) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744817) (lf 8412580091001303466042) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909316706469) (lf 1103490772168654896) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758505101) (lf 1116976279800709144) (lf 13758505101) (lf 13758505101)) (node (lf 102816082665643) (lf 83570400608280) (lf 102816082665643) (lf 102816082665643)) (node (lf 15637979273) (lf 8265096220299510841420) (lf 15637979273) (lf 15637979273)) (node (lf 827469) (lf 8559955859918876213260) (lf 827469) (lf 827469))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 8412670155297269645356) (lf 12953460881) (lf 12953460881)) (node (lf 14027448525) (lf 8456634454) (lf 14027448525) (lf 14027448525)) (node (lf 1121531563521933496) (lf 6272631657866327261206) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073901723) (lf 1008922873824018516) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 981883683269722164) (lf 12416622745) (lf 12416622745)) (node (lf 990912328639266970) (lf 1103464382010146836) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326235) (lf 891813892429758502) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 8412490000317058220056) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713411) (lf 102263037804602) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 1103496270666399806) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647215) (lf 94567060389932) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1026904286380720152) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 8486529206778466173004) (lf 14698537163) (lf 14698537163)) (node (lf 7584210993) (lf 8191048000041778364428) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295441557) (lf 102263641784378) (lf 14295441557) (lf 14295441557)) (node (lf 6863008549520194945170) (lf 981879285223211052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1026943867859796064) (lf 14698569875) (lf 14698569875)) (node (lf 141303889002688) (lf 8191210135125922136086) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1302559) (lf 123151745466379) (lf 1302559) (lf 1302559)) (node (lf 855787295844221098) (lf 8264979114614571089974) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701911) (lf 134702523662358) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 7453277332776530870314) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 7527109335172172431384) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295802051) (lf 918839884616663104) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266164902) (lf 1103503968455868496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574581133446) (lf 1116987273641295883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 7527091331768779194412) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769924) (lf 8412724220483030745172) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007219) (lf 828759097855049740) (lf 2007219) (lf 2007219))) (node (node (lf 100615985504407) (lf 105562176667712) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 819754093999734836) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 126452293828710) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227913) (lf 8191120065332397817882) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 1026940568519524363) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 954863182332723254) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1103486373316771876) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 1071965575314260038) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1035953265466703883) (lf 2886000675) (lf 2886000675)) (node (lf 864796144030826654) (lf 1026920778115612726) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 134702523826218) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 954846692946640920) (lf 221195) (lf 221195)) (node (lf 15637815433) (lf 954846689658306584) (lf 15637815433) (lf 15637815433)) (node (lf 13893165251) (lf 8486529200181396406336) (lf 13893165251) (lf 13893165251)) (node (lf 16040878283) (lf 5682263784414951669772) (lf 16040878283) (lf 16040878283))) (node (node (lf 1812111379) (lf 98963563118603) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 864785694911365164) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198023) (lf 1035951066443415638) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 7674539170375017906196) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1026932871938015243) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8486457135990288580660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 1103472078054785036) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326229) (lf 7305676355290286866468) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 136348770959472) (lf 11611185315) (lf 11611185315)) (node (lf 12953526449) (lf 8043699252721969889338) (lf 12953526449) (lf 12953526449)) (node (lf 9003056068993060733092) (lf 1103509463866605616) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552835717) (lf 819749699241558060) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452195) (lf 8412697165899917639704) (lf 11745452195) (lf 11745452195)) (node (lf 1044949476048404616) (lf 1008918473160179788) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 69826572574823) (lf 7453160222693544607756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801155093) (lf 1035927978913873974) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 981879282807259180) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 1008926170815397978) (lf 14027432081) (lf 14027432081)) (node (lf 2105533) (lf 8560036930209727168534) (lf 2105533) (lf 2105533))) (node (node (lf 1269901) (lf 1026937269984591883) (lf 1269901) (lf 1269901)) (node (lf 16711688377) (lf 9150593965840568942644) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 1103478675661520916) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 1044936279760633894) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 8412526029114077249560) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 1008908578629353530) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1103496271069052996) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302673) (lf 981879286095626284) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 83571340345368) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 9150621000632472748108) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161873) (lf 7010501415318493364236) (lf 7584161873) (lf 7584161873))) (node (node (lf 12147925125) (lf 1008908580172857402) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856916) (lf 9150593961442522431532) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704818709) (lf 9150621011627589025888) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 8781587010278994346006) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 125353654517846) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 9150422830154240180278) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418591) (lf 1103496267982045206) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 7453340383171314171946) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 837753101091291160) (lf 11208532105) (lf 11208532105)) (node (lf 14295867589) (lf 8486457142587358347328) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642343) (lf 1103512765488545886) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 837768490630152203) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 8264961094718503436332) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989720716) (lf 1008922873220038740) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859795) (lf 936849886958714892) (lf 1859795) (lf 1859795))) (node (node (lf 819742003801809030) (lf 1008911876090232843) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015777091763) (lf 819754096684089396) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839167513) (lf 1103463281693196296) (lf 5839167513) (lf 5839167513)) (node (lf 3178765) (lf 909828290133966874) (lf 3178765) (lf 3178765))) (node (node (lf 12953313433) (lf 119856096477274) (lf 12953313433) (lf 12953313433)) (node (lf 69823350956063) (lf 8486457137089800208438) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345490641) (lf 1103496268921569316) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 1071971072872398928) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1117018060974129252) (lf 12013838499) (lf 12013838499)) (node (lf 21475369022) (lf 9150620988537844842550) (lf 21475369022) (lf 21475369022)) (node (lf 1876069) (lf 1103492970789290026) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 981868287690473483) (lf 1269899) (lf 1269899)) (node (lf 1044931881714614408) (lf 8486457120597125791768) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027382981) (lf 1035933474928508992) (lf 14027382981) (lf 14027382981)) (node (lf 15973761226) (lf 6493920523659648335884) (lf 15973761226) (lf 15973761226))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 8265060173910305767468) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714439) (lf 1035953265466703958) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7453250299084138692628) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 112157702848523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 981883680853770292) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 134702523580428) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 7010555471708161441828) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 6641602569237720039448) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545776) (lf 9150503897146556252218) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 134703463465030) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253969) (lf 837764098019508268) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8412724187497681911832) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1117004865827684428) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 6125012663782550487052) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10268876947) (lf 100064887177270) (lf 10268876947) (lf 10268876947)) (node (lf 12550840499) (lf 94565516886060) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 9150612001129799385178) (lf 6107603027) (lf 6107603027)) (node (lf 140753864720572) (lf 8781442895090918227990) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 14832328853) (lf 116555749425163) (lf 14832328853) (lf 14832328853)) (node (lf 34638576050203) (lf 9150611980239078457396) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 1103490770289606676) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 8560145025396877279270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 7084369463003828371480) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8338874188302428700867) (lf 9150611983537613340730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 1103496271203270726) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 1026915279751708683) (lf 1433739) (lf 1433739)) (node (lf 846773498580123788) (lf 810742496698466348) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388872717) (lf 1008922871206690900) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 6494019602851450667020) (lf 974931) (lf 974931))) (node (node (lf 7822230218758660702340) (lf 102263641997370) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 1026915281496997932) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 1117015861346893920) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3318163) (lf 6493992588950267789338) (lf 3318163) (lf 3318163))) (node (node (lf 1302679) (lf 7516897291) (lf 1302679) (lf 1302679)) (node (lf 1548475) (lf 8412580088802280210486) (lf 1548475) (lf 1548475)) (node (lf 123710025195727) (lf 1103478676064174106) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 8781541988576371720240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 15637815463) (lf 8043645190834743672856) (lf 15637815463) (lf 15637815463)) (node (lf 14295801989) (lf 981890277923536960) (lf 14295801989) (lf 14295801989)) (node (lf 1621361844068098150) (lf 828743704423596040) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 9731940489) (lf 954862086109429812) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 7527109346167288709164) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1026937271729553492) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 7453376395475658784780) (lf 2040053) (lf 2040053))) (node (node (lf 1677910037) (lf 105562176880704) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 837768495193604148) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967253) (lf 1103478674856214536) (lf 8120967253) (lf 8120967253)) (node (lf 3293453) (lf 7674701303260138422298) (lf 3293453) (lf 3293453))) (node (node (lf 1843353) (lf 1026943869403299936) (lf 1843353) (lf 1843353)) (node (lf 96114251522628260181950494) (lf 981884780365398070) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17248821457) (lf 1103475378334548006) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 8191246185913173721150) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 125352782102539) (lf 15235113123) (lf 15235113123)) (node (lf 12953575613) (lf 1116992771602710582) (lf 12953575613) (lf 12953575613)) (node (lf 7047258149) (lf 1103512761998884906) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887652990688889487364) (lf 1035911486239457304) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1400875) (lf 981868287690981400) (lf 1400875) (lf 1400875)) (node (lf 14027382921) (lf 105561572900928) (lf 14027382921) (lf 14027382921)) (node (lf 130857051963562) (lf 7305577262904345001996) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403111059) (lf 100064618528822) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 9150503889449974857772) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502292496) (lf 126451354222678) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303956185273) (lf 8560145015501272629268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 112158642372619) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 98964502921268) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1103492968776024076) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 828755801064947750) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 7822194189957278826520) (lf 12148056197) (lf 12148056197)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 134705745166440) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385035) (lf 918828891312324652) (lf 385035) (lf 385035)) (node (lf 3020251173) (lf 1008889887871205400) (lf 3020251173) (lf 3020251173)) (node (lf 13893214411) (lf 981896876469731404) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 7010456379322219577356) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 864793387331960843) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 1035947769519194202) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 999900282413105174) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1548429) (lf 116556688949259) (lf 1548429) (lf 1548429)) (node (lf 1414162721943142426) (lf 1035926878798266420) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1103509461987557396) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 8781650069469870669862) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 819738702581776408) (lf 15503515811) (lf 15503515811)) (node (lf 11953940561512599404548) (lf 1035930177333149754) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266394310) (lf 1103496271471706186) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695879) (lf 94567060602924) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 810742498443296812) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 1117009263874195540) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 7453250294686092181516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517438318590189256710) (lf 918839886160166976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 94566456623148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151175) (lf 1117018059967430756) (lf 5839151175) (lf 5839151175)) (node (lf 3449251) (lf 6494019610548032061466) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 8456421387) (lf 12819095707) (lf 12819095707)) (node (lf 12685058221) (lf 7822338321638029361206) (lf 12685058221) (lf 12685058221)) (node (lf 123160269373598) (lf 1103473179177041956) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391803) (lf 999903583229689918) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589989) (lf 864774699795087384) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311429) (lf 1116998268757917760) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257893) (lf 6272631650169745866760) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187977) (lf 981883680853491723) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 837764096207568940) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 116556689178708) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 8560199054298754662412) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 105561572507659) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 864790092957876276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054145634328) (lf 1103490769484300296) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3244303) (lf 8560226083593100328986) (lf 3244303) (lf 3244303))) (node (node (lf 12953264273) (lf 123154362925152) (lf 12953264273) (lf 12953264273)) (node (lf 106115691372719) (lf 100064014549046) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806339) (lf 1103489671985922086) (lf 6778806339) (lf 6778806339)) (node (lf 3342661) (lf 8781695118660283990078) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8191291228506517274698) (lf 286725)) (node (lf 1335331) (lf 123153758814219) (lf 1335331) (lf 1335331)) (node (lf 864796144299327662) (lf 1008906379606097974) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789635) (lf 1103509463195516966) (lf 15369789635) (lf 15369789635))) (node (node (lf 1253513) (lf 819738704125280280) (lf 1253513) (lf 1253513)) (node (lf 15637717129) (lf 8412634115505134338072) (lf 15637717129) (lf 15637717129)) (node (lf 12027736550504384708614) (lf 8412724209487914467392) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 8560145008904202862600) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027202705) (lf 1026919680415924276) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 119854284357718) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 828744804740546580) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 981896874993221643) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 954862082821095476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 1103512759717183496) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 6494019616045590200356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 136347495825415) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559295) (lf 8486367067296275890234) (lf 17248559295) (lf 17248559295)) (node (lf 128108474179749) (lf 1103492971191943216) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552868493) (lf 83571944439832) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 1116976278525362200) (lf 11745468587) (lf 11745468587)) (node (lf 15638077577) (lf 954875278705459276) (lf 15638077577) (lf 15638077577)) (node (lf 827437) (lf 8781316788803793485836) (lf 827437) (lf 827437))) (node (node (lf 7748434236364146507923) (lf 1026920779659116598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 8486457131592242069548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 136347898544214) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410180968632) (lf 828752501456273430) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120409073868947) (lf 1008922871206674443) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 8412724202890844700724) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 1103472078591655956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 909828290939273254) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 774702706307989528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 8412697184591615311930) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1103503967247908926) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 94563771711499) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 1035911484695953432) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1026932872743518284) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913489) (lf 8559982881516640485388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190661) (lf 102260353220619) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 8412724198492798189612) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 9150612004428334268512) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162371) (lf 8560181045397803286550) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 123154631229526) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 8412553067204515938358) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 1103486372377247766) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244337) (lf 8781442906086034505770) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 7822257240352062128152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543875) (lf 954868679890862144) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 1103509466014089296) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 7822239236948668891180) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 8486511196778003169364) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 7010555458514021908492) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 105558888153099) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 8264961099116549947444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 1117019159881777254) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 828759098794573850) (lf 3260681) (lf 3260681))) (node (node (lf 1302681) (lf 1026940571136852058) (lf 1302681) (lf 1302681)) (node (lf 69823350956091) (lf 8043735279319965663286) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338129) (lf 1103489671851704356) (lf 6510338129) (lf 6510338129)) (node (lf 3277119) (lf 936859785516154954) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 125353386180708) (lf 3422871587) (lf 3422871587)) (node (lf 860289795624386718) (lf 9150611981338590085174) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 1103486373719425066) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 954846689523597323) (lf 352267) (lf 352267)) (node (lf 15637880969) (lf 8043735262827291246616) (lf 15637880969) (lf 15637880969)) (node (lf 15503777987) (lf 1026926275673751616) (lf 15503777987) (lf 15503777987)) (node (lf 16040878251) (lf 6051198665889813790732) (lf 16040878251) (lf 16040878251))) (node (node (lf 5570207763) (lf 98964502642699) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 7822338316140471222316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 123152819290198) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 7010501419716539875348) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 1026932874555457612) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 954862084565925940) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224209946) (lf 1103473177566429196) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 7453250307880231714852) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3211615) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 9060728944) (lf 12148056227) (lf 12148056227)) (node (lf 141300197695665) (lf 8265060181606887161914) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099004218327990436) (lf 1103512762401538096) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 13758734477) (lf 819749693805658123) (lf 13758734477) (lf 13758734477)) (node (lf 12550791339) (lf 8486484142194890063896) (lf 12550791339) (lf 12550791339)) (node (lf 127556637982856) (lf 1026932871938097228) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856897071) (lf 8191029985643268849676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981044251920580612) (lf 1035927976698888203) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3557187619) (lf 1008900880974135340) (lf 3557187619) (lf 3557187619)) (node (lf 15101206673) (lf 9150593986731289870426) (lf 15101206673) (lf 15101206673)) (node (lf 2007261) (lf 6494019608349008805910) (lf 2007261) (lf 2007261))) (node (node (lf 1548443) (lf 1035944471588290644) (lf 1548443) (lf 1548443)) (node (lf 16711622809) (lf 1008905281033994292) (lf 16711622809) (lf 16711622809)) (node (lf 1810651) (lf 134702523645972) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 810731503327019032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235342531) (lf 1008908579568877626) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 1103509465208782916) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 1008900883591462956) (lf 1433745) (lf 1433745)) (node (lf 103915460010125) (lf 1116976278928293912) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448843) (lf 1117004865827897420) (lf 5436448843) (lf 5436448843)) (node (lf 7584161841) (lf 6272640659568023879692) (lf 7584161841) (lf 7584161841))) (node (node (lf 14295408773) (lf 1008908580441292858) (lf 14295408773) (lf 14295408773)) (node (lf 169328347742228) (lf 8486529189186280128556) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531270608053633044) (lf 1035951068054077536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 8781650060673777647638) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 126452897726550) (lf 6375596055) (lf 6375596055)) (node (lf 12953559227) (lf 7822284278442500816950) (lf 12953559227) (lf 12953559227)) (node (lf 105785658228184424664186958) (lf 1103503964563554326) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3391797) (lf 936849889374634032) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 837753102030815256) (lf 15637733541) (lf 15637733541)) (node (lf 15369609413) (lf 954868681635692608) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 1103512766159634536) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473609) (lf 864790088797028363) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 819749697698054188) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7305766414088694906892) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 1026926277217255488) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 7084387492795500675124) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967255) (lf 1103464381204840456) (lf 8120967255) (lf 8120967255)) (node (lf 3195149) (lf 936849887898239002) (lf 3195149) (lf 3195149))) (node (node (lf 15100797081) (lf 119855828156506) (lf 15100797081) (lf 15100797081)) (node (lf 34638576148527) (lf 954863184077553718) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321425) (lf 1103503965503078436) (lf 15101321425) (lf 15101321425)) (node (lf 3408193) (lf 1044957171689521246) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1117018059967332363) (lf 15235063971) (lf 15235063971)) (node (lf 21475369008) (lf 1035927978309894198) (lf 21475369008) (lf 21475369008)) (node (lf 57731139264549) (lf 1103496269324222506) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 1400971) (lf 1400971)) (node (lf 1044936279761125512) (lf 954846691403137048) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15637995717) (lf 9150620994035402981440) (lf 15637995717) (lf 15637995717)) (node (lf 15973761194) (lf 828743704692031500) (lf 15973761194) (lf 15973761194))) (node (node (lf 10403094675) (lf 918834384642424843) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 8412634126500250615852) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040845519) (lf 125351842578518) (lf 16040845519) (lf 16040845519)) (node (lf 136356019617974) (lf 936849887495585812) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10671579283) (lf 112159515082828) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 1008905279020646452) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066955) (lf 1103486371706159116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 855785095276511268) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 6862963498122637312024) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 954865381355978810) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 134703731900490) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385041) (lf 864785690750451723) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 8486511163792654336024) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 112158642454604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332299202606) (lf 6272586616372495335436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516071190675) (lf 1116992772206690358) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 1116987273641639980) (lf 12148170915) (lf 12148170915)) (node (lf 5704933443) (lf 1026940570264436826) (lf 5704933443) (lf 5704933443)) (node (lf 69826438225983) (lf 855785094336987158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220749) (lf 1117009264881107028) (lf 1220749) (lf 1220749)) (node (lf 1414164371814629418) (lf 1026919679543509044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 1103492969312894996) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 8781505954281794551846) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7822239225953552613400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1026922978078392378) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1103503967784779846) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 1026915282369413164) (lf 1695883) (lf 1695883)) (node (lf 846771849111306380) (lf 8043591158634331406380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448781) (lf 1026937269984608340) (lf 5436448781) (lf 5436448781)) (node (lf 974899) (lf 828755799320117260) (lf 974899) (lf 974899))) (node (node (lf 30238650343447) (lf 102262098051083) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 1035922479812231212) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 1035953266137808996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326211) (lf 828752501724708890) (lf 3326211) (lf 3326211))) (node (node (lf 1564831) (lf 136348502523990) (lf 1564831) (lf 1564831)) (node (lf 12953559221) (lf 8486367065097252634678) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195679) (lf 134702523695130) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 8781695110963702595632) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 8412580072309605793816) (lf 12416508041) (lf 12416508041)) (node (lf 15369543813) (lf 1008911876090413120) (lf 15369543813) (lf 15369543813)) (node (lf 1621361844068098148) (lf 7010429355525432049672) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1187981) (lf 954862082686615563) (lf 1187981) (lf 1187981)) (node (lf 16040468655) (lf 8043618180232095678508) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1035944470044786772) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 8191246158425383026700) (lf 2007269) (lf 2007269))) (node (node (lf 1677910025) (lf 105560632983563) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669479) (lf 7822284277342989189172) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510256153) (lf 134702523547656) (lf 6510256153) (lf 6510256153)) (node (lf 3326221) (lf 7674728324857902694426) (lf 3326221) (lf 3326221))) (node (node (lf 1581201) (lf 1026943867054456843) (lf 1581201) (lf 1581201)) (node (lf 106115691405495) (lf 1008906378532274230) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564942032) (lf 1103478676869480486) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 8560181067388035842110) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 126452897808486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389105) (lf 7822284280641524072506) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 134702523875376) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797105876965343236) (lf 1035911484024225803) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90067113590792198824411146) (lf 1008889885857857560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15637995657) (lf 1116998269160849472) (lf 15637995657) (lf 15637995657)) (node (lf 925797) (lf 7453151215494289850380) (lf 925797) (lf 925797))) (node (node (lf 12013723795) (lf 100061329932299) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 954857684774584364) (lf 12953460909) (lf 12953460909)) (node (lf 12396716465226540220432) (lf 1117019159478976598) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1153058410315284712) (lf 8781505944386189901844) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 116557292945492) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 8265123228703135580212) (lf 136901614297241) (lf 136901614297241)) (node (lf 999920078253867210) (lf 1103496267310956556) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 828759099599880230) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 774702704563159064) (lf 15369412773) (lf 15369412773)) (node (lf 5570617411) (lf 954865384040333370) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 134706147819630) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 954857688062918700) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 8486529178191163850776) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 9150566957436944203852) (lf 13758980291) (lf 13758980291)) (node (lf 131407076245678) (lf 7305604284502109274124) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136283283) (lf 918836583665713163) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1117012562409291866) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 1044936278686892054) (lf 17249018081) (lf 17249018081))) (node (node (lf 1810573) (lf 119855827861590) (lf 1810573) (lf 1810573)) (node (lf 11584834533905444192282) (lf 1116991671688364084) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 1103512760522489876) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 828759099868315690) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 9150404799263056248856) (lf 12282355879) (lf 12282355879)) (node (lf 11953940565910645915652) (lf 1116994970223247418) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266394278) (lf 1103503968053215306) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433759) (lf 94565516541963) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 9150395803058917769260) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849541) (lf 116556688965716) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023669) (lf 8191120057635816423436) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 918839882200645643) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 6863008549512073887796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054855) (lf 125352782200932) (lf 6376054855) (lf 6376054855)) (node (lf 3383707) (lf 7010528444612839030810) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 1008926172358901850) (lf 14966579355) (lf 14966579355)) (node (lf 1548469) (lf 8043699250522946633782) (lf 1548469) (lf 1548469)) (node (lf 1008928926708908190) (lf 1103475378200330276) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 1044939579503476798) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188963496369373188) (lf 126452897726475) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879620745) (lf 7822338305145354944536) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172895966150788) (lf 105561572687936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016103) (lf 828753600028393480) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456905) (lf 981883684142137396) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 837764097147093036) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 1117009264277127252) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 8781559983183671934988) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893321) (lf 954875276826345483) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322663) (lf 8043699249423435006004) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248285167640) (lf 1103492968507588616) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3260687) (lf 8781587012478017601562) (lf 3260687) (lf 3260687))) (node (node (lf 15100747921) (lf 123152819290123) (lf 15100747921) (lf 15100747921)) (node (lf 106115691372703) (lf 8265123229802647207990) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913024067) (lf 1103490771497566246) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 7674755370644922777670) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p33896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40ea818102cd42760ea807102f6427287ec61100711d963b2885d0f8e0c3c3518314a16b01c40ea817f02cd423621887348f7342d43dc47bf811a07241da811105d6083415187bf10661e8c0c847e9839201ac1b290fc892701d424947bd83b2178a3d0c7bd0f411ebe41987e887e70bac03581c907e61ebc84647e58e561ccc21a47af8f5e21743f251458b8a2cb2408c7eb10211e6e435879a8f67022c07582bf008e02723a9c0190ea61eca8a1c03508fd450604a81df227144fe0ea80e4a27b00dc23f477f82c6049a128c06b04a1031e3bf80c6a277041c28380e4a273041c89bc50901c944d618e80e48f17213c3c551338d96147a898c08f21a944be3ff8760a25b1e74400512b87360e12894c43d097542a685480c6a24f0b948465125899614c2890c801101b21b440650af812e0bc4072477980ce031c3bc886b0ec201f4003886e8ba71cdc2e94803818e42bc0ae477d818e1de43be886b10ba1d8440191210905448e03982f301c94486004807ca23f0d9484d511d86ca435288dc0af09d9446601e80a0a22f435c3dd511581de13e43a7511389e2019c21e8484a223019c242510f9026147a849d093018d1e0e3c180c687eb1cdc1fa510d818e1de4435876100f9442e86b88168e9f019c3a7508f8ef2031a437d08f04a1216643788590db901e6033807887e70ed41f95109a1ae1f1a040c067010101e60208078a177019c021807aa137019c85d88330f66093c0098007213542ee03387690f2e42ea854d0a904a91f9e42787e6a20f1e4c3cf510590661efa3fdc85d0ff5440e10982d490131fac404477b8ef6031a850c3b5018e42840c85027818e14848138778a203019c074809d00f643fe86b8770a1fb04440ad429f876a0a7a87dc5bf1a9143e60ee90f785ea102a87ac08f053d43ce1f38412a1e321d43eec86f0fb91ef642787bca1df206c3f587768eeb1efc4198774a1db218c3f8475390661d4a875c6ff0e3543a643a882790de209a431c86510c51e063c080c6903b21bc40e50e7865a0d323edc4130ebf1d7c3ed50e58e12171439e50e3865a0d2a870c1dd081d437e19883f1077121c6439887120fd1e1e3c3886d0ec5437628580e4a1b701c40f0837302cd434619690d08f6f21ac3db50d990ba1eba86bc85d0ec9435603480c7215e0582869c7c3062943461a590670771433e43987daa19b038420750cb8696432683e871a8f9f1ee485a83128eb71d6c11087cf06951dbe436876ea117422c18950bf811e01ac10690bf0542431e3d690ad90da1ee2854d0ad0f5d1eae03590be8eb3014402981c28eab202406387590f051d263d587b30e921d543b08807215143163be80c68e9f031c3bc877d0e921d3c3b08803215342a403e50c390ba200a860c7b31066201a85fc20d04a142f621e8567091542ee03c800502b542e604e830f216f1dbc85ac86d0f8942ce04c90b18a0a0392855d0ab018d1e4e42e8792a15f1e4c856c85d0ef942ae3bf864b02b51f263aa87c8a1530024242478f90d61e3a844c079018e42243b050a7909e1e8284bd0970f5542960e3815aa14721ac3d5479d90da1e723ffc86b0ffd42863ce886d0ef5427e211840aa127424c3c0509d822a059a3cac795109e1ec284dc15b00f242663c7909790d61d8284ac86d0f0d424e12790918eaa1eca847c7b3018e1d543c041a9812a06a2846c20d049d06a608e81a8a117031c3e1908990d61de2843c0950351405e28985e288131bfc80b44078812037c20350858df211b42db8552a0cf419c3ed50838dea19fc38f5081814a13b283fc6ff0e79416e82d87daa0fb218483dc86f0f9d41de37d90768ebb218c3ae87f1082541e61838412a0ef0ccc1ad507582520d321ccc7130dea1d041cc8722a0e71b6c1a65071842e00e23afc75f0fd941be385873ca0d70f540a1906aa0db1fb43eac8730fa941ae37a833507520d6a3e8c7d1082a1d743f8506990e2419e43987cca0cb0cac1a65063810e12c2830c6f9066a052c1ad505f82b20da242dc85b0db9207e432881e8fc320ac41d87e0904b21cc412505d904a416e439885ea0b31d743ec8368a0af21943e8505587b61cd2829c2fb0565414637386e10e7e1c7a41cc86310ca20e2314c6f70c51413e38583eb06cd40a627986d3205117d622585f4a09b1bec1d083d706b130d661a8cc5998a19a43378ccc998b333c3358cca986b3324663866d198930c66188c350cde30ca393c73f0e4d412e18990498f5621ac3e1504787a60f2a822c51303c6176a821c3d90e6900060048005000213cc2b1848302ba4106402864b909e1e52322c6450c961bca81fc3d1066a0d6281ec0d701ba00e210bc215042e1bca81dc51701c940e62d984e8a06f14240ec85daa053002400084832052147a81ac7410e4d40ce3888724905b21ac41650318b6613b2817c6f50e4d40b60818326a0571474814c7ff204f21ac409502385ee1afa2fac0990a1a13222f6c5f50be61cd22f5c5ed0bd61cd22eec099088a408a2ecc5dd01c21762812c1d90bde14242ef502389b61414264502187c21cd280fc5bb0e69407610c82b2907b21bc41e501b8cb2402a80cc5290a5e039280bc71b0e76217c80ac87310e1404e8098ce90ad6343a809c56f0aea336a808c53f0a8200e2807c6d70695403619883e5076d402e10c82f904cd) (ReplayFast.packedGroup 6 0x289437f85bd13a2488443a873d125e254c1f389730e86415437c856b136124be51285bd0dfe488443a892f0e7948ee3028694925f0f8c2d48a2507aa06841e386e506761cd4497874307d625ca910c5d520f61f7491c89530342488291cca25011a023c1dd83e703f625ca910c87f01120f5491083c707960bec909522186520cd4910523787c60f1a918d231246b15d44d852338b5a13042cf522f8b5e48ba918c1450af6227a917c1a10b4148b62398628a45716e42a9458f8b86163a90bc08d012214cc29e9216a453021c259522785f6102a912c7a71029488e30280af0e5a0aac34d82d71d6e12fc1228235033a00e2910c34d1211487e0a78558a43b18243038038a43714f42cf52198dee1cd290bc59113d148568768414a42707e40f580e4a42305441af520f828a1552906c6a109822642905c6a11321482604680910b5216c44f491f71361481e1f18414a40b2644901c6a1144148061558696a3ff1a7c51051fd8c0a18aa8fdc2ab078947e619683bc877f0cc41f883bea3ef14d42c850e185f60f0c87051f580d6201c8619091218a003c12851f3812213f441d51f1812603dc07251ef8b5a16928f6c76f100147ae21e91e9890a479e897807c8b33144c0e9859903f2176a89bc1d9020a44da8f2c0690ace216c8208160a3c7010c8f0c0ef00f9477e3058694a3bb03ac26980490141476e08e90b4a3b31b1c31a86b4a3af07341b2815aa22f03bc172820d222d1f3e15b820b0f9d47563b0807ca127023403582eb0392424a8e9c1d7040947460de8734a1fb15840b05007808201f2800c61321f93ffe80084f509fe3ffa800d00709e640028e7c0350232046c24991cd8c9e195437951cb8df210aa8e4c5b90e69471e17a8326889b113c22686f2a143023c17390a0a38b0f7c1ac51c3a12e09423f4c3650fd21e54127442b886610ac39a51c18dce1c828dfc33306b146f62898492a37701c40f080e4a37317bc102442988521cd28dbc03d09aa46d603d91b3a1fe027a8d8c2f7064d46be20f8404a35b181431451a1881610341ea91a0a27f01c489f51ab81d200f403d51a985d243128d3c5b70e6946961da82e70f361edc8d180130545468e1da81c90321468619d83caa33f0fec072519d85ea079489c519b83ca40ea85ec20b054242f411551998d7e465e305869aa32b10e424151938fd61ed28a4c1e100e245228c8c51722b5463e16f86370d921ad281dc30320754636302869aa317182c33151898f36064a8c3c32d076d461626a809ea3070d8c20251818b6e15528bfc34b20f61fbc209475182ba192c3a8517d819e033420542cf859e1cd2825d04b04a145ee2b38160a21f20ec88751798066091a8bbc13b045e00e28bac54d025d45ce0f29100a2e3132c28f516f82ba441c0c9516d8886124a814c0ef057240a28b5c20d21461edc12782a306c645a61d98404a22f0ae401e9116a2cf18cc2495165876606428b1c07d212e449a8b0d0d700f944460779110a2bf1bec37a83b0a2bb1b743e6515b86061afa8acc5070925455e34f8a44a2ab0c0c8a9c51501c91f3e16e87cf05414546181840aa29f0ecc2088404a29b03ec27180b0a22f0a8488b807aa2771fcc20a51298892111c3795119839620ea88ac07b21324292888c6cb09ee147a880c303081943062f88734a17f1f543e650bd8f521eea85cc0eb008e0afc439438b8ede02721c1c3830dd60e2a854c255211f43042425029807a0272439c08b217121be035886e90db01ac854486b812244523a4c06d0e910a7e047829e90cb03c428e485d812244a22e9c5030ba5216e27d90bc90af022c880485581e640a2429c075227521462799110909f022c88c484b85ca42fa03ec06700f901fe033807e80f7019c03d4191811a0642127c06b049d028604580a08543023c1504193811a064a0cac08d0329121e0368486890b01b4242409d8116027225cc0910971120e0368482891701b4245448980da1222129c06b04a5095e035825684ab01ac12a416180d205820aec06902b9057e034815e82b701a40ad44b7812212da04fc08b013d0a8e04782a28977024425d484990ca216a3ecc8650fb11d3642e874c908b217442247a990ba1ea23c4c85d0f1120ee435908e8e8f21ac3a3480b90d6212a3fac86b10151fce3fa87f28fc71fd43f147d38fea1f4a415c83b1055210642a88408dbb21cc36e483f90e620fa3f5c7eb10a5211e3f58848906b1fac41a48238fd6208a40dc7eb10351ff63f587fc906720cc42848319066211a410c84f10611fe642788208e9721b43a547a790da1fe23abc86d0f4d1b7642b86dc80331d5c00c47518ea200623a6c74d00311d2e3a580188e8f1d1c00c512780d6449a852c11100d242928a5c711210541861e89060a0a7025c82947278dea1c9a819c6f5206540d637a90348993026426440b1812602c2315c6f70c550d7637d835c86bf1bec1af501b80e6406a133c07304cd0ace04b82b2a03b025c80e471f8dea1c7a2aac6f90aa9059e038816682db01c40b6416f80e205ba0b5c07102d505a603881688c631bdc318462d8dee18b2317c6f70c5d156e37c855a8aaf1be42ab45538df2154a2acc6f90ab10d6e37d835a86c31bec1b043598df60d62390c6f50e411c9637a87248e471bd4391503f8df640fa805c0732015452618190dca28f)) (q (ReplayFast.packedGroup 6 0x87a821c3d3078d3f1e1048fc585da09427e1c485018a09427e0c51d1f37458440b4f958d76182c32e4f9389c23e2e22284c883230ed415c8f93032200140098f8a9f271e8c85391050ee60a7c003809c9f230f5480f4f8d8b1206521fac1d105de0fd27c5c2dd24d13e1e0e3811102c13e0e03481cf0f01114e22986f29ebf05ec0b44f5d8b3617d27acc2e504ad3d4e090816e9e631fac35a4ccb99961a946ab4f2f80e205a401680e49e4b19bc8754f238e86410a773c4af22b212ca76ac39324913ace0eb925c9d03130427548898c06222273ec72b097a13a2739c339027e0d7a516c5c30b1528261f080af05a911de2338477007127ce00f914293c70fac20a498f8132025c8cb49598e22253e3a0872091cf220c0498097063e08dc16948c9846e0d8245ac473095d22c68e1807c910722d40fd88829153026404b86e70d35222633d86289107220c4448a2d11cd22263a0888907b61bd4464901f1185222644485bd129e026404a85af0b452226458888912b2035c06a80d3081e17840f98097012a3dc47ee83f1076a22a40ac8f30929f253c4f185c513e5253e2df85cb141124ae3a0872291af0264049892a91a716ec27448c38d52263a441d2a1110522f604c80972319220e44188c303f615d44694883917a220c0fd857b11a522f645e8093012a0f6c0a281c2917b16dc452c8d7117922261d688a511124a741d5894f0b7239cc441494f8756220c4a78e738af2230a4a7c6f907b64232495c52b09d1235e04c80970d4a463446b4889875a229449583ab111207ec2bd894e925725640498097012a0e8421684211d6624ac79183a1085a108475980d50132024c0448097005e39f47408e731daa0afc75483651d9d3b5679783651f3539ce13c826704ee39ca740c093012e3f0415f8ed89ce718cc0e483ef07e23a0476e8ea91daa3b84739806910d603bc76d86591dc61b247734e818c660afc0238f2f1d023f1403480e923d63f0c32c8fc723e64752773c4fd1d9b1adc41987809cfb0e8421684211d66104406a80990126025c0178ecd1f163e0c7928ecb1f1e3e1c0e483ef04f2099c13b806901d63e443198e7d10d63e3432c8f930d9247cc8694ecd856a026400e8097005e3d4a759c2b50132024c00e8097005e3acc1da8ee71ea63b32759c2b50132007404b802f1f2a3acc7a9d18d048d3c8e75b8f231eba3d7c1b282bf1eb209ac7a952a787e21022773c2bb056e3b9a82fc86120f6438a7cac093012a0aec15b8eb89d9b3b3415c8f94931f026404b86a7131d3e0e7c58f2506ca3e0a7aac70f20bd22961ed8093005a007404a83ab0742229421881fb14063d540e181550df21cd27aac5b90aee26e2759c093012e02547598f5305723d52952c093012e0b52951c3db0126025c16b529b87ba4a6a94ec3d90126025c94e4a2d8d4628b2950c099012e1a8c8c686a714254a7e01e91eb89f247aa458c92b1161263e8c6898ea53b0c7c16a529b846e0b5a82cd05910ed242637d89089257026404b86a712554a6601e807b21fe213a495d18d1255256601680d302dd22d645a86a312b14a5e02e80b0a52b1ca410dc21b043a1bca949c08f05ba1e02948c5e1019a14c2947c4f9087a122c890d12109754a360838530a51713f421e863f09154a260888802a50f024427d883aa50b0bac0e890c484530824114528381f20b2405852818e0e1cea93fc10324fb075c072527b820649e60ec80e4858b0bc4162927784260aca438c87110bd49d626884cd1d3549ce0bb8e8aa4e3041407b8ea0a4df3d1c7a486371e5549b601e84d1013d49a615c92688f831fac3e0526b80be0552934c09d0eea43d2933c65904cd499639f8734a4c7075c92c5261838e04440c8525fa216147a8bac04d22e9497604b82fb01c91e1e2a6878700f5496e08581111d19496617a840c8f0f1e1c09752578246421a92ac74b0ec50e2e1c58762900701a4401525380c600e23dcc2dd061e1ee487a525185ba082c15b82a0a49f140431a8484a16f42dc189524d8d960c52925c1db023a05ba924c33307be0d6a923c1dd07860bec20252458786414a921c0f90161490682b87f0a47f06ec39a523d875a40d291cc14306b5482e11b8358a3ff052c1d1835a94471d0439a4a218b62154a506c46f0c51207e40f8a2323fe28343428a210c0a18a4237920aa46b154c918c6ed0c51485e29e9084a4130bec20652038a7a154a4fdc0fb0a6127a605782d8932303ec05849738b5614f42aa492f866a0f2a40fca21103e1a7c506481f903e24bc430882713d227ec9049203132225cc90b9204a44714f42ac522187ce0eea4f4c92f10c2209c40f89e9246948361d18360944b16b405781a1038527a6512808d0122485c2c789e90b5611cc2ac520588f215624d8c4730ab524be497920492a70cac1f58368925f289423791ad0cce43aa484c3d70e6923661eb835a913f11e4317481f825248c44fd892f13d2227c484881f12a648e443fc7df20ae439a40fc5b510fe0224046808b011e0f5440f89b10df21cd451086a10d461a7c4c888d92446283240fca250dfe023404891f70a6a20a482b8863103e0d3c38d854f0442199c30e84570c62283244fc151028626c42bc889e93a30aac823492f925e14f44b9c9b10ad62742497d23113f616a4094892f0b3e4834510492f8b52) (ReplayFast.packedGroup 6 0x4f662dc93d8a7cb1c5413186030cfa197a83ac5330db641d294ed29d0e754f8e2e58738a7c31bdc7c853dfa70a0fac94e5075a0ea15624acc68112b14f763409032a7b70b049d852038b56480a9ecc1450ab54e5e2e19396a7af0fac87253d584e619829e9c7150c1e1bca9e8c5cb0b8634429e7c5cb1a154f3637783c4a7971824118862aa46f41fc0c69236a7931bd419d87130de51d763ae871aa78f10341e253c586760f329e1c3eb22fd4f061838416a10316ec84053ab84c64eaa602c57518094efe36f86e10cb94ef62b38ea2907f20fc42f53bb86561c3436e507987c641e29dcd3b10582104a9dbc71507114e9e38a93a68e430e7439050738e0241ca9dac6ab27094ece11393b186560d2a99bc5af07aa4cda229c45108a54ebe2b585751a154eb628880e4a7571c5499453a9860e0b429d3c2630cc54e961f59378a74708841a553a18a8a069c2d050738cd61c6a2a7d0730a9d4e7e89d887ca6a711149a9536187b24d829cec0992022154c2aa8445027a00e29cdc6c508254e66070840ca0bb41742c853978b8a340a9cac5b708f6487a9c9c39507054e4617d938f83ba102a9c6c18d23f14e2e01a802302a94e2636d8590a70f14b4072534d87c202bc9a652658dea49929c2c70b07d61cea9c1c1e701c9419e8339186a0b70f9c875905b230d4e06873907d21d54d669ac8876a6ff41a439d537d88de22229bdc6cf08254de63e89064a5bf19e496f534d863e4d329bbc403070d4dd6388865ca6e714d451653718b9634329b7c5c310e14db69208416a6d703cc8875369882e43b438d4837904a20da511c6f514454d9e06f8204a6cb47e483390e2a6c70f9c62a5361863e0b629afc67f0cbd4d7633e862aa6b711c4276447d88fa0914317535990c643aa9abc6ad25014d560e980e4a6a708ec31753518aea15a44eb534f847618aa9a6c23b05b14d2e481869f12154d263418660a68f15bc54653458d3e3462975caa10d3e2a92974d0f10e753f060788fc083230b840c85177847a45da850c1c9214121ce07588728eab13fc3aa515981e24562926c0f324994a160359284a523142494851e5839e47928ecc50123b11fa617587e8a39f14548e7503b812640ea970c10d25d149fe02392e09f1b01ac9754e8183963e322d6c5ad1d0143f60e790fca30b03b48c251b785ea49fa512c3d514490b9e07691b6853f0b9c14f534389f221722e9c1d10ba5216e036885aa67316bc99c530f89e24c3a983c1df260d48e61ef9238a23716ec88d48d78b66235a7afc1d51ebd47fe1eb91fea4cf0c04933534187d641ba427c0e9109d4c9e19a93269dab050c76a501d85f2407299fc05b048d4cf69998950a67718fc3a453398342168a99bc1a1266b168437883caa667023404791f8a663145c997c2fd01c94cb601b8266a65719b438d532986760e1291ec68b24794c9e1e883c4a3d347a412953258e2a0e24991c6ef0cc54c860778748a63f1bc41c4531d866a0f441e3531b8872121a3a4d1e90e913d661068f58a63316c42aa4857807a215a81dc06f01ea40ea98bc20905d6093a98ac2a905ad4c4e29e85a0a623183c01c530f8876133425b530d881e10341e783caa61704942ce9086a613013c30f845ca60f143c2cd85dea1b7047486d53058c2212fc34a53038422099a980c2ab05a1409e17080f30da6409a912c4d5009203b42798439244a465440090c30f4e205c22d85770a39489626a804901da15b42b8845b244a147297ec56d0ae215cc6754755811a01b42af81cb0eaa46524d2d2fd134a4bfe2b7899ea5fb15d42b589c2a5f714c425552cf8bf619ac967871aa5f3225c2b488909f8b18fc7e252f78b6e156297ac5850bb54bce1b19246a5e3036c06583ab064d4bbe1d789d6a5db073c85cc56702b908a615f820905be42e497684110ee21ea486c8229049e0d1c1b183b0a5db0afc04e52eb811e08343a552e9808a04ba973c6ed0ab14b963508980a5c71d8403d52e1857e028296fc6030c5110be1b1886c885310bc21452dd8412093a96dc6ad07d64a0296cc56113854b5e106886e8f570b943d5496192c20c2c4d952d594520c2c4bc487190e243aa3e2c7570f894b4e4e9896506162312968c1a106760f1a967c6dd10bd4b3640290c30c964314006815ca597180c315501f8df6407a964c2eb223d199683d834e8cc319943738660a58f004424552058b6e481239cc6ff0e714b162608694a58708248a152c187ce41fa95fc43d096d4a260e39288929f0e744a751e9802e001c8f452bd899611fa95dc45d25731e9c3b151eda3da027a126c0790ec2093441d52b78d1612c28bfc32b22fd4ace8848312a55f4abc95983af01b2032c10252b5895e11b429852b3875a4aba958c0d9019605c410252afa01201c403a80731fc23cf47d58563255a1c444e786390d163fba956c68b0e49402606e80d90bc13ef612b879502c13eee1ed82049f73400c7dd8fb90c6a3ef2801d009200618dc80250098c7218fc80452ab80ea01cc388918aa55301d47f0494f81b60364039807107061c4c1c4894f0676102a950c3eb20de4a7620992698fe621f280fc3df203d47ce2d78734a3ab01cc03883330711470e450869f1131465e03a807322c3180c33151598ece2014241800900f5450e16f886e8e931d2412850d3a0da1052846c6ed0de2))) (q (q (ReplayFast.packedGroup 6 0x248c85f83ad256142fe03a807300e201bc14b8f3f1e72088450286390e1627e485f895912d553ce19883e506cd47ee1e991faa9e3480415593cca9df26944db856914011d4e1048753262d45662799158a49b0b8c9264fff8b7a3ffaa40c0af290152461ef9490a8db16bca36520f8b72483aa22c683288940ee0f2903aa6030f4c980527f81d649fa5dec5af177952ce1e894b29ebf04547af422981d208a2126c06b049942ae03490aaa47f0f6c91f516b85ca45aa966c0692599423e31f908f1f894a260469288a6db4db4873432386460c6c07254ed87c25152905c3dd241553ae130865ea9d318a49e58476a9cf0f7439a54e5820a437290ad2150e35538e17b927aa9c3170c83754df8126026427552bf89f6162495f54dd82c60e22a6dc6e90dd6049a303c4790c5100961ea8095012e034c06a91a1004903d607a80b088d7181c2358628832303ac0c854d984b6087aa6bc6570de5294e1f38a52a9ab079420554d383ae489aa68c5b927da05149f854cf8c1208d431553d1819e4d9a697c1d3210d34260308154993f4f446848d2e983b307464f477f807206749fb4135826a1dfaa66d24b0315532e0eb9208a6ff0f9c9bf90e2a7eb4fd45a654c9828a25caa63c46b0a7e1562a62c095012e0f2aa56c0992959530e0f283c695c30fac1f38ae0a983168ca5fc5090bc12db61f28b6c977b067c5de54bd8bc2168aa5dc2f105ee1a5aa5cc2f1056552de0ed8168a96b018c314518580924612a59c33506b552c60ed811d02cd52be0ee9086a83b0cd4a0e54ad888a00e2a55c10b02b93ffe27d8ffe88a3114426454a987120e140f081688cfb181433e54a78fa20d2aa2cc0cd28b1161e3ee88590b0e0ee2a00c1430315318ea0085a492a71c2c4a94c1d98c60f9460e54a587ce105285fd3b1217e254aa51c19b0b412f6e38a8c2b0de52f365e68bdaa94300fc03d4c3d98e20f9c61e549f87120484379549d827600e2a4dc337067200e2615c33d1855453602e914c8cfb19f434b4c2b867e00e25edcc2b07e22f6a684c5c51a1152660cf85a4a1e30f9c39e90f10775525e7f687371fb527be0a88360929b28144f785bf13b525064a0894d0ad22512539c9bb0ad2276a538ca7114e552562dc9011007204f42aa5493815e234aa48c14306c1523e3788384a5d30f9c97483ba97870f9c1f58bc2a91b0f9c1db4a6f87ca29ba54eca9d1556172c54f4ab39566522e2df8aa8a913307c1f88bce979b0fac1f38bcca90f1f6443b41198232046c379548581a20384102538383b217820f8c1f12705520e0eb840aa90316ec27553e18b5e167a9a9d0e307ce419a99ac32d06562f1282fd05f21d519f6302869b0a2208ec33e4bbd8a8a16825b7c71b21d62ef233ec3e10c560b4433e902296c32d841f88b6ea32f0f8430282ab0d2e465c9a981a10b5e4cd41e4830303ca46829a9d35305560f84057823b05ad4d6629c85908e734d6439c51978c0a0aac34b869b01321bdca3f948126a60aac302869b0d2e144453d93e10dd6026423e8a09097e4fbc811867b232d4d4e15586050d361a5c28893530991467e1fc919ea90329ec1f081a10b5e4cd41e49009233551fe2da8f22a7c302641f09047078a06640d083f901ca00ac26493e1084a282253dc3e101460c8c16a4a7394f631c2538ca710ad629c42bc8a72a8fb006c015806f00ea11fc255547b8a2612c2a3cc573152d29c6633857314e151de25a903898fb33ec565856d1a4529ee63e856d14f551860169460a8eb51d42b58579147d51d658f857314792cde5958b370ada2922a39c6ff0e063492a38c6ff0e0a306aa37c66b0cde2ee2a36c1a10b4951ae15f8856a8d3033c066840ca8cf511c1ac546587d6104aa31c3d524c9518600e815527d9517e5ad8227177d5176934873aa8b70fac9cf9384a1071c4439f9082a8b303442f1545787aa51562da9264a8a71a9c471544d9a1615cca2654518b721552a27cab50ae6342aa26d42d1569512e2b7857b1541503e2b78cd696ff1a945bf53118c1a4c4291bc60f281d344e2b58d128b1b172c430885f104e405491b858ca89315bc2ba8b1ea88f08bc11e8038a88b1c54131860d091e198aa21c40d06060bfc330544186561c2c424543f8cde2a5aa1ec0f30d960b8c845543b8af215ac54f4d3197fe0fac6985439865650de096834ca2f3017c8bc4959875a2562a1ac3a7255950ce1d792aca863170c2e28d06a28b170c8a2542fa68241a49d84a9d8b86171454e542d88da4f62a15c021006605529c3c525270d454e03a9152a85306849fd41b5836a1cd2a13c0d10bc15096946810701c60c9aa11c12102d550860828205283f0384298541d874648e2316c23f0c59506e84a8800a833502ca0bc05d038550561ce8724a4130f2c90483c6a82704b41a7541190ce2104320540f84ba198aa06c66304da12baa05c1c301ee02c2a04c2410c61501e23793e6a80b1c2c39d540384920cac3828366977b1c045de54018a1e1782012c095004a4fda9ffd3ef07894ff637f87050e02305a5d2c16907052e565ca8ba50b7e2e725cac5c50b862e529fdc3d527d2075c1e353f98b72156a9fbc3c70792025c9f753f5949215c459b53f3812a025c1e453f18192034c10253ef86820d0c01c53ed812a024c0e153eba5aa238a9f4c1c301ee08129f3c6890c51) (ReplayFast.packedGroup 6 0x16d42d78cb8aa7b1bdc8e8553b806e00bc014802107aa4ffa884d10900f14c962dc932481eb014407a553987e20cc41db5537822e046c2d051bf872246faa9ac09705fa5392a47cd1f159215b467c50a985d6095264cc6e9291d309e31c82eb21512f5e64c8c2707e22f5a99dc50126754aee021843b09a64aeca99c0e900f91f6e80683e50fb554c62db855aaa5f49a44f1518ba3161afaa96c11102b954ae0888192aa531af415686968437086c15955278a1e3e2aa92c2b905ba0c3a884d109061d548e21e84f90909548619883b8aa3f2b748738afcaa3b078c0b6551b811e023475b47b984160adc3dc47bf9d323a2c7468e910f7e3a4aa8ccfa506ca3f62a8bc7fd0eed5456389839d2559544e07e81d50409544630186790c554fa60ea93e8a96f0474a5b550f80a60552a86c0fd0409542e286844b0925542631b8fc70f6a211c3385507a3ea1214a82c011002e21baa81c6a30d69540628186b8a3df13048f7416b822a05aaa7fc1e102d94ace07792b300f953f61809302a9f7018c89e8246a9f313c428f54f780c6091a8e0c3a7047e53dc1ac872d238218aaa7bc6ef0c5553d6a4d8039026e0d6aa21c3d106bd50a60a89248a6f3143c264535da6ba290c2ba8a3c969b2cac5a6857714914d762bd857916452cdea3a8b36905f17440c9879d105d4d46356866d254d4d262db84eca64b40442a94879908221e2990c60526b94be61eb823f25f14c4e263859ea5f71964257438f871e41da97cc38f237d4b6603194ac93f713744fd52cf8e7e1c7a7f1c63f0c6e3f8a95ac2df264142c60e98095020a42c28e8c1bf23a144ce0799132a13f075c84f52b190120062886c06722194abe2669308a553073c2b094aaa39313fc8ca51b589e6158c8ca41318f224254098517b88961a5c3058492a0b3025c17c80e4a01313e421e848294e7134c8da421d8566087434a4787807e1e1a20ec427083a1cd2502c1cf22f5280621c854d08b527f634491fc93f31a24302934e9387181434b49a594021fba4bcc5ab262525361ed86f92391250644086a31141248e2368a04920301d40399348919f182c90048978e1241648724839912e0eb4038806f119e20e40c58901128215c44518923255d2506038806f0316275c44887230e824ac2480c07100de062c2b7857b112120e648089410dfe0eb4467807500de15bc4d28973129a27f425784ab0cce146438d88390bd125061d68901128217142b88569255e228c3e9c9b727b211b43e94941875a233c4eb92af129a25cc4cf8577075e4be2480c90112820ebc51949419386276a480c9db075a15c445348cf9202233c4ed83ad0ae205144534901919e29cc1d648cf875a240446785c5255e53ba467c027003624040aa83ad112e267c4a085752866233a4a0c3ad255e4d42480c3ad12022534957894113ae15ec0a28890928324044a689c3255e0eb40a28571114524064a089010a7a480c1d6856f255e259684287d388e61f4c4cc4941875a1714480c53d240642144fc4897875a1ba448089790e324abc3898965129a225c4a0920f12e6248c094857113b623e48479378928325e4957894d0dd240242d785a1031a48bc1d68713112e240438c896514e6250486f89818fba25ee3f794a492f3260437489d7075a53bc2b8920f114525961d68979255e25942e2897aa3ab1a2485fc9270d3e24c2847c96507d62472802c5af28513f860d08f3d87aa0f1a79cc5010412423a480c981120128063ee8a009e5726cc34f89aa93bf1a7c4e44981875a15bc37480dd019601d403789a5210a260497d847313bd281644584730d4a2262500c32d077127f623689f988e627d64c089df8d4a27224e1c56f075926fe498851b122925ae344934a927324e451449598d3e28524a6c3ad129a17142e189be9247229c2e28890920348f448083ab1246228a49cc51b1331248e4eb8571075924064eb83ad01ba036403a80710bc2233c7f085631e79233e51985c513ad225e48e85c512711f4e3528a148abb16dc2a943ad938601cc037855d13fa27e41d689010d061f4c4918159119e225a3e9c715072247521d6c9fd13f225ac49183ad14021a0c3e9895892d727f44fc855d01ba036403a807306561a0c33086ab140a17844ef836512d5277e4fe89f900ea1a0c1b1855d01ba03642f085610ac64aa47fa89df288525ae2ae89f513be25ac9c29487209d27d603a80731f4a159c7d548cf874a0a5c11f823713ea1a9c46749fd8aba037406c8a050bc227f431980dd01b601d435686bf0ac2158c8024f0b865a1b724efc55d07560e5444b815912451f4e03a807300e20e6c992455d875a280403a80710aba15cc44b89a50e063ce41cd83a51246240419587d3025225cc967853913bd1f4e44b807100ea3ce40c38f0a8abb0eb4500870301ba032c03a806f217e3cac1cd83a51246240419589a50aba4b3c094834d0fa621a438d8667256a12c2967c3ad140201d403985b90aaa26c437486ed13ea4b3c4fc86830cc542fe03880dd01b2157c2f08f3c9e570eb450089598ae6225a1d6c07500e601c495783ad138625642af8f2a875b0eb44acd2d9255d0eb695783ad0abe270a1d6c3ad112e0ebc03a80711e710eb6345807300de0eb448083a7052e08dc039806f0532036c065807500e23cfc79c863913f2256419343ad929e)) (q (ReplayFast.packedGroup 6 0xb7c75091d91d3a01d4286881921523a6480b925d1d261eac79887b4a15307440e48ea30b363a3240cc6c90bea132c28f918f1066206280bcea123b23a74225850d00ea0c1c33381c5233209246c490171d1a071c0e58e8b1d46165ca8590a902d205b400f860b17b542a607e81810531405e2cd8ea3039e3a2c067919903e2436c74b48b18006003c458437b8c66076428980750cb23a4416f91990d7a44dc0728ea101fa39c4327837b1d3d193e04884f10ef10dee07e8e710cb23a4431981d91b120dec74c864f1d16405c1b28e9b2152425c8f1464f891e4664327863300ea56f41b190a921461d84040807d02e200ec0b4812117b50dee07e864703b2144c6c494590bc212cc2cb81ff202e47341bd816cab7f02d40e68e8b296e05c40bf93c5810239c280bc6590c9e19547458d8909be4f147ae8691202e1efa9e2c4df0cb23a4403a86471d4a4664a718e9505be193c32a8d890996136c75080f30da6405c74c81cd2789405e0ec8303083a1034205833b0de6165c80b53c5813201d432c8e9103b2143c6c48e99278a3a347ae95bf0d7a447c07295c181fa39c29e2ce990cb23a440ec8d89031a5704adf95bd0d223a4c9e283b51865570688f84991ce156fe3278075088a0264238846d2b7a2f6c09085970a8d56f60b78f53023e473288fce8b24e6447aaddd1911d32072474681f9260d464e8c98250aa07441c74b51d98d960b8c07991d9062618d427995bb109a540aaddc6cb05c603cc8ec83130c6a21143538670a3b30b8c8ec87c2ab6f3a5417180f326763a44adb95b984d63a5aadbce952b6e3a9417180f31d1e010403e876123b3202c8ec55b785c603cc99d8e9126c709e474b5107838a06040b64c879f8a3a7262ec28f1d2d30768cc86c70d923a8474a82f510a5305e31f84390a02122a1e0c3c107c2414a5ebcf87220e49825e4c5790af633925e3cc870aea31aa579d36319212b865708af30d4e2bfa586cbd718ba0f9460b4aff9822324c1f28c5695e71a9c578caf117aa0fc46124af187d60f9c5e34ae397ae0fac1f38bc895c329f45718af307e22c3253ecae115e20f9457f4a6f94a629bc53e4a61a6060a6a529ca5314c12f365e68c1c98472f4c1f88c2294ab0f4c52a535d8d4a2c725a6d35d1699528e2d794a2ab6b16ec2724f21ab6a3c842698ea0ab6b13542668e9e9f3703c47cd94f8ab6710e492755b19cde396431f8e06ab5f018c23f529981d24a62ab9c05d0dee1be4ab955ad901a12e2ab9c4452ae553e626694f8a27b1bdc37c80212279442e17687789b9703c4290910b00f52ace6e58db515664baaad5d5ab0c6e18e472d55ab9c1218d46ff50efa1de147aa93c803259a411e00a848294ab411c0ee83c494a7294c52a54bd84424c025e2c3e707d62f122efc5df297a039263fcbf3187e0f946394c45988a2ff41f28c7e8b27511c1ae44df89be164ca9355a782a2569aad4c2630531569e1ef85b927d9050e0a193ecab4b08fc99049c784fe12c24d0c9a10ad615d44e349a1934215bc4d447338132025c04a83c9079a1ccc37885a4a537024c04b929aab4716dc23c94deaa5f54bc9a054bd81ae034c04c8095297956861e794c491cf24bc473559f8dd61bbc32e54158e265052acec097012a0cec823559b81aa032419353238dd64c8aaccce8f0c3e3a6aacbc5e10b521692acac099012e1a6a741c3eb1d05564e04b8095225b0f3c1e4492f812e02541e8892e90b7216c8968e80a333025c04c80d701aa466434c5591846e5242973c5b708f24b9c44f53f787a60b2417a83cb03ba0392304c039034e4fda11ac609046a227aa2ec3e728ba5292ac7c51122b5553637a86f90df62efcaa68cfaab1b19ac563558ba8de2ec43368bb2ab1310848b9558181e203bc714415f8216057a107c209041e0d2aaa8c20904a54d1628785170d29432638290c927614baeac093452aa204b437b92eaab0f01fcac2d12f201155fe34f8acaaaa31bdc37a86fb2afe55445da557f8df61bdc2bc957f1499560e15582d4ab031bdc37c8cd70d3e336aabfc6fb2afb1a7c527557b84120b7c1285579a25e01faabbc69f1aa1330e6618cc10d423512661c6a50d3e330aabac5e50a614ae63ff87f69403280495c807ea05740ac804557389c211faab8c4950936393aab7c5fb277547b6076900909a247b2ab5c72f0dee1cc437c84451f1611fc2cd9416aa930734a55534583ea552437b86f9268a55aaab6c10305b14d160fa86f52a9255b437b8575268955b637b869f1a1542ee07890ba995f1a7c3508caeaad71a7c66b556989a23f0290ac7052429559e37b86f50df2557aab1c6f72aae15e4ab18abf2acb19b45604ce799ce15ec54a4a5194a2089c5614ab78aea15e455b5563aaae19bc335955caac315d42bc8ab8aabf33cc67d866919f155762bc8ac6aab71a7c6ac55598dc20c0417c8696aaaf1bdc37c95570cda19bc67755578dee1be4aaaccf10cd633daaa9c1290e5e1cc49f655518d3e2efaaa7c579154155360968acaaa97013450055498dea1be48098d229567158c2b08e56953b2a745598abc9fbf182c34b4f3f9f5a3cfc1b28fdeaa8f0b4483c9326a7530f948068413053a4ea2aa2c5b708f2154aa71c51729c51c863898720a673130499c554385260a5404383b0aa83145c28791dea987077ca61553f8b76) (q (ReplayFast.packedGroup 6 0x3a043d288110975589e0b881e124e63a5c1b9816cab83074488383731d311fae31b82ed04a21ed440d87eb2b815786034806b2bc23a2ab12c4f70a0213f47508e9d1d3e026442956238c6619644288e9cac4313dc17790c4a1bb0bdc86e561f8d5612049578660a7ab0a349ea52cda59a120ab0bd0911eb1584607883e8ac1f023c04890b91d25499e03d8009090907860f083e8a4b7158c7454c5d86ca4c5a3f4cc5d1ce107860f08e9103aa074c0eb8e8b1d1a3a641b296172c221fa432580070ece01fa854c2ed2151445630586910cbd42e63488e9ea12749cc73841e1ac26585cb0681e10b9303bc1f4c7c51ce107860f081d51d15078674b827703c23a641708e712c3e1da43e481d91d46435c033911504d63a3cb10879b0f1e583c75381d307d2496c18792ed056e3a7480d8e9283c358843c79115038a07840ee90b91d16496c74e960f02ba3a9c849926687d307140ea81d303ae58447458e8d24b63a641f483e502ba02340ca85c9218942e60e281e103ba0794745925b21723a8ab10c7612c3e584ab03c2e32c0d587eb06961d81de020288ad5b91d1e4454b06561183aa074c74590a51d1944567988e7100820d8c0778e9706ea3a2c88a9610ac37572c74c56198f322024244482190422012b0bc1d524e558562b38488ac1f075cb0756139e6239c2b07cf312c1e0234b08c1d31d19583e7388e9905de071474b827104d6076474a8e8f1d4603bc020850322195836b048e94ac174d8c752560984e23a5ab03c6c906293ef603a919901ca497416d82ff05ea3a4c7488e95041a3ef412887b50fd6463aae0c2ed09de144c283850d0d6e3a8c7508e9f01e2193c2e38520aaf318d4abc8488a127086474982111d1e00bc01496070cb257048498e9cac0f00dcaeb85631d39581632c95d78a2a124aaccc1e102dd47a631c91e8a9f3040c89f54e589e2450e21d84b8a1fb09d474a502784e609ec74a91d91d491f163e28f3184ee3a5a613c6d329f11f16aeb8e9118ba3a948cc80fd00de581474d87c51d42142c8138e9d08723cc47498eb305fa3a6489b913f1d463a2c27f8365184d3cc67488c5d1d4a409c74e86392bae1f1475096051d36466407e806f1e62037c1818e99228643f43d58e8b0f6a202498d855f02da52dc75183631d1a46e420883f2a1fb0d9489387b51012158c98d50278f8a12747504f31853a142c79894e48f8b5814aeb8e9118ba3a948cc80fd00de409c74e851521fa3a4c3e280e51e6344fc0eb81d30f7d1f16aeb8e9118ba3a9417b8e9501e61b4c798820d05ca3a6c7479599009e0adcae787c50455575eaeb960598ba3a9425184991d42409c74e55d798ba3a947488ea72bae3cc4a8455d798ba3a9436495d6aa133a3cacc9508a55f0a2c74b515588764aba87ec51501fa01bc04b8eb305fa3a64072913f05d607640e98e8b1d460d9492d90fd0f2e424496e95f29f7b466431c86371d3a45547534257839a01a41b28fbd218a435486c801304ad3ef6006800f1f79412636580f305b60bfc17d8e911d26405c74787ab2092573a7c3c2db05e60bd47488e99041a0d9412b87951f0d4dae365936aac073a2c1be8e98ab835704073804100fa1d843db810324a23a52b00d09700f957fe8c88ea6abfb3a7ca858e9ca29f107c8b9510982ce3a2a87ac2dd056e44248a790f4a77b159c9de51db839e072c7458e8d23b65776aee8e70abf71ffcae5901b20163a743198488abf30794afbc6912b2f565c2f151afa35e3a5aaface9704d63a3aaf9cf311d1d57c600a801702ba1e5412855ef900a201c325909102ba004c12855ed80de03fc07255eb83023a5a1bdc0b9018613cc27884f509ee3a7474f8ea31d4e0264a8594e306f63a52af4d09704a9579e12795e5a12e0202929d12924a5578e74b83751d1557861be8e90abbf078c0b44f2f84120b7c07985170a223a8c74f809109e601b4797880721864244862824f039e072c1b18e8b23b63a32797c43d1e5e121431c8ea4abbb3a54079804100fa1d843ff95b71d4e145c2888ea31d3e157c80455db81fa49c473895d980825742aeac04123d54ef60b78e8aa127466c9de4f2f887a13e480484851e5e3a9c31f827b1d213cbeaea85631d16075407e817f296e05b47978e8d06c60bdc18182fd0602129c74a8e991d263a4475080f3041a424aaeac5170abe3a8aae8c0f100f9450e0c48e96a04f466407e806f09e601b4aea8011002e10f474f95d92ba214448a186391d220c0407281c503b2075c7518e990bce409caeb514381fa01bc27984890ac6157c7458ea303aa05fca5b8f2f29c6466c74683011d2a3a640e48e9101e6450aaead5d52bb33a9c8ec95d6abab03f427995d1090a120c31c85630abe3a447458ea3060207540bf85171e5d57468cc80fd00de13cc40390c32122205caec95d51d2a5744ae955d9a186205c27985171d46179cae995d79d2a57561448e96aba703cc3698520aba3179c75181d901ca0b6c17e83011d263a44106863904a1573e15b8312ab9b0dd474b47c185d20a843e086b4ab970dc474b55c980d61e0c4378811002e12ea96bc08f25ad405eae19016ab8f18fc28090c321b21214ae2c0171f89570e07995bd85da4cea885c2b71095436e16f806b0f0220cc35a50a98c6e22c488550179ce23cc61418e9690331b2431b80c3038a) (ReplayFast.packedGroup 6 0x1eec15147ada1b2459c7ac468d83060f8c14e818d0f7e023c14e868d03063a2c0e680690182431486b8e9704ee09ac73890071d1d1a3601a84ef0d1a1964249468d89de3a9c27e917b1d3d0f36939808087031e7c86c820d05a70d941274183806a0e04753868d0306575c74e418383060e0475383011d221eb417e8e93041a030417b8e9504a218e475283031d32449c74b8363023a3a341da85c9023e0f341428e8f05a60adc53e87b88f5b060c1c08ea706023a4408e8e8d06063a6417e8e93076a083406088208d1b060c1c08ea706023a4417e8e9306063a6408e8e8d0c66499a1c0c18307023a5417882f31d263a4434687ad103218cc3d548198d1a1eb40c183811d2a0bcc74882f11d260834643818301c61ae601a84928d1b0474746818307023a5417a8e9905e23a4c1da82f31d22083406086b887030e0474887c51ce2019c08e8e8d03060bfc74c82f91d261724084826127aa4282322c5c90c7e4b0caf945a7a21a42a40218ea5092e3a6a1c0c5c90182007c01981e1070213dc28093d51d423a743198495093a126c74d8e711d4a1b248f195090ec21da485187c910620954189867106c60ad430a816d1d2e0e9412343818b920fa41c0806b023a3a3404680c1218a060c07180350b4e571c74e45a7892618cc3bc43818306038c067811d1d1a048408f80c1006a009c01680b50186072c0e48ea31d32466c3e282ff1d4e39c4748838126763a721c0c1e11b123ef475286450925060e090811f006a009c01681e11b12448474885a701ca039c1c08ea703063a7c3468e9d020a53e474a8e81092620643228ea49d0300b401381e10b4e039493883811d4e53e474a86cb09ee039c8908e91023a3a3404690db0d1a3a740c1885d9d3e18cca85468d87023a9c016802703c2169c07291211d22030407385d38f8a4cec73841838d1a3a741c08ea709fa12d4016802703c2169c07280e703063a648908e91023a3a3409080c1021200d424986330ba6565c751468d87023a9c8908e910c7e21721c0c5a70d7e36240f0811d023e04840c18e9907023a7c31991cd10ba3a721c0c68d0d220e04379485d805a009c0f085a701ca039c8908e91018213e43e287491ce1174e035808d039621b40638363214e103c1d98e8087030e0498645a78ba64484748811d1d1a0484b08842f1d423a9c28385090a0a3a7475185a71d3e18fc2c487c51ce203bc74a855f2c3e34122e9c1831d32174c74b8373220d174e27791211d2201ac08e8e8d011a03043c090c50f06424486188110ba63a9c42e850d1d3a18fcae284ef0909217608e8e8d011a030427791211d2201ac3c188110ba6060c74c8e9f1d4e13bc04680c100d61e0c40890c521ae430c42e85891d46144c74e863f261f10f4242485d89de12ec21e843b1d3a3a6c24c8e712c4e02022e9c4ef0a2a145c2888e9d1d46217474f4183a2423a44035811d1d1a023406081c9030610bc2e984ef0a2a145c28887831d3a3a8c74f881110bb162442e45d3830610bc08e8e8d03924484748808d0242047c06081e11b12174c31991cd1d3a499c74995f70d223a8c74f84ff0b125722933c0c1041a0ed43d588218f5a1ae685682a28ba71afc0c1442f804e00b40f080e72c2203942858ea08307047474691211d22009c01681e11d4e060c073961101ca3a8428385090a0a3a747518e9f0b12157c94588210ba5060e75386b9023a3a3404680c103924484748806b27aa1e0c40887811066060c751842f0c7e18dc74e8ea52a16126c74f84971d4216249878e9a885f1cdc060950083074f5401a91bd1d3a3a5c8908e910c7e01ac08e8e8d011a03040e490c521ae430c217951d02e2060c9338e70885f4484748863f023a3a3404680c1039210ba9eac50109fa57f235ccea722423a44035811d004e00b40f093d50e2a05b435c84ef0a0613dc7518ea12032178235cc6331d4e3a340e4808d01821e0441986b90e6e3a8caa08027005a078407281ff0bc14f56090811f1b12182c3795121ab9a048408f80331b12099c8908e9d0ca7194c32d86f2a2433624090811f0066099c3288ea70c66047474680c1090257547988e71224258a40e58ea30a1e142474f8ea127aa56da890c5012c223a8428285091d3e3a8c21e858922421212b14cd890ca23cc47388ea70a0218cc046874eabab3624090811f0066099c3288ea7004e00b40f080e52baa39c481381011d415756016802703c203940738d890242047c01982670ca23a9c2808633023a3a3404680c12baa1d3ab0dc26f1d1d5756016802703c203940e58ea324e249ecadb40c18066362416d96292c5a3a9caea826701823a2c08f81210ca1030601682db004e0784b168ea7006658a4aea82670d760394319962f1d3a031406081092c3658c4b19815909123a5c404826b0ed6576c74756338ac60572b18c56302c1586e16d80332c52575413386332c5e3a7406287991012158c24455d5ac52582474a82e12c354f5674e826704d218cc9ea8e8f2baa39c2b17d6292c0a58b47535605806a5812b16d62905c65832b15ce811d3d535e0b090412011194632894d6abf357e42a285e2ac533a441758e9905be3a540169629004e46dab14ce9105be3a541758e9905b6427c1768ea70a223a7c28a8e9d087a145c75182e51d260bac74c80c502120ecc1e18e8d0b12))))) (q (q (q (ReplayFast.packedGroup 6 0x6540c68035003e009c01681e10c8a060c74581e1031a0dec7538e95032a0e041b183f51d220d9474c8e9708323a8c2e481c701820234034874f0ef61e7408481e1081e1a441d9962a883300b40138035003e45cc207841927de57e41e5474f83063a2c1fa8e9107020d9474c83631d2a06541bd8ea7031a031c74e8035003e009c01681e109f23a7c3488645881e4fbc986438187023a521dad1911d450e060ca85c91066031c74e8027005a07843bc41958b920dec75383f51d22060c74581c7018e3a74060810903c2038c18182fd1d323a4c1b283b5070220cc0ca84ff0b0a178c751437b87ea3a440c18e8b038e031c74e80c10c7e1404322874f1d2a172460e836506f63a623a7c645018e3a741fa8e910c7e060c74582f11d26158c7c34645818e3a741fa8e910c7e060c7458109004e00b40f0874f0c8a039cb0885c90d1a03947508e9506ca14242828e991d2e3a8c74f841f22d2216a322c0c71d3a14041fa8e910c7e060c74581c7011a01a406087810f0642444048c1d1eba3a543228fc51ce2005c003848b02b242227aec1831d160fd47488e97018e3a7428081c7018202340348781212218fc13e8fc71d1d30760638e9d0a02060c74581c7018202341fa8e910c7e21b23a7c0c71d3a14041fa8e910c7e060c74581c7011a03041b1886d0d1b031c74e81831d160424013802d03c2039cb0880e51d4214242828ea323ca3a7a1fac0c71d3a060c7458109004e00b401981e107ea1a3407396110b923a8474a82f32246437489c82670a0a3a9c751836304ea3a7c752863523c91a360c683f5183a060c74581c7011a031c74e80c10d1a3a9c74b827904ee3a9473886350e9d1a3604681831d16071c060818d07ea30740638e9d021200cc180826706c61a3260ec0c71d3a060c013802d00660784277850109fe3a9c751830104ce039419f81270a8a51621fac3f52c1520ce0638e9d03063a2c04681c702120304346c56321a90fd60c680c71d3a060c013802d03c2199c1fa83010d1a1de627784f324e20392346c183018e063433383f5060210bc31981831d16071c04680c71d3a030474b82770e9e39c21fad4db2b3e19743768126818f060c7458069018236241fa868d0c66031c3bc8e910cb219347538ea51eba3a3404681c721261e043e48833183a3a64b048e950d92581c850c3eb0d6d30760c18e8b00d2031c6c4868d0ef23a447ae8e8d038e030404690930f0220cc3268ea50cb23a9c31981e1183a1ad2849c68d0ef23a441308027005a0784073961101ca141c7504f5d8246049432947798f8a39c4346863307ea0d8c0c18e8b06ca1de474c8e97016a071c0ab8e8d0842491c74995e50f553cc63b080808ef300b40c18e8b07ea0d9474c80c10d1a18cc06387c51ce20dec1b181e11d2e3cc474a841f10a63a84b0892d71d26491c746808d0ef13cc63e28e71018e1a3431980c10b9222c43bc437b85ea0bec74a8e930b924b5a063c0c71ce20fd40c18e8b06f63a641b28f311d210dee0638e7109de1a34013802d03c20214072925d06063f7a063c18324e6031c05c8080818f009c063837b1d41031e27781090186060c74587610f1e05741fa81e109363a942b08ea31eb23a54063852f0bc1031e3b487c90ec2428c05c84ef0d1a0fd4013802d03c203947ae8e910cb20bfc82c8ea71d323a4cb0383e5018d3d76346863307ea060c745802703c20d943d58e9924ba3a4a7acc1831d16009c01681e11eb11a3601a868d09253d668ce81071d32448c1b28e909d031b2caff4c87808658447cd851f1d3e132c7ae4a7d87863a4a40cc0c120163a4c047910c8d1b060c74580c1021213bc289850d0a0e3a8c74f8ea1039e0244b08868d0f72200a346c1831d16144c2b08ea287eb060c74580c102120fd427785130a1a141c7518e9f1d42073c04896110ac243521fac1830d1a192c3b387c51ce2206474883f51d2a49cc3d6c5c901010fd60f087ad05e658941fa48198f8a39c4346864b0ece1e5c84880c10fce206474a80b90f59206606087bf8f7e01f23f3d1e10f7f001c127468d83063a2c01a81e11b121f9c74c87bf016a030c0e781c71d463a3409181250d1a3a442498819239a3a849388ea71043126c7de8ea490331eb474a80c1006a07846c484930c66473412a8ea70f6a1b2c40d85210bca1782346c2ff0d191efe0c18e8b02121efa3f3c1831d1604240e687bf82b61ee63e290928f5b060c74580690182042401a87b905ee0bcc17a82f11d4e3a4474c8e93039a023c3d690c52c223a8424d8ea50c6e3d64848849d0f2e39c493991d68f2b1e547ac47b9804e00b40f087af82060392346c02d004e078407281831d1600d46c481cf038e3a8c746859902462062063c68d1d2a031c35cd6091d210fd6b028ea6818f060c74581cd011e01a406083650f7213bc2898515018e3a8c75387e707e91a360c18e8b039a023c03480c1006a1a3474687bf1d3e1ae474883650f5e1eb486284f109f63a84751819f20491ebe27785130a2a4a4c75187af1d4d1ae63468e8d024a048c0c18e8b039a01a40198d890ca61ae407184ef0a26145413392931d463a9c1b187af8f5e0fd235ccd890d1a3a3409181250ca61ae23dfc68d1d1a049409180351b1214343df8e911033194c24947bf8a1a1ee60c18e8b018200d410683650f5a) (ReplayFast.packedGroup 6 0x18bca8387811076431431c90910ec2430c7528483277a0d8c3df83f48c5f03040f081cf1d161f142af8e712012201c40490910ed602043df81710c5d1ec61838f2f2bb91ebe1838ea70a223a7c28b8ea3012201b4b0884ef042208647478e9305ba1ebc3c0910524a11ebe3ca91da8f2f3a5436985c90f2e084410c8e8f0f9e3a4a3cbc50d1d3e144c75185151d4e172406082670f2a1de4b094795839e0744b01477980ce024417184ef26d6443493a803b088640f2217d6090a263a5424984431d36010c2258e9f2c2201f47cd86d3085e3a923a7c0c103c2158c745837d02dd1a3685187ff1f8a005c927464585be172406081e121ae436404087e702e249cc317c36302cd174e75286471d4d13f674581cd223d10be3b087f509e2125c74d927522850fa6302862e84af1a440488e9e832b3a9405b8e951d2e04142e4850b04ae058474987610f6e0fa40ca8e9082c31f1473880c103c2058404043e981820784851912706c6451c74583651d320c0c210916a84af1f1473881050a16078404b82fd2a6a44fc03a8e8b1d3a49cc2b18081225e402485c419583c201cc82c826f1d26494474740b7a55e3a9203bd1990b923a54b088ea103c201dc1c088531d3a3a2c2b192731d1646642e48e952c223a840f080770702214c74e80b9016a02dc0ca8ea3227201cc74886392be257bc2424195a4e63a2c8cc85c91d2a584475081e100ee0e044298e9d0172095c0ca961500e618e47484257900a2024325876b04ae4bb21c0ce7107020f06af580c103c205a21c0ce8b24e6172474a82f31d220bd474c836505ee3a9c31b82f11d261eac85187610f62192c05a815b04af001403f419583c2039cb088ea12332172474a90dd1d4e214c0728e9d0a0a493c21e8e9e83071edc0ca81831d25065627e90fd0432024418385c9032a09bc805837d2bc23a2c41d81c71d1a080e92283c105b106563ff86330c9a4c3c74e4183a1fa4944b0d416182e205a49394125820e4372063c6590d7d030601a80c71d3a065474680c109de13fc27c84f31d463a7c750859b099214ac98340c182c2080c753960f07023a8c1f4842f024a3a440638e9d03063a2c03480c1004e00b43e294e31ce23a543be8257100e2024848876b0fce055c0404257818e3a740928e91005a009c1018ea707023a8ca718e950f8a39c495a863303063a2c0608069085e05841f4960f0efa078428b80e5201256ec74f420382c20e0475180c71d3a049474883e90182174a0b0c42f024a3a440638e9d03063a2c060820302c21914753863f04ae3a6417a82fb1d2a3a4c82487ab1d421ed4404928b182e3a7c2ee8e9a82c3038c21781251d220e0475180c71d3a060c7458109016a58442e48ea11d2a3d6417b82f102c23a9c74987970c7e585a322c42f024a3a440c18e8b0182042418182fd1d323a4c0e683652261080e21781251d220e0475181951d1a060c74580c10212166c74f80910406191475383031d32073488e4645832a3a341c08ea30b363a7c2c2842f024a3a440638e9d0c7e4a3a101c0e3085e0e0475181831d16042405a96110b923a8474a8f5902c21e44406820288331fa475243f5850e39c2092c3811d46049417c8e93011e03041798e950b92060c745806905fe3a640e687831022080c07181e10bc5080e0ca8e8d018e3a742c2859b26863a7a092c3811d46065474681250246060c74580c10212009c016803303c236241f4842f07ea3a9c328960f0a2e099c072836321aa073474c94590bc2069c101840a87eb0fd420c8e71018e3a74b0495b6885f031c74e818324b5106606390271d390fd61c08ea3004e00b489b8ea087d3009c01681e101ce584407285091d410e061c08e9107d21724b0643e9832a3a341f483f506c600cc1c08e9105fe099c8708e93011e18cc0c18e8b039e031c74e806901821e0c404961487eb0e0474883e905fe060c74581cf018e3a742b381951d1a049409180c1021200cc6c48a050f3220241fa90d5011e02440088e931d3e122c31982670d260dfc37943f5818e3a742e4842f0d1a3a5420c8ea687d30e0474880c71d3a009c01681e107d20fd407396110b923a8474a90dd05e63a9c34684198c6a09d475243f59d32031c74e810903063a2c1f481cf0ace030486a960f1d4e1cdc4ee43e987023a440c18e8b039e031c74e856701820d8cb048e951d2e172413b826b1ce23a3c020807d0ed6206488688090c664b1a1c0c3e91d2a031c74e83f51d4e18fc32281831d16078420c83810d1a0d8c1b291af1d3119160638e9d03063a2c08482f105ea3a4c74c83650f2a281220cc195033a3a321c0c0c71d3a0fd4753863f03063a2c0e7856701820e021fac3e91d2a060c74581cf018e3a742b381951d1a030408481e105ee10bcb0790d506c60d9474c8423033a10121f4c3f507d1103e31f838087eb17240c18e8b039e031c74e856701820e0431f8ea72c1e060c74580c1039e031c74e8567021249cc4014381a3ea5414245437b89e649c20cac19506f63a9c013802d03c20bdc21787af06f63a9c0c18e8b038e02340638e9d00d2030427785110a2e1e0c74f8ea310120e020cac37b1d4e060c74581c7011a031c74e806901823a542e4874f0f0620240ca85110a2e3a7c7518381887a159c24141959d2a060c74583f51d220e041b28e9906c6)) (q (ReplayFast.packedGroup 6 0x6561e087b8831f040c03b418382063a5205bc56f0aea319a03bc18f1d3a0a8c03b85130d1a3a8a03bc7c51ce20954939818f1d3a01dc05b8e910546095474581cd1d3206540f081c71d1a025403a81cf1d46466c7538fbd1d4a060c75086cb24ba3a4c16f85c9060a1da43e495cf1d2e0a14747425583063a840ca818f1d3a01dc05b8e9105be1f1473880c103c205bc0b4836302e20c143b090a3049e095400386332a1645b474f864f1d350c163e28e710f5a01da151c195031e3a7403b80b71d220b7c3e28e710b920a8c74d8043221a22c4048885c85470c147498097032a063c74e807500ee02dc74882df0f8a39c42e4806703c20a8c86280911d3e143407282fd1d4e0ed431988b0876b063c74e80b71d22125c40f86371d490c160ca8077016e3a4416f87c51ce21724033808f218a0a8e3e28e7100ee02dc3228e9084af010cae84183832a063c74e807500ee02dc74882df0f8a39c42e4806703c2141c12b919901ca0bf4749808f0306431486b91e3092a3a6a0c1c257031e3a7403a850703c2466407283031d320bf474980b71d2207240c18e8d224e425cadf425784ae3a7c0488ea7031e3a74283819500ee02dc74882df0f8a39c42e481e1093619142d38ea50f8e213436486371f7a581c35b83ed1d31095e0c78e9d2a1602dc0f0818f1d3a01d48598077060e3a9c12b83051d323a4416f87c51ce21724060849b09fa05bc38a911484af063c74e8507032a07844104195831e3a7403a8077016e3a4416f87c51ce217240f084ef078213f49398e9924ba3a4c0ca8ea104ae3a9c24a8e9b008601ec24d87611d4a428c31b87aa832b06547518077016e3a4416f85c90f8a39c41e084fd1d32063c74e807509ee13c47538e9f0132466a12bc1951d4601dc05b8e9105be17243e28e71078213f474c818f1d3a01d48cc919a832b01dc05b8e9105be17243e28e71078213f474c818f1d3a01d40f084f50a0613ec7508ea71d3e0c0c859418f818207840c780c304ae57ac0b4418f816e3a440c78ea1032a01dc16f87c51ce217243a4415786c603040f0817102ae44220cac63f0c7206547534257831e3a8403b80b71d220b7c3e28e710b92078412b863305463a9c285874909fe3a8c2f785e085471f147388077016e3a4416f85c92675095e7458077016e3a4416f87c51ce2172403382571d4e18fc280840f103e21bc436883b000e05649714257831e3a8403b80b71d220b7c3e28e710b92065431c886b1d3e1a4474987ab21461d841e6418f890201dc05b8e9105be1f1473885c903c2570c1fa84f31d4e1d24319818f1d26025c17e80e500e23a2c151825700ce20ec862910d0efa1d8486c80070102056412742a3839a0ed474c418f816e3a443e28e7100ee0b7c27985c90e9218ccae18ea709020fd410686b91d320c0c3bc83b51d1646ec04a80991d1a3a7c21e86450f76203c151818f09750ed60e783b48ef302dc748820d011e13cc3e28e7100ee0b7c2e480670182078441d90c50efa1d8486c8081049e05c40ac87788d7302dc748820d011e13cc3e28e7100ee0b7c2e480670182078435c883b218a1d8486c8081049e05c41b2877982d23a2a35cc7c51ce201dc05b8e9105be172406081e1039a3a2c0c1824f21461d84040817102d1060e0e68e8b06c6540a0b3c04100fa1d843db9250816f02dc17c8e9306023a9c03b85c926c63a9436495b90f9e3a3a05bc07303c202dc75090b31d3e060c0b38e9c830702dc750807303c2141c0c14167816e3a8403981e102ce3a8c2848183a33203920b3c4f9012202dc750807300ee17243e28e710d723a940ca8ea705c6059c88680412c35059e3e28e71018207843ca81d1039e3a64745818302ce1d840b880808d7301dc3e28e7103c24664072850b1d4e18d4171886b0d1b1a3474b40b780e601dc18387c51ce207849b18ea52332039405b87971d3a476475387af0a2e14441338ea31d3e0d8c3ca95e30ace535c804800510121dacae840b78f8a39c475280770b9203040f086b91d3a1964289850d1d4e3a8c74f826304ba05bc05b87788d7301dc8ec86bb1d4d1a36ae080b7839e3a2a03bce9500ee02da327c5191e4210ecae8876107031fd425c40778d7201dc8cc81e10c6e18e47538e9d02c30bdc8a940778f8a39c40b0807100e601d474580771d223a741c0864f125a0d9474c8e9704fa3a3c104804100fa1d843ff90a30d1a094475380c5229e5854751464f82c21f1473880731d2201c403b83630c9e3a3c13e8e9687031f14738816100ea01cc748807100ee199c991838106c61c541c4827d1d1e193eaa8841f808258021c0ce9702c20e0406d81e1083e10321c0c7c51ce201cc748807100ee3a6417584fc82c31ae43c08ea723321f140f0864f215e039474983810f56428c3b081608c9f0bb48cc87c51ce2078407184ef0f621d2474e88530a2614347508ea31d3e1b1c32787eb039607441068e8d1d323a4c1e182c504123a3a3d8c7c51ce20f0403b4781a3321f1473881e1024a0bdc75080e52c2213bc28a85110a2e3a7474f8ea32226024440390c3212247ac0208e8f04d23a443e28e7103c24a148f48e9906c618be211840c8833144417b95ec87eb3a7474883f51d1e1ec475395c323b210621fac2df00da584427780c103c2405c75385110a2e3a7c7518091087a) (q (ReplayFast.packedGroup 6 0x3e5c1b28f2690431a7c62b48198d3e3152408c69f1ac1201e35089988c6311bc31848038cd61c0486547eb86ae49aa3f4c50509911f3e08687868f8b017c02d81c28f7f479c8044593874a16c40a585550de214fc2a085928f732f0c5e8458b906e162a3dbc69b05ae14447c947b5993e35523d8c5d729451ebe043868305351eb601b82b305fa4c123d2c66f08111e861d294908f2f0aac1e982d68d8705343614795872a0e1a3c0d4e92796487423b94088ef34ec483493848ecb059419d93768e9f0f5c906439386660e4c0a3835c80ab017c02a818a8e930f7411b91be8d87090c0024645a5fa19142bc857b19a91ae604c807306024eb235bcab719cd1a3604c850f24f1191697e86451a21193e29590308c8b4bf42bb8cdc82e73cec78b81731d09174e65e86a51a6517262df8d248b4f1b0c36886cd1fad1666350869f1975165668285c51a55163634f8d3689fb34b4a188d4089f71a7c68d44bba03a1a5a25bcacb09031a84545442f955a103e34f8ab087db0fb455d8a990ad22a9a1fac3f51e0e05e473c43f582ee05d473a43ed87da50ec54843ed8aea4d1a1e6c6e90de20e1a1e0c08b05ba0ae484543b58df6539a1c7c46d2a610dfe373922c86f714e42c6437987be48421bbc4c70d290da61b4856120dd0dbea9c90df05421e840c94305822245ba151caed0d46301a12ac1e50bc10936155869a8407130434d41e188d2155a0cac6ef0dce0e120c7c23b2641060e27a81d11075056e181927c82af01bca4a40c194a629bc1f583f114c502ee27a80ed09a216240c987a5214e20443b984b70012027a03cc3d7071d01de35f85110d3500ee25e91de801b138494b4003800601dc0818e9505c23a6416e8e9305c63a9c16f8e91018a003474e803b0ec21d3cafd403b80ee040c74a800305be3a44aed95f4801b000c1708e9905ba3a4c1718ea705be3a44ae5901a80070f0403b80e70f8a39c4001803b24e213d427b800d1d463a9c74884fd1d2e562474c403b80060d8c01d8e9101860f04745807701ce1f147389273213500ee03b9271001b003474e87c51ce213d427b8ea31d4e1964217400d86f601da002c3352885000e0ca8003060a1d843ff87b707823a2c0e38e8d00f2055c748818f1d2a00141bc837f001a3a7401d8e8f24a23a4c10c8202807701dc93883c11d16032c06480c11b120a8c8da8e9a801b01dc93883c11d16073c75181c71d1a1f147388d89085e1664329400580ee000c18287610f6e0f0474581c71d1a01e40ab8e91031e3a5407380cf0f8a39c40f0800d1d260014afa400d83ee491a002c20b21e9000e03c81571d22000c0c78e9507823a2c03b80e70f8a39c4033908900760014021804121563a6c747836306ed000e1e08e8b00ee039c06787c51ce203040f08d89011e024404680bb000600347498e9f1d1a01ec1e18761210e1e3c2ca815b083a460a0abc0791d2e10843e28e7103c20954747820900ee039c0678079076a1d84851824f06c6055c3db818f1d2a43d4749825107823a2c0c19247049a071c746415784aa3a3c10483b50ec2428c1278e9700f201dc07387c51ce2019c0ab883b08420dba1dac2551d1e1f147388041076909561e087c51ce249cc12a436f811e02340078e931d1a4bcc127425580ee039c0c78e9504aa10443b2830484ab063c74a807907823a2c03b80cf0f8a39c40f0818304aa071c0e78e8d1d4649c418287610ed6428c40d836f1d3a570c753917306c6102c8938a7c86df01dc1e08e8b24e2073c75181c71d1a01e406880cb01921f1473880c106de3a6c64386d30d96174c740436f80c6110c01c820704a218cc8b6430580ee039c3e293c484ab01dc07387c51ce2019c41d8f3083070f04745807701ce1f14738808f011a02ec7498e8d25e6426a03cc077030601dc07387c51ce2019c1e08e8b1d32073403c90c521b220ec3b082551d220d943f3425584aa0f047458e99039a1f14738806700ee039c03c883b0ec20c1474d836f007601047478377842201dc06780cb01921f1473880c104ce18cc01c94ad08863a7c4358e9c86df0f047458e99039a1f14738806700ee039c03c883b0ec20f3203cce9907823a2c03b80cb0182023c048800f1d263a7c03c8e8f04264b6474d83050ec2428c16995b91d210c1603b87c51ce2095c938407987823a6403b80e70f8a39c403c84fd1d2101e603b8e9904aa49c43e28e71011e3a4c1e08e8b201605dc31987c51ce2004400683c11d16073403b80e700f20ddc3b087690ffe202c3e48e972c4609e47538ea50d92428492642559d320954748830506de3a6c060808f1d2608640488e9f00ee032c96c8e8f001a0d8c1e08e8b039a039c3e28e7124e60dda1e6c7c51ce20ed603b80e700f90dde0ad909900f10dbe03b8183060a024474f808f1d2600341e08e8b039a01dc938836307823a2c03b80e701a236241da878f02b605c474b836f06ee0f343b4876b0f92206c13c8ea50da6574c18a851f0626179420884cb056a4074802869308a21bca1e6c7c504ae39c21dac7c51ce21d8412b430587823a2c0e6807701ce1f14738806710761d841da830504ae3a6a1dad27100ed0c161e08e8b039a1f14738807701ce032c06480c11b123a5c1b7837705463a3c020910c85470844929425587823a2c74c81cd00ee039c3e28e712592) (ReplayFast.packedGroup 6 0x23140fa8f349e6f11bc74e4f3591160ebc2a494ee93bf1a0c25748c5918a4bbc44549458d5a1de2462c9d3118a273c4ef937d25c923161d4870512ba19b438d88690fe61a7c4e486a3118a104c1f291971289246605a807a922b0e9444543a98752247479a8937126224642958914923301d403784ab0ad6246423689149e6b0ebc4454cd581ba036c03a80710d5a1afc79a43a9923a222c1d6856f126e0ea441c49f5917e1a9c4d54965846e0a42445c07500de259479b8cd513ea12ac29588a10d42222a4fac9651e6e27d4491888c99ab3cdc1d689651faa33544514f379e6e07d41d689f523064bfa48ac6a112293cde4fa8fd5230626da741d08f13b533562b7889093eb25944fa8575075a07d42b5889093eb3f544b2854913ae228c0fa94ee92cb01c40378027003605c48eb89650a92476a4b2c1711faa036406589f5136e28cc1028965126e3a0c4eb496580e601c466a896514413a0e4ae80db01b20d8c1f5840d1e8127d68eb91e501b603644fa8363081a25742b9807100de276c74183eb02ee3cda4fac9f50ae624724fac0d9019605c4038820500e63354510908508e615cc4fa51e582e201c403780270036476e0aa83f4a3b31a7c51451d79faa47644eb8fd523ae47642b689b6a3b3475c4cfc5790ae6267a8ebc07100de05441fa51c982a20f7c2ab86f106b5460e0a291829e8301c47a091c18ac63cda7a0c07500e601c47a04fd58d16470279acf350ac63f528e0c0d901961c9c10291c100e201bca004f41aa323d028e0c727107125d62fd941092df01cc0388f3e92bb25d403a806f0d3e25bc34484af08de25728ddc4731d3946e696286ed246546be094855a92bb1a844ae519d85620f2a830c061282d331e15589d107921bbc19d81e5220248025a8d45314290e8e5a886a9198d052e0a583a320c2460e0378071031541860a5874f23fe1bc42ab83a320c20ce48c186f925b2232437786eb0de2086e34a869b05fa086a8c1c33723fd45ee34284730e3e1cac91a5177a8922cbc2b58b22a1b700d401390a722ee46fa5cfc09526a92e565ca90db173d45be394872f0bed3b968b78eed01e63b928b7c0eb01da3f3a008d52700224b32760c08b01223b022cbc5970a1e11428b6d61902b945ae6a38d190ad233ca8b4c0d3125e102a8b3c5010911454e8088558a29f0fc461443ed8c8a0fb27fac5610ac63fd28a1c54d009a117a899c5450a8600e2898cc1919360f9462f512189ee1b2c290511f8206108c193511d83b217da7ebc6051fae298a390c6870e41354612685112401348e18394bc85cb404c6a88d230ad233ea106c20d05ca0a8288cc61305521a5a884d00b0d2d441e1e9958291930f7446450fd8ad651e2613c0f3184d43d604b9330a1db023488c50dd8ac2344286dcbaf0b962e5a86ad3cf1a913fc637c91a69fc70f3c1e24bfb80ae11fa52fcff11fc63eb252ccb530d3e2d6a52bca5717f6297c2b58a5897f715b42bc8bfa94af295c5f2857317e1432e6b38d690cd2358285cc40727de482285bcb5916b619a45a940d781ae13142d185a523361bb434e50ab880e3f6a854c08f05ba431276dc08f01163b6a4e1c2ab1385429e1c89248a1431bc429f8541288e0de284fd39f26ad426e2af85611e81426637586ef0cbd425e84b8cc90d522d4a84bc6a726b9424e2888f8aa1230aa430994d8a1130aa410f49a5831a2692435c86b0829421e34f8c908fc31f842c750718d3e31aa836c69f0ba541a634f9004a0b31a7c61d50498d3e31ba80dc3e7203526964d28414a04f14442644f099cee05dc784501b882a43b4875501798661a9462950058d4a31927ebc6bd23bd2dd6116823900712d7e1f583e716bd2db65b68b749f8f0f94a904fc58d3e2e0a7decd510aee33ea7cdc69f15853e4e3028f878d0e4d3a543ca870d3e2a227aec6930de52bfe80582670602270a1b6c36d080d2bc65788afe9eb31a946af4f2f8d4232da6a1c3f121c9052664f8d42827304e40a4803894fb041453e42d385d60b4a793c0eb2a493c860ec91b89e0f13dc899419183920642766c4cd29c93a9e27991949d4b0ebc9ee441981321062751c10723613a861d295909d3f183ca944e9d8c0a4f9a74dd5572acd3a6601e95329d2f05fca894e9585ea427a4fdc50513f53a4e0ba92a89d23157c8e4402580620092747c5ab24353a36045951a8353076c0d44e8b8d0e47022d8c5b10ab51dfe1ea877e9d030cfca4f4e7989ee50f273ac5b9273939c607791ea804b00740124d89867a4f4a6aac6950d3614549974a6194c20a62695c05f20e134460e3952c9a0b0f541f094b8884b077492e441b8836109439a4ce781d642dc04e4cd58dd24c7a643c1d10e6e3b32633c5b10e7e17da62bc14f027a4c4260ec3e5156d305e3ec8366980f12cc8b684b097a311d42ab426584ca087a391c73f0e452ade1988f5495531c241f390f324d21cf23c0c6890f012a463568408913f227c376954495170ebc3934a7d8a16056a08fc11f068929be66f85791551298e34d869514a70bf435f4a058206081243cc6ad26ae21e4320436b82b20daa496c2b1043d22c617f826690db1a1c8fe486ba0da0d9a42ec33110b1216e42d85750d161a2434f8b5290b71a2434f8b2490a7012422d9517013d213610186ed23dd06560ca865e906f0f9c87248339f0a)))) (q (q (ReplayFast.packedGroup 6 0x1d6c216875b00ea01bc01383ad00520a04257402981960f6c3ad831f0822036c039807100520d8481f8f8505663e2421181ab1f2e20cc1f98f56875b032c013822107b60d8437d875b086648fa013c01b113a01e401381550eb6032c18f807100de0fd44a04079819601e41d691c902e50eb603c875b00ea01bc14584ae80f316e437c80cb0eb610a423680cb00f205ce0fd883880f31d6c06583db01ba01d4039807100de054403c836111b207ec140932308460eb4946888702e626fc49c875b050201cc03888811e7d221e44e88a3113225bc4434899913a032c45083a100e601bc333866f052e08fc44c48ad8872116a453c4391e7122760f980ca910308fc44e888113622276335866f143d220611f8a0e8eb71d6c45388388eb71d6c44080cb07ae1bec2f648819102032c1d0875b113a12848e4489d80de032c1d08073052208fc44e8b51075a01bc06583a100e60a4411f88ac8eb7229c3ad88dd019601d403783ad09621a2445a814b0af6470a45ac68901960e8444e83ad0aea27d2456c5751e552206065807300de0e8414c475b8eb601d4037896b09611d6e46e875b019601cc038806f11020e549c9829905220f8c1fb86670d121a0c11088ad141e286c5488a0a915b1a7c4aa8a1f065a200a440c88100e601bc8ea8295047642fa440c0cb11020e5445686a312612206039806f003600a414c82910d12091a3adc8dd00ea01bc258868900de01d4255870511c6218483d832b116a11b4440875b1e69220619580cb00e601bc00d8029048e0a441d588f5276622fc2bc8880916b01bc03a84b10d061c14471886120f651f42dc88f91172283c45a8a0a91f31be40658f23107122e69d986a5117123d64d594371131238e03a806f0e36199c25848dd92b201d4039806f0d1212b414a846f0476266435488e2914f07ec065437982a20de43788556912322441af489d819601cc037831f12c922463789318911b16ac911488ba59e1ba498c488587aa4b42403d0a30ec247822a7c4f309050ea62c284c881b308dc1bc40cb8a9e032c06c86890d06285206cc683143d032e403807300ea19841d4895d01ba036c06c80cb00e201bc8c592ab0e2a103444288a3146624dc4eb84b107d6056484d8f211e8922161d480db00ea01cc33080dd23162214450857313a5221638a807300ea198435583a900de22144458891211e12bc4cf87a508e62722445c3a900ea01bc2b9856b111a248c2574885914e15cc4ed481d847e27f2403c54f143e01d403784af0752227440389af0ada273a403c4731201153e442854f100e257440e8a1b141e253c49383eb213d2076442854f1116207446e488b873a222a40ec8850a9e036c31980dd0d7e222c47a83a7103923d6039807111ea23e4796863f1ea123e606d80d9081a01bc0bb85631d063a1a47ac07500e601c40378e8902ee49ba40ec0db01b2103431980dd0d7e257403a8669145e242c498870706560fac43586371039237606d80d9081a18cc06e86bf0752257445088a7110e19a435683eb1ff9153e403854f12b12216403854f0d162562403c6890a9e01d403784af08e611bc46e880700ea01bc257847311ba01bc03a84b1095e11bc06580dd0a624b3c38986e712ba11cc1d4888b01b601cc1d3934f064e0a5411088f511f215b44538887128a221247cc0cb01b60c9c31989bb12c2335247ac8f913b6251448e48dd875222844d9856d13a523167fe8fb7103b18e47fc454f918a1a242a7881d116b19b431980dd01b6286c35f86ad116a2722462c54f103a01d403784af0d46231446e88f5120311b44c548f58af226aa46ec54f103a1a8c462807500de12bc239899e918b0ea444c89f9110120761d4807500de22845078689095e11cc2bc89b28a9f222c03a806f20e6218443487dd0fe61a7c462854f11ea0e4449884af05160a144ae86a711ba4c041ee93a912a9153e352907310c2207483d890108ae242c2a7899308da26ca2a7c12d0a9d240603a806f0956264c295883891eb19ac2fd907310c220f434f84570c461a9c11088690fe621843ee888b12ba0e4449888dd07ba4ea44aa82ab2a8d231645083a991160e6c1d448b580ea01c439c855f0ac23d223e9cff51e890ea63e98221118a0ea444583a5075e22d448089ab136e23d44d9866f219124061d488c50fa622d44458285075e0e94110807500de12bc236890312021aac4ae934b0ef228bc34f8a1a9207256451489150d3e19b486489029453287c50ac69f141522d644583a5050a088411d8a1500ea01bc45a4a1592ba23d44b093c3137526c63368a0a92b3256451447d391160ebc46287d3136223141d4895d01ba032c03a806f0e0a3f5450a942d03ea14c47a084b0942b1c144d98a150e3619bc33689ab031e26ba50aca1512b93f5644592f112ba26c41d4870500e601bc14a8f418cce4da250ac8690fe6105a4d8cf4125a607d41d689b10ade4faa4d8c8c51e8225842dc814513621c6450a496192c222fa50aca1511160ebc8ec4a1591160ebc50a4f41860e3cd4039806f052a1a2448a898b8d3e262a48aca0f0d4a264a462c9151189262e350898a9e6b0f844f449158aea07d41d648c591160ebc46289151e6a0c1c44592d511c61a2414283e1142a1a944f489989e6b231444583af060e01cc51492d511c6550c11d8958918b) (ReplayFast.packedGroup 6 0x4df4226856b28ea1aa45404f958272199c8d68605269e3e54594846f0d52329a7cac1390cce46b4302934f08de15ac59a86a919653e262da874320a93d5e11f91be99ef557467b4f51aac233a42bd8a969a130904118803887fb0ff41c1411b823634227a4c0cf01c614c27a2c1050a613d06043839b05353cfe01490a69e7315d42b58cac96e32dc41f38b7887ff11cc9ec4397872e0ffc0b2838298ef33b42b78cde816f02dc63b856b18d13cb608c818a9e5707748a84cd988f248c4aa24cc7998e553c66b4a959e5633642b98a949e5715e42b58aa2910b481c4424cd5956a15d45494cc588ca240262cc5a90e692e7e86a8d2896eb3d7c1c14a9b843a1a62537c0cd284d259623a84b300a6156a4a0c59f0e5e1bca30bd40f19c9164e200840301c904fe0a9813e871329bc2b58573153506562328038827306540fd83890cde25043358d1d027215cc5634139871219bc4a0866b192a347438c819523322e7c67b859328de185c62c8cc51a7235942e581390dd21a945ba46178cd619bc68e94730e32331469c85390c2e21d44b28d64998b485c6624b9f92820e24337866b0ad634724b2c5cb258125064a081fb032925061318715032a0e24337894103ea2a942bc8cdb12ca1aac3378c7b28e634945cf8cd507c63a269cf873a973f19bc6928c7b28ba310a4a0ce89071219bc5cf89411d6715cc527494187121c0c13187150cde4664a2290fd0ae625044b28a7915621aac29c8eb327c62b32759c87510fa1fcc30b8a6d240e335230bd07b065a438c30b88589d1307d40ca4cc58d4a33126a5c51705ee03920cac3890cd619bc0ca8d4b0ade3472743c6a716ad3a0e2dc86f111ea39d623a921e9b13336c2bc8aa492cb16e413187152332199c32f86ed12ca15520cac195071235563378d2f9a5e343c2b98ab89a5f15ec2b78aa4832b07cc1cd8667010e56a41318195052e1c5462b9199288a262c8164d2b8af22b02226c087073646643338c57052e255401c844d095d04fe09f80388273021c1cd91990cce1d94695825f04b620cc914847508ca1dd409c93189a570a64994830707c6104c934907e998f15cc2b58a92832b1c5417a82f70329315e19f94dc9553438c92090f287132aa41c48c570cda345433681f50ae62afa554caa918af345c62b857315812aa61c481fb0712331c0fa8aa92332199c6958573195e11b41c7852b210a12a40a7877509223a7c44e4d2b8ae6335a554c2630e2a46645498ac5154229dc37f944512822ab42e58aa914d633541f1873d10fa1fcc9bd4aa98b961b3c55449418df214f44a08d89029e2402663c579198d335619d8cc11e79331e62b856b1541315e0fa8389871235149d78c5719c93306a5b838c98af51343508cc0973f1c5476a83df0666466486d839104c652a24a0c6f90a7a155c23a84650c1625021c4c3890ade345a1c4c389173d30ae09e801a871330aca2582630712315c64c85750ade483c66b4c578cce021c74a95a887130e24615c39b28950e261c48b9f8cda15bc68a4389a896098c38a833b0712058c8cc8667288a021c14b898b0ade2e7a1fbc3f7072a4eaa5edce8129510e4e11e8392973f1a8c5984b558d462d525bad08518692d463518ada968f35143518b46956f0f4ca784a7d8de24e52519c1290aad28be36786c127bd28a615583c88d870cd436189d1033a15724c9c1512b4e264c98c489782b2225a4d8d5a71361287e35d86bd01c9286e35d8f950a1a477a50ac5392add283e3ba855494170c6419080e493eb03c48f549db83aa05b24ebc1990645274e2dc89730aaa15044e7cd2f038527260a894b2937f4ec411089b693770f948698ab6936f4f0479a41e78316079c0b7443387c210ca4d9d4b727d126c62dc81511326155249cc3251271006e00d9152935f006c87a49ab80362e7a4cfc01b2265266600d8d2a9327006c850498b80362dd209cc01b0271035e00d80d692df006c85c496b803635524b2c01b18ad258600d8a7c884b006c21245938036164a346c01b0d19257600d931092b3006c85949558036494a4a7c01b25b1049600d812482b7006c0ad494580364fda4a0c01b17b5182600d86088bbf006c2ef4939803644d249bc01b264924c600d9534924f006c9ff432380360c8a491c01b2161247600d94f4922b006ca71478180361e023bfc01b0efd07c600d81f09217006ca5649038036467a480c01b292923e600d949a91eb006c61548e380364e1a46ec01b27dd236600d8e7488ef006c23b48bf80363aca45cc01b215d22d600d927a9147006c8db48a1803647c244ec01b2425226600d9136910f006c8cd48818036450241cc01b2271039600d80e49067006c80c4039803600e23bac01b20211d6ea5b83868abb01d4900437386e653fa234c29d0d2d10ce05782d68853104c14e830714110fce1e98cc6875b0aac9e6824c853f52ec0b9c0f9064d036e06d83c323dd037628b85e081b7130410186990c164642065c01b22664c4c01c409d80ea1bca03cc20724a901d600d900080e7006ca3340718146441a037c4690ab900ae02382bb041602743ba829e8053006c0a6949c804f04540b4401b803648f4065401b819607ec3ad8029004e037403a806f00361a24237928d0961006e065875b004e01e4015801b08fe16ec215402981961bec0b940278196)) (q (ReplayFast.packedGroup 6 0x41dc09b91bf045e0e640a5814703fa00e41aec9a11372280c2b489d883fb0f5c03991bf045e0e8483b87491256021c0fe835d203a414c5ba829886bb01cc30892f90e920d4e93383a283fb1844a22831d058a4832039c1fd1256239c1ae83a107ae0d84464814700e648b490d83a283fb24ac0a383d711ce01cc3088037010e0e843d7823706a607f432d843520a643349338f452422112c22284aa8cb7021c3da43538f5e0d4c11b892b028e0f5c4738073010e0e8437d87410f6a48b422284530cb61c5a3dac611064a09a414082c5209a1a6c24784450f6a12b2826c035006e0c7491147af9256021c1eb83a1209a0c7c3d7908f05214136473904d0dd61bc4495814707ae01cc3088037010e1bec10d921b0896111425784ab0d0649c67a49242925707ec4954b178af229fa495c3a1162e0f5c1ad86eb125641541f64b7584de2dd2934c4a9050e12aa66acf510d3e335281ec61123ea40f435f5267897e1a6a58bc151162d1a76308869ca45b184434a869b05fa48b292ec0850531318e63185a0a4b7123c894940c8cb71a0c14c865b095d3ef67de8acaa4ab39f41d152538d461a7c5a7524d999e1a946ae524988b233ea923c23f07453fd6337866d1a7b2afc2bc8cee962f48f41f643a387461a8c350869f162d0e8e1d186a50d4e2c6a5cfcb9f0b2a19a49cb8ff48b2b165469e85bf1a412e7e6a78669173d353e2ca8d4e9fdf13f47f75151824a256434a4a5994b2349e3518c9f8d4e35723dac03512ba19848a8850b097e14c20a4cc9f0f6a05242df8d26a4870acc9065241aa16111426185310951400635186a715813ff6377920c84874ff438d4233a00208cc1218ffca47f3e2c5314131821604c4a555235855e26aa918cac10ae6345a916d2770d35488e16291fea43f1bac10d4cb5996a334c2e58cbea43b16dc275521b813212fc03952119206484290cc1771e513f9690c86370c723f9290ccfa50c6a3eba90ac90b0d35484e0788080a423414c34d520d80ee1a5a904c2fd056547fe8fa902300ee184481e51f58d2e1a6404c8074a3e33e1476882bb1f39343e38a912a8b93346469a85cb1ac113f62e48d0f1aa6172c27e45c9a862172427e50cd81c643328f4c68b0e4d20fe41f871aa3b7476c63551e58d06542a8edc56b18f14766a8584e4980b30145f5424587e24d5a11ad2e708f208d4122801aa3af1a7c642515d8a6a45728eac5352775470e67a856b1a35462e3bf918b00713286652856f194146de078807a97132e5c5c3856f1711467ea8584aa91231da43e483168b633424990413f8b6204fc119889096072c0c3518c7aa3370f9490a518b833a075c4b75183a236242ca4951698e021d725b8cb71175d0bce1798266947329dc3538a38a2a71a8c5885141966644863518d1c94e703a4539435d8d120d72316c6890c591b0e49786c2a1b70f7c86d511f81e6448282ad5a720a9046e2a8811a875b0f4c1d6437f8d0a0dfa790c2f5223d3b060828f208f6f023476041e18a7e07821b4c70906d11df6036877c8ea71edc34b406b80d61d4a114c03d04510f0607583c082af1404abc405780ae055a4a2c093128929ce0248a72905f072c41747e780861efa3e7c1790f9d1cce16f87e68177072c05d46098e66182254aca95291d30de287956a8f0f05e43c34927a7e6249a534c3d32281299e533856b0af229a2533ca670ae630da608c69f1821454622a86e90cc5450652a93c6a273018423f5137827e28825a6c71919aa1a9c5a649ef87be27ba89ac0d522d144ce11e806106c10de63658ffa80e70e9447c8072827f11d4232813f0eea4c620cac8b90789036606c83791ce60cdc23a8194a17f512ca274a7f94fe15cc650491da85a42fa039c91d006601ca1aec23f0c5a0e941ae81370f0135966af866b1ac943f60d092088c5b1bbc19b833908ee18b287ac2cd24853626647866b1929344e68b866b1a391d3eac68ac0828f08f40a3874e8f5f0e9418f82370f5d2fa687e8d8888bf117c6898be888bf15d42b78be4803300643fe845e982704e4606866b18252e5e2ba856b172d3ace7598b98a1ab33c42b58d16a17f404c3378616a1730b7c95950b383ba4402858d397173d42be98e93272143066415780e4a11f402c1684d138ad62fda63bcc770aea344a83fc4b10966123c23f41a5834a41fc2d186f1298541fe0d285a4961b20c43384ae395c62c32550c66b1541185e9d786168b2b16542e193708d6f1adc3358cd59792335282ac15107be47241ad847508ca23e280cc145241e15040f35011a00208f41178ffca0030f7c8e28361029a23e27fec3df005223e41ad4c878a06321a7fcc6a9148d1e8611f87a09feb34dc2df8d1a9fab1bfc39d4fb7820a26aa7cbc1152bbd3e561f0921897070344193444d85ee0a621b8c29b06e20a5209cc44d02722c663338b18964f199c8d64b1988e646b247ac6a91705113609c86671f2a19b42268605269e2c642bc88f4963304e43338605269e11349be857902e215cca3a86a91941113658c8f950cda04e43338605269e113447ac6a3164d113633391fd04824f2c302934f235a1bdc8cc871504c6458422188f5089a28f63518a3c96333e547cb81390cce46b4302934f0cda11bc35186a116313e5e09c866723fa09049e58605269e46b437b91990e2a098c8b0844311ea) (q (ReplayFast.packedGroup 6 0x303a1afd55b1ac50d4e11e83dd046e00c41d3800502a201cc9fe835302961c6c43088690fba1fcc1af8c61193a4ea460d435f86be208438d88690fe621843ee93a918210d7e34f8c9286a705449fe823d07ba08dc002807300620e9c1d2835f074e0e940398cf707420d4c38d88690fe652941d28c3b0af229b21d0cd8917b230a46378c8f0e364a9c1f883310bf6217c35588710dba40142de8535237232121afc35f0cda1ab4204869f15e10d7e1af93fd0e36218443487dd0fe60e8434f8c0b275231421d0c69f191908f601883a714b200c41d3800502a201cc1d2823d06f307f45aa8d5e86bf0d4c3378d3c847b0d7c9fe871b10be40545708409047a096634f86a7148e15e4594423d86720ed49ab8d2a800b00c41d3825907a224bc03986fb047a001219ccb4f0d46355a11ec259066a0f44497807300620e9c37d8357029a04ec03a823d067200a21afcff506a71d3c2bc8d3686730d4c3a28f910745096619a8073046e0aac980831914d108f649682b104b207720fec6a70d3e2d720a8c03107be054411e8237131e03640fe4337913a14c20fec3df131e08dc1af81fd0d7a1a0c3758a1b074a0e9c159c89d07d907f619c83370dd608dc30586830cbe07f4138803901521e9211ec3df00620e9c039823d13260e8211ec031074e0e944644005800a08bc11e83a31f22462c159874486ab041c1b041dd878a10341e281dd079505461bc803106ae054414481b70f4905461bc898f00620d441ab869d0052123c37d814d06aa0544305868320fe12bc22384450d2a1aec3288295141607ac946437987460d560a8803106aa0d441ab860b0d060e941d380730df616ec39a898f0e8a0acc014825d043e24b434e8407053a14ac2248b3714ae29c45018a6717d2239c24683790fb5239e663866f17d1232659b86a311532fa463e48a5a02a50123d2c3dd05b11a76305825d2111195e1f58d6080630f7c018462d968e1836353869f1695150e0a988e688c7184c11f4361a9760c9a1adc07704b2087a11fcb8300e904064cf85a0806300c481f823f02020cd4905835a80630404a2a8361241600c408084632022235c45244638e2e471411f920b0df644a422989b107450d8608081f50dde5654808802308c608dc1b0924688c70404a2a86ef2b2a18b437780312b2a404408082b313de01cc4958449152a2fa41c486ad091900c60808031066a482cad2835b925e40441a9c3a30567118c25f852b2b6900c60189199202100c6247860d0d0600c490591c52b4a08bc1ad826d0cc21af4159835286b71834341803106b604ec8e2823d045e482c03986fb0d3a4074306925b095e195c2a1469d85323594162921524d1150e222869c89872b2c3518a48806300c44c790108063123c341959f26460c0401881010d762272246cbe9198e1e941c4444993b22f321acc1a10b5e150c26385a4836b038c9cc4101820240fc11f892f066a404490581b5260a0e8a0dac101125e0cd490594b3207e08fc03986fb0892305c1ac83c7215e06d40d9850b24a911269ee8448889f28f454b444982020cd491c89c907d906d60da83c686b3456c1819398820301cc0809011028616ec610410186b24c1408043b599de33d43568cf082030d640808449089e1a520e0c6370c6a3ec2080c3590c221a543088359020207041da848d010a4902246c445006e12b4179823709190ed6345810083831a049ba4101888a130c0e084a9095e040429841c1888a01cc3a284c3115208dc46483b503820b64146928d095522a622288a907451236308803724e10d660398359089212342dd81432022110c4d8448d891a4044610d29b1149050e0a193f0915308fc1f4448d86b21156227848f0919112604c844b20210d66224835908aa26c42319011115250d24d8c5bb29be52043d6d0110c221e863d6926688ab01cc1ac8745203d11261ac8099097e40421acc9b106b248e4375943486b326c474587a120aa1154899847f006e111c2248359046e353c11b86fb0e22086a1acc9b10d160d64375872493eb01044fa48c3989e322c1f28c0888ab1a2c0398c21238a0d6c117823d0276230c22a86e9241631143318d4f94c6038c9214c45a03a1a6a461c8c327e2257222ac6fb08aa1bcc4549010984301cc37886ef08aa4fc48084c17819e034435f48c380ea1a3c46149b193621e8491c86f11d421bbc37d921e936326c41f647a1982e3a843d083a2982f305c90586eb286a305c464823700e61a443a282d703820ed23dcc7b91889305e60b92472389305e37594350132404422291c907d92f0e385873b182e21da3dcc7b907e22f0c6104811902235a22cac5951a9d35963308ea305311236225848d14c5356e34f86a5199d34deaaa8cfa98ff31fca4483e707d62f02179c29b05e60a5a5cfc26d0cc52e0e04b88c381aa40f2452c8c311492dd634d92090d290e863a283a0950f40048ab8a4694071a8c63e49d994e2295c1f583888297052c86549b98d3e3d424d0c669159524ae92686a10d3e3322473c775226d1ed654386a10d4a2b023d7c6a50d3e2f8a32dc0e317050d8619a88f90f5a0d821ebc0df019a0c9a1d0cff107450d86377926711f101ce0398201125507f624786832b3d01ce495941d00e5052e6b2866d0cde356a0a3d0fb1a6d04de5cf84fc80e724ac1eb83a100e6) (ReplayFast.packedGroup 6 0xe9611682391856262a156d0ff1d31050e0a180b7855a50b41a883a5016e1c6a1d2c6ff170102de43487f310c241ec05b8b89137e117a06ec3d517d21bb406e4351800a07da065c5af177a032a191c52d210107de0fd81f31aaa07da156d42d06a107de4968bc508da07da0fec50b0d2907de0fb81e9125a16ec0fe94812236537c28289590646086e1538a0883fb2f1437c892d0b760f6c30a81fd1f221074218959304361bb430893951651086e37c85bb083a564c21581f703d20f6c3a48c0b18121a4425f8fe314fa249a0fec92d03fa11b45e241fd925a2f142dd855b110624b40fd8c2310c207dc0f48bc50df216ec1ed813d029e06dc39a8075074a48742d684ed096a25640fe82ad1d3e47d410d86ab0a66209c39c86a7145a45142348af8942b1a7c27e421b8e321c5c611885f04364a5426091f503fa1aac39c8b950d4e2852614c7750139308614784a8978b24b46108bc4984743ac38d8b818e0a2e02610c3db0b7607cca308c1b83ee07a418f8a09054e039425e85252925275e4eb910698234c1434b82b10071302e50f8748981316ec34d82b11262402cada94f705220a4c25284a709c92fa6260946c942b451450a47498d2e1a54157874881bb16ec26092c52672069406e4bc583f60d424e7c6a322ed114653f89cf05961a6c34b851108a124b656990eb10c20f6c5c1831f0fba18543d78a5721920884980892d05a12ca6594877e970718541d14b81981215bc5fe4b5582b62d3e45f86969693115c31149459fee18fc7da40ad87a60aac980879715f6024c05688dd124e06d44a24b478d3e2e8a597c797161e02b446e4aed85560772516caed145a2baa594c2b1124d28565a48aed165e285459d4add8d3e1a9c56e4b1d8d56233a06dc4c1049a0eb437680da88d343ac43087dd254e54e43558468925b0a744964b178ec601fa307c3410c1d2c4e19d8b0fa3f641e49804b098d462b5a0a1c6a702850d6e09c835a94cf295c533421f855a087a533cbb30d422e02496ca6715a5031e18080c68c1f184c49642658c1e099257dc61124cd01be29f806e86ff0dfc8bd4af5800a550a579d3ed03e1031e28a80c695cb0bbc64340cb9486032a06dc0db26712b860718fd681af034406b405788ca015a4a2c0f912892b4e352869f19a129fe1268d51099129a6a6185e094cf1ebc34f9539202d275e15583ad225a2adc28889d694ab0aac9008a55143e483252bc6a51f89290e04a80990b4528fe2fd91d4947b0dd414d45d58baa13147474a3b9476454c6594a3b8d521a8459a4a03954a1a8c51f49ef84b624b24eccd1d0d4232c24e4c5b9003e053c4e74265867a09924d8ca7f162e15ac540492f8dee3e22199c92f0665264e0ce941892bb001446448f5894217da464c8c911ea2b72497c6a30d422b92473c6a10d462c52464c6a10d462b4a3a9c3d305561d4a461c1d502dd08fe50f823e90e31cd40fa874490bb1d0c62c484d8cce47f2410c5a90b41207622c8b3087230e4457a86a115f92066066941e90231a7c63247c585521d4a1a9ca590c5a0d443e2857506a51f1652c862d06a215d459246498c924bea3d2c7a50de51eb647184b08f4b087c3ba47a182864fd2106d127218e08323a4c4bd01c91236a8595d70d310f463e2940a874f016c87a43938726329c3548b2887271a8c3508b0e87231aa43518c3286672bbc3548be2847b1a94653414d8d4a1a7c6194143828615ec2b78a3e8287290c2b98b2e8277123458e86a116b501ce35486a3151100c63508b12800b0534018807307a200143a483911eae4f7452c4073847a00c4039813b000a0ccc38a8263276e343c1c98c5702ca44d4205895d06061a0c32f413b847a00c4039800506661c541318385295244d486d403182860e9c0188335207e52cc002906b02761e820a1c03107a200147ab87490f4900c600283910e92050c01847a5829a29623d0c713295209bc392474fa8f6301a018c23d00621d2440e83a28dbb2bcc6b0469d84b6097c921460da492333a2a1ccf30aee351a29ac6970d321844264448d8d521a8c667444993a206cc3cb43df91520f7634f8cc6829b20740a643b5876a1a847fc43b595121a8c51d43a580ea1e8401c4377a71e53542d0423fa3ea025c03a837700710536002823d28520534117ccc70d3e2fa20a6ced50009050e19991c5045e429c0a6813b0286235c11f87a11e7d0e8628b8a6286f3467c272414387be01cc2dd81430f590d6e606866d18150d4e3518cf086a31a7c30686a70aea2ca219cc3390d3e1a9c57e433995f61a8c629423d8722001211bc2370d460de211bcb0b0d3e2c220a9c8c3178a308a0a8cd31190104fe2369348800b207400240d98d462d62002c15100e600c41d386fb047a001452c83dd01b21d148d3892a81b34a6c1ee82371ce604fa002c23d000a08dc1ee929b01b104fe09f835102a6150c03a911905520d6a002c151000a01cc01883a506a60ce41d092310cd61a9c57e919b15dd0e8658583798d4e323a1a9c07302a2001419c93fd06f219b438d885f202a2b849ab43398672494c743423d800a05440398031074e08f411b835306be20445e683dd0e0e0e846ae8c9b183233ec62f85fb1ab60ed4206c7ef08290ed63ee885d2a72548429a829d031a213469f43a1a6ae21d443e87dd0fe6421c40c93a90d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x435c3b78ccc99f3040c7cf4ccd820a3ea407b8ed1230a3e8c74c84991cfd329e0828fa901ce147426884cd1da23e8c07c8ca71f3d1e0e3c18c1581ee3b4241ac1051f52447cae98faf182a3eb23c1c1051f523eac27a80e7011633347948069039e20ec3c18813106a147426584d11f4e17d42c285610ba133360828fa91f5613d407380d1019e032407e94f91cfe3e7c01e807d1f821dac26a881b1f46329eae98c97892e3eb262dce7f007a04147d484f52ad1308e5f48f9c982f1a447ce4c158c8e305a5ddc0271e212e2e6de87348a8b15148fe49558e1a0fac356929c8a8b130465843f3815e16b42a284c1258a446434c86ed0dde1b8437382a723de0fcc4aa82d896b3070c14e938c86bf0684155835e959300145c549a59e6a0c1c9b6488187ca0af23e2c99f293200e22a2c19f0a8a47ba33ec1d9140910a61f082d905a202a43e243ff844221321fcc30b27850fce2dd94931102167a1ecc3e10b760f6437b8735269a3e4c3a243d9917a16ec37b83e10e6a02bc2f6867d1cfa0a9c44e435f87e64cda06cc0d918b6358c3518b590d3e465c6ac431b87c2028cab642bd857a04a487387cd20f6433c3f78429230d0af62dd80af07c226940e140d99ace2eec06c90e320f61fbc18d40d9857a036464b835f16b20c2c6b1435f9ac60af411083071d0d0af606c8c9707ce104c55487ef04421f748c3829d057a2d642198e7486370364a528c9681b30fe41af8c5b01b20f641ff82a506362e541e443ff81b20d7c62d83f907fd238e471846923050ffe8fd82ab1ff90fe61af8c5b01b20fe46c48d590556308a1afcd6706be329c67c892f1a9a39cc60a83f106620ffc56488971a3d329e1af80d91d1634ec6b18ca719993a2e7398c1507e20d7c7458d4d29c221d43ee88272a724dcc14e84b523193a2e497835e9d0f3cd4666c6a11999036606c8d629ceb33343508d629ce70ff41af4d898d3e358a5ddc00517751b0e57691fb06061b0a6b2cbcd016e2bc24c7c98f143d3256180900b2419166e2cd9378824f1bb4377812697732eac3348ba697632ec434f8bb8946b1a8c51a49b993722ed24bac70112ea41ca22fc615027219ac1a8946f18263254195870508be21aa6adc71902720d441d84d57811e46a26a7c6c70a3d07de60c81f7181927be2c285d887fb27e430288bd072a34f44fe8781024208c419f816313de0ff269ec33b2b4207cc09041438286167a698c14f0ee934be83390e69a57434c7aa49d38fe210521b3c70b06ce521c83742159d4a1a041bf86e9259e16e438f872d13a6070c0cc8a05220e0e3c1d1411f842a047a687c6f3042e048c4a74cf780da024427c90c499a70b7c96e4ccf8d4e1e82662c14906a2051e0a390b11a352fa61098005048d06964e886ef049902961ea85af09822fa499c81a50dc61bb42f580a499634634570927688fb0f4c30289c3055611f457d892711ba0c0c5764ca78c0a080c96284c1054e2534a494ca181d642a2649c4f1099a2192646c03f23d5321e079908b221e0ad426580f487a31e3c3ff856709fe411c97642cf859e0f420a3d0b1028d1afea428c1726ce1afa2f1d0fd0bc51f4e84d87d2989f3c240bc81751cf52e6e62781c294fb532c8214a5188a61322507c12d1735253628586be8ab716dc2ad412183f604821ccc5af18c5096e37c8083141e096c190855482430e6409083ec8fcb29445244121824216e48e543218dd229f2090c39907da0484213894c82430e641ca87e5024232641c18f5f0aaa0fb2090c39907da0e543f28121079a096c190412187320fb41ca87e503aa05a40908f5f0aa931f6019801f048d31867d284ff1f55316609c8408813b049c04e4c578d0e5052629d22721ee0b52628c1fb07d9313e0e98a0490f31c1c43c4c458a16298a390c73f0e4130eea858e8e8e471c4c3914c2b95be1a8c5df43fd8d3a0ff49214c238c0a4832605c605258925ae286896a8cf31c4c33c92df2596180c37a826322c23a042218d088eb70cec3ad83c6981304b46784bdba97647fa200c4c70286032a190ce75043501c619d91fb13a210043088a55064201c24d9c02713651846308819d00ea262c054879697a33a0401c4b95835a0b5219ecb95043508b619e822c8aaf16e40a790610aad2f1625e95b4972b053c5e84b89a96e318a53ec6ed0de22f6a2adc06f120211ec0a7855a93732efc3348bba872f021c1318a7d072e0c944dc4b81867647ea22cccd308b233fa54dcc17236126e630589b8845b08b484841dfa4664b1410191ef14de077c4d74a7d8d0656a2516d2330982050a4f7c263276d272679c8ca0937f017c12349b98e2a098c3418a1f0cbd24de25e8a9a925b12f42c9491d867627ba46bd1f50d3614440ad48ada57222b23e2c2a9019511462dc814507c24f64a64920f08ea119437685410eea11443e248838152272212cc28d050e3cd2032c0a90472020c23a814f00c9086e6628936816f096405b852b11ae524c25e81eb0435096612c80b70e9311b435ac38f036e193a234c5bb01564d6a12cc25903ea02da10dc89d1416086a22fc2ef0d69029681c86950d3602944d74431833a0f2a0a1c3a10d2902de00280b70cde050c69743db897e00e20a1c615000a247405bc0b706a2050c9f883db00de16ec2369085071e0e940a7843305521dd21edc0b71371) (ReplayFast.packedGroup 6 0x3e8c073812902ea153479481d527f200ac2dd85af03623d6c0ad8fa71e9225620adc0191da2134c651858901f317647d5402b82e204a40ba8f2901ce07547dd8019296e070a00cc0171f5205c40db81ad037e06f4788802b0032132c26e84e31f4e3e8c21d80f91cfe12741c78fa502ea13e4aa58f290fee4fa43ff8a2325fa120a07cc1b702b500660db8f11003203e2028c3a7052d006601581ad1eb602340db8f11021a005c7d4817101ce014425184a7093a3e8c9fc8fad1f4a15340ba806d08723ca400c81d51f3e14c433b850b0d923eba015c1bd002e3ea46fc85ec802f005c0db8f11005603e202bc5111f4d00ae00b81b71e2200ac02b81751e5100ae00b81bf005637e40fd82c30856096e7d68411000a3e94279806d1f3e03cc369825b1f5e3f9433096070f861f2c423880b0ce2117c33a42c3802e06dc78881ad1eb60434046802b1f4a129434593f925fa047212dcf9f035a3d6c04681bd037e06dc33386d304b6109c7d081c905c2321a12dc2931f3e03cc7888f5b021a37e421a82cf2076132c7d581cb129d04ce2c48fa6823b01b425282871f463e1421c804d0a9a3a9c40087a7212a1d2c8a182230265015e00b81711d2e47a40ea81ad1eb606f40df81b700563e940498df902da096c5388057094a0a347d18f9f11520c34184875521823eaa02bc01702e2024c0df81b704b647a40028f1100563e946fc8fad027247442f88fab0abe283c66e402b802e05c46fc802b0932127c7d18fad036e3c440ba854d1e5207540d681bf27f206f402b8e970e4e05b4190813919ba43047d5882119c6172c67f4057802e05c4015849f036e12649fc81fb206a0fb2015c01701f206dc78840178586005c90c8e7e802f0f040eb8fa103b23eac0e98f5b05863ca40348057002e3e8c76880ed0116129413f8fad1f0a12642b08fa50c4a011c07691ed005604721e0c2c31e52015c00b8fa31da20f0490c8e7f094a3eb424c84191f420bd431744199f4a158c8cc881500d203b404581cd08323eac48a8faf1fca5884861916688333e94076808b0bce189420c8fa709a240aa312cfaf1fca1b1c57243c187060d8c7948e95076648640ba8e7f1e2206ac24c8f5b1f4a158c5eb42c380ae005c7d18f5f1e2203e40b881d502d200b40198df902da0c84a5b8f5f094a09fca0a81211d2e16d498c81c307c234148f88b3682b705e4788411b85ee144489f40f982f239fa02bcf9f002e3e8c00e84a5052603e479480171f4605d478884991f4a158c279806d01ce05c42528fad0da646640028ed103563d6c0e383c11f3a084c02b938b02362fec26588550141046e002811b0c4a11bc0ad8f510cee3ef407081d9294640cc91f40f9802e3e8c00e80e702e212947cf8fad0da6075407c8473058619de102903509cf3d447de42c388e6056e8f488a881f33b440b880171f4600742528fad23323d7c788804503aa12647d284f31f3e1b4c05084cb02d200cc02b89f2814303b4877809e803b39fc90c81791ebe3c4200bced109aa012422b8519002e028407c815b01323e9c273843b08b600142a4802d003a05c44798155025a3c420adce7f09aa03b440a82570ec61dac3b7881b0ef6213a07cc0171cfe3b443fe80f88143005c73f8f9f1da2333426a8771101e205c4278f0705723ebc7ce869129ca3e9a00bced1002e127c9128fa4802f3b4426a804901da3eb40ad827f1f0a187c00b8faf0d8e03fc40b87fb108a11842bc8676802f3eb40ad8ed104fe3e1430f84d5009202843d487fb2612455400b8fa704561a448f840a189aa012407687710586028240ac4f709ea3ebc48a8faa82b73eb476884d508ae03b47cf86d302b63d6c5dd88150a3d2eee28c84f309e213d47d28fa71f56112c2cd85bb09d9056e369919909aa03b40738815184e3c1c28f8fa71f5e13bc27a815b1f563e8434682fd03223e7240ac8150ede461200cc27f25063e147ce804f0c3e082c00c494f811a3eb47cf82930da6321c28f82e105ba20547d08f9d0f3a084c165916520a5214e26a8852906b00140aa40f98ed63a62073cc1501fa39fc066894f01ce3e8c41a80c901a203e406788b51f3e03f473f81051f5246ac94c87610ed60ae43fa881b1f3a44447d786911d9a3e9a073c8350192034407c80cf116a3e7c07e8e7f020a3ea45dd91ab25321dac15a82bf0572206c7c28f9d2222018c5f48faf0c4e1a4407384f11f4d2eee07e8e7f019a253e0b8921902f22eea41ac10509ae3ea2409c4991f491dee351851e823b204c7ce40ff89ee353a07cc1051f523eac2f380f881cf04147d480e71f5a3a64369925e81f33eac07c8fa501ee3b4407e80ff18b63e9a07fc0fd1cfe00f407f81051f5213d47e081031f3e03f473f808b00da04147d484f501ce033426a86911f463e7416e88350f7642b488290d70ef63e0c8d581cb1e5205c47ad811d02d120d615c82dd00da0a8492882071f0a253c6668ca10396073c7ad811d1e51204e3488fa681ff3ebc07f8cf88f0716147c540ff811601b40828fa909ea039c171911f102e204c86b883b21da03f40e78f5b1cfe3ca48d58171296d03e67d58783194e3e9c07f8ed101f2305a07fcfab0f06329c7d388351cfe03fc60bcf9f05c60b7460b8fae906b04147d484f519f220d440b8ccda1ae3a62653c1051f5213d46538817102a)) (q (ReplayFast.packedGroup 6 0x5c0088f11230a1dc43c480ed0a9a45d400a8852859f135c18641b19cfe3e1400b946b1f3d00ae0088f11021a1d843b1879b0ede064c07381cb03923eac7d0850f117e228c015417d8b0a17720bdc0111e22043427f80170abe20bc2c285dd1f460586748941b22e904ce410849309361ba432f405780ae126402b8fa91cfe03c40088f11007e179400b80e7092e01ec7d687610ed646643c7881b0266051427784f701ca11347d74145a332039c29095d30d8e3e7c0b08fae8267004478881d91f563a4c0ea8f2880af3e8c7d485e5002e04cc02b8fa300223c442a68017093e3eb43938a99235a50fc54941339cfe42ec3b584b31036324c8f28fa6817307540088f110a9a005c0fa816902da0424391917515321e2c09c87671f5a42ec24f8e7e80af127c914401180220c22029c4a31cfd00ae7ce90291f3d004600880531f4600ac0d581eb03f63d6c2138017038e015c2f78fab21ba1e443ce952b0b0a16242ee8fa680af39fc0748067011617947d480571f5a04cc05c84f3092e3e92099ce7f002e1d848d540b9838e005c3c7879b1076429493082db07de0d8c1d984051f41015e0e3803d01d2005c18691ab099613443b0876b1f4e1e6c40d952b0b0a3e2c84984ef1f5e1b1c290401180a63e8c0158017017204cc7d481ab094a3d6c24c8fad1f4a46642798f5f1e52158c0e38111002200048b682db23da3f9402b889c8267014c2518fa2817303b42518fa880a7026c015801701ce014c07680e901d63ea473f8f9f03ea07ac253827f0a523eb47c288b92332187c8f88a0b13fa2912029c42700a6158c2b08fa51f5606ac7ad8111038e144c01580490172027c3b6879b032616143de40b989aa17bc7d440538056012400b80b9100a1dcc029809f1f4a132c2698fa70bea16140d58f5b038e0c1205cc0170289014e8da8e911f5217bc7d5402b802e00ac099817b1f4605f416784cb09ba3b44024830d1cfe12740298fa51e52158c05c809f0ee21db43c983d11a223eac9838f5a817304cc00b82cf099605f426e8ed102f63e8c024830d1cfe12747d2802b00a63ca42b180b903624652186d1ab01d246ca167c133061a05f20ddc08707d905f6184802b02fa014c0bd8e7f1f463e9c00b8a7282fb3ca409981bb0ac63e9424e817c83773ca47d38133002e05f424e8fa5201206c60a2880482fb3e9c73f817b1f46005c539830882f704cc00b84a3092a39fc7d2817b1e52158c0be8fa70362402476888050c9606cc167417d9cfe3e94794856308320c320bdc02b022a01840bd4133805605f47d18061026604540bdc17b106904ce7948fa902fa3e8c0dd8fa50ac604cc25283c11cfd04ce0dd81331f56076401580e70b2a12c220ec51701c906ee0998fab0a264e0a0aec7ff0f1e120c00a815c8267039c0998f29022a37e40dd817b213a07545d2841d040904ce7d485db1cfe04cc24345db8ac23ea42f380170bb5121e00b84868267005c3c790dd0265121e0788f3082fb04cc2438fab1f5205f479485610bce005c86e864b0ece42ec73f85db830a2a7a0bec02b00a605f2243c02b01ce07642438595830a081491e8c50890f3ea40bec4871cfd014e08a805302fa20d2243c017036e0b9c768445f8c423e1220cc01709c6136c76881b11f4d0f0600b9159028b192c688813383563d6a015c02b1f52152409983c11f46480c20c8fa50956117c0a2830888bf158c22f817d1e51106600b849f1cfe42ec3b5881b0832324c7d3950b0bea191c2658faf09ee21921e0c13300563ea42a4846d08ca129424b8e7f1f4a0c241e08563084f3d7c79443c1802e46ac3b387f90ec21e3c0d8857d1f4e179c7d58f5f0b360b3c79441459d4e012426a88ac826705147d6802b1f52005c1e0842708e6121c24c8595026612442ed85e727063eaa2edcab51aaa2aea099cfad002e301c3a7813301c23eac01385611e511656819801d0e9e30ea243c02b1f52005c7d2845f15022a7c28d8aa488bf157c2b18fab1f2e3ca2213cfa9002e3e8c90184a90bea3e9c2668a850833179c7d581d90a26176a1e0cfad233200ac00b85b7210a11b466c89650dd21dd47d184b30e4a001488d87a107823e1413f82131f3e3e7415c83088783187c85f87e4874f0e9cab28ac2874f19ac4d0402b828a00ac901801c861b039c1d3401d802e176400e402b8056039c18683a78a0a14c2186c4a31cfe00ac07384951f4a3e9c1868fab0a1214c2186c0170abe06c4184c1b71da10b3e6888f5a8587158c0d8d5852355056e9448f2880570514015413395462a84553402b802e485c812801d953a3eaa00bc01700390066090816c802f005c7d484a31f4604cc788802b0bde3eac00c8ed1093a3e9474888010f4e1364aa54133802e3ea401585ef1f5617cc0b884a31f46014c0d5849d0a5600147ad8fa503964664748815b1002543c9c5879d021254dc3f48133032500ae00b8fa902e2128c7d180191da200ac7888053094e12740028fad1f4a466421c81ab1eb6056ca878109022a3ca40e38563036216145de81931d8222643cf87a308220c7486187c91f3e121c7938fe505fa3e720d8c0171f5240dc7d681711f56191481a93dd0b2a1afc7f2415b83563d6c7d1843900da006476880490116005c7d4821b2406081c8128f5f1f563ca47488111256100ae00b8fa90946) (ReplayFast.packedGroup 6 0x5c07380b91da2002c1868509224902e67d2855f1f5600ac0d681bf0b4a1762050cdf90bde17c4050402d800207547d28df902fe05b40b4802d02423a5c2af8fab0be23b04050c00b23a23b42000cfa51e52158c7d2802b1f4e10f427c8001014256b43c840a180563e9c7d28f29000202e421e84f9091602840088f11021601b4048801701ce057c9768d112a920d8c7d58f5b1f4202544438fe51f5a0a1c7c2804b0972203c3a6820b21c23e7205cc02b1f4e10f427c95ad100102867948fa500563e9c0088f11002e39fc01f80b90142402205ccf290ac63e9205ac02b1f4e005c85d876100a71fd476640019e5200ac7d38fa500023e8c26980531da1028640288090c961dac48c94aa80a70044788810b00563e9c27c8017035a3d6c0e3856322ea05743c240019e5200047d48fa501423b44029802b1f4e005c16140a19e5200047d484cb00563e9c7d284f900223c4400b8df9035a3d6c0e380a11f3e128c73f803f01de158c03d815d0ec102860de81bf085617b4a1084a30315000626580111e22042c0158fa71f4a10f40368091002e039c26884cd1da23e8c94b81ad1eb6071c05080f31f3e0b241668f9d1f0a158c000820b0ea102860e380111e22042c7d2802b1f4e02843c887930f3a33dc0c982db0b123eac0ec88a10a2e3ebc17182e91f3e0b247ce40a1838e00447888fa5002e158ca554057821a3d6a028c4cd2a9501168cc80e70da61b1c7cf8d4b1f5d00ae0288057005612647d1402b80ae112c28680451eb602d47d581cb00223c44086802b1da2005c22b854d22ea4fe43c2878d0f1e1e6c4118e9303263ca42c284c909ba3ea42f3857d0b9602e46764057816a3eac7d2855f18c201440088f11008a3d6c086802b1da2005c0b08fa309c2128c7d485e7105e12942c28fad21263f943308aa303ea3432028c0b51f5601147ad802b1da212d4073805701423ea428284dd00a23e94aba817a816b0044788802b1da202d42708fa30a9a013426e8fa9099601147ad810d002e45d43c6878b0ffa1d9c23090bb1cfe030c143861b1f59030e008802b1da202d42708fa31e2201147ad810d0996005c8ba804d0a9a1e343fe845f08c102d628780111e2201147ad810d00563b4400b80e701863e8c09880b101ea008c73f91750f9e13243c280b50b0a4622098c0c31f46004478880451eb604340158ed1002e45d43c281bf07c2165c2878f5b0132039c6fc87350d1a07642f882a71f3a46947d0888718c614d2061c50f00563b440738df9252e137c1f0873503b217c42f040a19cfe03c402b4045805606b4768402b813200447888017008a39fc07491ab01423d6c3e7802b001605f47d140a1808a12d40508fab001617bc9834045808a127400540459f4a004478880170016128c2538fa31f5a15340228f2902fe030c7d5855f1d22200440290950ff24b842bf8f5b027252c2061c17f1d8240d49fc8a9902720d448d68a92808b3e9421c80111e22153403680450116005c073810b0ac604cc7d581d902ae465498d80c31fca52ac0988751135e1e443cc832f1f3a1e9c411820b2286200c2bf41578a9a011440087a709b2116a099ce9320823a42050ce7f01d2015a028c4dd0936127473f80ef00a23e7a02bcfa7013200447888e7f007e019c00b80e701423ea42f384f500f6372c3b087670ed61ffc3c7880b0ff2206c749851d1e52132c0ab81331f461534748857d1f4a17d4a858973096618cc32381d51f5e039416d95010b9a015c4d3883a82af20b43ff84f50bce3e9c00b850d0a223e947d7855f0d8e459c31e86ad0a9e1604357871b0b9e10fc876905c826702847d485e71cfe13d400b80111e2200fc03d876b103614742658f8b0b0a046e73f8fa900223c4400b803f00f61d843c78e931e5207543b5881b105a1ffc2f384f51b96046c7d284b10abe199c2a784890ba2173c22081d110f1046e0a28c96814339fc0738505014214c40088f11007e005c26584dd061a3b42050c52b0bca14142de809900223c4473f803f002e039c03d87610ece1ffc3c7882d0ff23a4c79480a11f46153474885831f4a17d4225849b2a163eb43058139249604cc4108a1f03de508a050c5e51cfe17742c285bd01320044788803f002e039c2508fad092a3e94630855f02ae17447d781d122923e8200ac2bf05c61b24673400b83b6002c14c800b1f3e076c73f8305002a018c00b862710ae0ad415c8c228017076c0d882b51cfe0c1400a806300223c44050810d1eb602540858f29001604247d480ed008a005c073830d2356132c26890d71f4e1114485859b04263eac7ce84f502363c847d78fa103a2355a00ac01503b7004478880a1021a3d6c0858f29010e52da00ac015036339fc00b8856802b06c473f80111e2202840858f29021a3d6c0ed80151f5203b4022809b002e039c8f888b900f61d843b187ff0ede49b47d3850d0a1e3e947d5855f0a9d02867d480111e22011400b80a1059e39fa050c30509323ea426b8fa91f4a13cc182830901da00447888045002e039c04f80a10ee21ddc8618789103604bc28e85e70ad23eac244868d094a3eb43698fe505ee3e7a184cfa901da00447888045002e3e9c268809f0ee21e240978305002e004478880451f523e9c268830d1cfe03b404f8777103613c428e856923da204a182cfa91f46))) (q (q (ReplayFast.packedGroup 6 0x1a5c813869a88c70b2c34d4461a7e200e222fd3f924564234698444d9b5e1cd220ec1d90839111e75785631ded110635086a51819002e0058a52884f1a8c56a4419800a0b3a0b5d0e702d505762028129000a0114096841902ba24aa20cc419084e344c3368d14884f15cc2024419827202dc337866b19950d6e1ad866f0832304a1adc42706b6056468a44278cd619b41ad841982b2344a0aec38f02ba34dcaaf80b70cda33ba202c3a7158e2afc33780d88767438c0b543b1833a2bec03a892721661a5a19fc00507610cbe19f832f076629aa1ffc6d707df04e438d43c18e0a415c43193b107fe1c6a1d9c3d9146e1a8c536433f94ca1a84536432f8d3e29b2186c46b12010c261f89404860b16d47ca41698e7e05a2174c03d061903e6ad080f880570f8401540ed81da49b216dc3e1110504d6309891c81bb0cfc09a40a5814a03720bdd5a302f50b3e0508bbe80771aec01d42cd9792150a161c60b08c508d638293c307d6088411a42a58082201c669427f8d0e4f2c1ce87130dee181445e8f9323fa46b408e86790d3a32c42228bd084b708844fe4235909a1d720edc13921d5072e1f382bc838f441c1408796832b06545d541bd8e024caa0cac1cb038e2eb40ca8351174e27e40de4195838e06541fe8ba6838f071c5d481bd032a063c5d341c7838e2ee40ed8bad1f2606f20edc66d1755071e3198b79175e076c5d68b6f10be21a480a87f3038e2d9c9c293410d5616f411a94a502d508d60de82ab13862adc9008ba7036a1bb405b922f0a69071e5d5863303b62eb45b7885f202a071a0edcbab039706f434f8f93174d071e5d79357037a0f8c5c08b70837f0f4c57641bd95b21a8c5d541b188ce22220cac69f1755062e2c9819482d705ac62686a10d4630bc1ec8af882f716dc11a416b98961a7c62641698e82054a0b3cd6907ce326a0b1c5a924c9057e09c804502ba057c06c416194922b7c0968b2a82bf04b41d3415d8272557a0adc68919b1055e8648120828b11cc4444121824205145254121aafa29340908a4e828b1a8452741338b5a14f444681b323dd04c669e835082430f6451a411da96a18aa08dcfe514bd03e64818fe281eb1cd437283c481cf0a9447140c382d6508c97b40b9943e233a05ac00516c902c62518a60814f30643348c0e81432e64050856b171d028605088c9014e27e45d940a794ae0286a168eb281272b745d940798d461a7c592869f0d4615ac59840578b760f840578b590865014e380883f0c81014609c90eb10d21fcc9cd8c58809b00dc0118246808b562c4dc402d81de059a015c0a905a90076674802b003a2c8c34f8f9319c900ae675802b008a00b46724045803a27e4591402d816e1a94652402b99d600ac6348ced027200b480d8c38805b0074591813913520aac5c08ced07c643ac62c88690d561fcc4e186990826339418386a5220e3294053892c805733a434f83fd19c900763518ce8802f0fac94e4011a9625474a1185a08017145428584a88003039c00b80111e2200ac7d38001001639fc01f801d1f46125422184971f5203c48cc807b0ec6425401684cb09a23b4494b81bf00ba06b47ad810d025e152423f804d299e3eac3e28044809b00747d18001092a3ea40158fa7005a134476881ad1eb6002c73f80f10b12046a022c02d099600747d18001092a3ea40158fa709a23b44221805d002e002c73f80111e2200fc078807b0ec642540d68f5b021a04bc2a4847f2a7a1dac40d84971f5a466427880e703b2144c2f880e5028a411416d856902b500b600b800b1cfe0044788803f000200747d184951f5203c403d876b103600ac7d384f1092e3eb428e851f0bce3eac0ec8044803b0044788800b1cfe00fc00b8b1700223c442a68017001639fc0158fa7087600fc3d3909508b6134c76881ad00ae45d2005c0010932002c7d4802b1f4e00447888fa3009a10ec266854d08b6014c3fb400b893a00060088f11002e000400e800b005a05fc2518fa327f21534546402d9cfe0044788803f003a00ac7d38fa5002e561a005c01d1f4a00ac7d380111e22005c7d4900910121dac0058e7f007e46da005c02b1f4e00747d290092186205c40287f910021e9c406802d0bca0044788800b1da206b47ad810d037a06fc7d48001087a13e404880170eb201442be8581023a3e8c2a48fad2ba604e47cf90b504fe12e44fe8035257900b60058ed1037e3ea40008df9005a03c40798e7f1f3e10ac74b402d80563e9c00e8fa5201220243b5800b1da206f40df81ad1f5200040088f11002e039ca508e7f0eb23a5c01684cb099a02c47d1831f094a096a016c001002e0044788802b1f4e00747d2900910121daca508e7f00163b448618817100220340d68f5b021a3ea40ea84f901224afc28f8fab008a04747d6401d805a39fc0008fa50abe3eac00e801f2bbe07d400081d5018652fc7688fa900ba02d47d1401d9f4a157c7d5800103aa37e4050807903e605b4a5b83210732007203ccfa50abe3eac050800103aa00ac03c8f532496024c2d785a48127157c07c407980020754073802d1f4a157c7d580a1040a39fc0088f11007e00ac7d3843d00da024400b81630172030c7688093035a3d6c08694bf1f5212ac078844700f601e401c40c380020754a5f800a81733e942af8fab005a39fc0088f11007e) (ReplayFast.packedGroup 6 0x1c244ea400d8336008c80e800d03520bc4083832685f713744c841a9835227ec00780bf017a02340458eb51d923b1c75c82c3a31e18dc8c941a9804627ec33f857e801b066c3498023011a022c0d48ec31efe0b0c11f829f1ed21b247be80f7036e003478693f91eee153442d830b12c50b0e01181968353066c3498023032e06a411fca310b8a27520d4c51b0d4622ec47492c50b86232a0cdc08d011e3d94746802313f63d8c2f3819791a21a8c4ff4141916e1a8c4bb4029873a3b5a011c14105f600a43db808b0122023c76e819b00463bc48be842480470244014808b05f6065c77f802303360b0c18d8efa832f0bec04580910052066c3db8f2b1de2008c0d48ead05863bec2b0823e8283008c0cd82fb00521edc0d482c30122022c77d80e3271e050477885bb007613a44a6850707e50506045809101c61edc0d48ead1df64e3c77881410a2a10a477a41418122022c77d8eff24761cdc50e86a5133900a6161819b00460bec37a808b0052038c07085110a1a102c1b681410352495c98586930de61c4c38883c9103e402c1f981f880530b0c0cd802305f600a41b68e8d0116023c0448f2b1db2111c2198a091416065c2004447811e022c74681a91d523b7c2fa8edb0853159c11f4401897e262a1b6c2fb1d1a066c1f0836d21f20b521b6c08b05f6023c77182c31dbe066c011831b1db100a6161819b00460bec045869100521c4c3888407103e542c805814103f206a420040298336008c34886f50052489c0a0925726163d720a0c2c30336008c17d808d01163b14764831b1d7900a6161819b0d220bec1f08089011a022c88c836d0b764c14a6981d31d8a3b240e18ebd0e6e04a4014814088030fcc1e4436d8586066c01182fb0dea022c2fa84c914a200d41b681a9295e0f2411f844707e708fc045831b1df2159c75843c981163bcc7778eab0ace27144ee85c313810db6161819b00460bec046808b1d8a3b2418d8ebd06da3aea18dc737047e281c2df89f08587008c2ec419f873a3baa0cdc2fb033602241558d510c223a320cdc089220e0aac74681991415008e1af80228283256c28e890e8047008c17d814103360f8404480910116023c26083f311a624c476e414189821eda067c14112ed008e17d808d0116023c06780231d6e534c75e81410d4217720a0ca3107ce255a067c5ad12ed008e0118a6f01a2033c0cf814127c2131c044898b063508ce1f082d705aa08cc5cd414187c20bec0cd8c530b5e0224048808b011e167476e8ef11df60aa44cf823f058626cc0a08af28587024404585611d5908fe4b389dd07ce251a011c2fb0336008c2ce8205011602441d78eea8047022417d85af047e008c0cd83e10792050416184010d2e1a5415384c515e510061f0808b011e182c40f840105ae0b542468edb1dc609a431f8ece8803182c40f86f50b5e40841f0809101160a9c3498af30b3e3bfc2898ef50c6a3bf438e8eea85870244045808f131e0b0c76e868f02850b0e262869120460b5211fc19f03360f84161823f0072122c15491192976263c906423f833e0b0c0cd8037047e10021e4c19b040908ce935835704650bee0d680af05f610a42c183c90b2e0234048808f0d42166c4af43c987c206b405180a90791165e3508988879302244e882ab0dde0d0c46b83c88853023404889ff12ee28c44f585a90b1e170c415887b268224cc19d89d085f706b42cb80af0b5e174417d8a3112ee0234047835f12ae48843f1887d106e275217dc0af011a023c1af85ad0bb6186c7b18f7505960b2417d94d50851186e046808f0a36267449f92210fc621f441b89828bb702bc2ed851b0bbb26741f3893e8bb70f8437a808d0122023c7bc8f6305921a448f98f691efe1b247b7871d1ef917464fd88192981173e00288ee8b5b1a844af4597815e165a2cdc93f0b36261a2d4c08d0122023c4bb8a3112ae27ac2cdc7e12441165e4c486a113fd1656161824c8b0728c4350899c8b031a9434f89948173028c05480af06be06640ce82ab260202e424482c317b506bea7681ae83f33b4c782863f1ded06be27b9083035e07e22bfc81f011a022c0478eb70f6e40743488eb51d9218fc31b8ebf09363b1a0d7c5290112515439f86f5011a022c04785ef23a206bc44e8ec51d6e1edc17d82f10d223af475c8ec90e6e23a4518830b12f907e6a2a83d5103e16d439f86f5011a022c04785f7223a07e48e881af1d6e1edc4d7901d1d923ad431f950b1d7d15f67e388ea8a9f23543518a10875b0eb445545439166148635189568a3b21fc99944f7a47a13ce2798a170d3e28aa279ca2b09e60f64350899a89e723943518a2a875b1a8c48641a585560eb40d290b30d310b6e37685410a7a14fc2448a7f05b600e2277c35109de02dc83444ef8d4a13cc1a884df09de0f54a6880b70d4e2c5465684510ae62a12279c6a506a2137c27783d529a202dc353856f09e513be35284df016e1a9c2778cad130a13ce58884510af62a02277c0b709be1a9c34f8b1b18662f8c4cb845113762a2226fc6a5016e272226cc66f0831135e19a86c289a7185405b83a287b716ecada84ed01560f6a268cdb91b5a1b2c6df44cd8242439c197416b82d60652245d10305b1122601b8613091111ae04b846a89130aa4235448785160e12241c13d00710f6e04c83da88d7)) (q (ReplayFast.packedGroup 6 0x8c20882ab156e0d7c0834023837a00340cb8023005228441a881db146100a60de800d032e00a44f5814121d628c20a0c005121a00340468091027221345938933044208ec46f93b10d521f344ca882508f205020dec00d0046065c0de83ef06a208fc00681bd032e1c6c58c866d103e4df412286a11305091600680230ae615bc2b5888f040200720dec00d0dfe06f406741f9800a23aa0dec00d0dfe1c1449d81bd0046003437f8d3d12b506f6046808f26ca08840de869f001a1bfc50e41bd801a1c040fc41b1811a02442c889208053003401182f106a200a41e781b114221bdc42e89ff0ade27520d8c00d032e06c40de881e8363003401182f106a206c411fc9cb0ae615bc44d820113ed06c60118029079e1bdc42e932104620224120899f079e06c43c08609034e0fec1cc4029801a008c1788351000a00a448288eb11da243c0068719059e08fc3f1887d048a0c2440f86ab031e302c4644029801a008c1788351000a065c01442fb8d4622ba014c00d011a023c17d881f27fa1c6c3368a1112ae00a44fe42fb801a0bec875866707220c6c4a889290fbe1f8c19883f10fb221f41b489ca87230234047818f26421514110936507210bee046808f143a256c014932085e300140cb8023001a0234047813903b6243c518871b0e02207c1fb895b26ca0884990869f001a065c0ed8a1c832f008c43087dd032e0bc417d436d92524ec4482431ba67a24120d7c8270fba023404881a906364ccc0d7431b904e1f744a1933303510bee0068719142204c44ab933308310bc6002886120f60ff44868933053f096c9d841f9a642207a0d7d1f7129106a604680910351065e011819710c206bc006835110be40543ee808903f224a450e8705047e2544155821d07c6275c05786a11319087639d9357043908fe046808f077d08763558fdf103d07e64fc81ae82f724fc0bd8942835f00341a886a311aa22bc4fe8861104e41ec0468091044206bc46591f711821a8445d81f90e8623a42c788d083f316dc48493b1115506be0d786a1117506be3028c0b04060bf40529276835323dc8fb88fc832f008c34f886107fa1f740028905266634f44a8402392ee06bc0cb8977001a07e442f901512fa06a45c083e318b24d5c01141a983f221843ee81a883f300340cb81db12f9065e2e78977032e06be35188b6832f0d1c489800d12ee02240d7897107821f7c0cb847d0b5906be00689130e0a25dc04680910cde1c6c43087dd104e065c1af89690b2214e44b341a9800a065a0cfc0051155065e4779333127905068fb89b4820f06d429a40dd800a23da067c005121d02763528928806b24fc8cb898c805308849b2400d801a13ca011cb1d103d003627b81af004600340028029019e02744f0892111fa27c401a832b075e225444b89c08047003401480cf00460374465892113e24f7440f89eb0616255206ec00d019e0276011819701ba027408340dd835222ba04ec3eb011a02442c790e929c100d649083eb13e1007e09693a4801b00a400686f50e260cec0fc823f003e02742298034813b0244045819f035a02340488141003e1bd4006833b0e26114c11f802903f200d634985472791007e10e800d03f20abc19d87130052008c1ea86f501120234048808b003e00d40ce8b290bb2100c04e86ed01ba0e7c7b68ebb1ee21a4417d8f731ede0a7c27e86cb1ecd03760ce808927f616eca428a5101ca03dc3db409d803e02241ea80351652067419d87130dea023404893c9013a037434983731ed908fe00681f905620cec38986f5011208fc4808035185108fe11f821d00ba4fe211fc00d0b7208740fc871307aa070c1e1839d0eb611d49ec421d843a0e74046809101163db40d98eea843b00340fc82b106761c4c01486f50112114c34993c9023234c42a341f9801a0e7419d83d50796022c04781ad1dad05ce096801c8053003401180a5005222ec35088de80531a8c3548994801b00a40068091011605cc1ce81ad1dd505ce046809102830e747b64029801a008c048808b011e101c01481411166256c48883eb1f9a3bc44ab830b1fa60bc40b941418046041c011800d0052101c048808f07ce05047e641a98d4624ca0a0c08d011e48843f1887d0282249441b891e8283023404792210fc621f49c286ab028223449eb88c682831a8c353821d15c22842014c08d127a25f44b6891321be1f8c43e8d4312cd003600685bd0046033c014823e819f008c0a04029835200a43f781f912ae0c2c20b4029811a023c3ee86a32442255a006c08f019e00a4006808b035a3b7a0fcc3e703f108fe046808f116e22cc47490f10e12231a014c023020e00a446885c31196237c35084c1117500a62908023032e008c01481070b8607e44b48977098216b20fcc08d011e26041dd4029819e00340d481ad047e00a40fc423f87d60fc449e41f992260f9c48840298116023c01441a98046041e47486a31461033e00681ad0d22041c0d4800d2722022c7798f051e02033c363868b1e0506a608386930d2200344fd808b1e0a4e447798023203a033c1aa8ee90d923c0c045819b093607e440f419b8e224d7a08dd50b0235041e0118197047e041c2e286a3118d041e35188e8801b066c348819b00460234045808f0d2600347628f8113f63dec14f8f6b0d9628c44bb895721e2) (q (ReplayFast.packedGroup 6 0x34792893a806b24cc0118a3107d6005c2068022801f00d44ad80cf011e008c49d900d0fbe415c00687db002e2184382871b0fae53cc059800f017a00e4839866f2766412a01cc08f001a008c49d900d0fbe0f0450e4035802e2184006803521d600e4046808f0046003437f92e9002e1fbc87986c9126500e6046808f0046003437f92e9002e21843eb800f017e02f4a7987db058643aa01ac01710c20034011891121d621d49c287ef28ca1b244ab4017800a00d400680170053076c1f7870313b9005e01c8221020e01643cb93010122008c208808906be02a40a0802308220d7c244830707a60aac01486ab05ee0774377824d11b2246c00b89bc8113008c20880ac80b31f74011808d00b202242be88ec8113016401c82210122041c01a87dd20f6003404493331286244438290650e3604a4426831b016e0b6ca284059806a1f7400681db07de1c0c47d933312b500e601a800d01ba00e4083813500b2245c8cb809c80b341ec9d88107104e016201cc133026a041c155907b0046104400687190116023c8cb80af007207d419f8ed68283209c00686d50e0a06c209ac03520f600340ed83ef201e243a099c035001a037606e87dd20f6008c046813281bb03741f740918122023441391f70a92041c01a8023082200344fe8135073206bc4f881db015904d6048808d104e47dc08387dd0046104411f86a511e20efc4c34107828200140bd81350d52041c122830913f905ee11089fd0282041c35282f0828300140a08035001a05ec0cb88df11aa19bc38d8703118d065e351890d044e28420bdc141026a1a8c3538a10828327f41108005026a1a8c354815b132904d601a907b001a22ac9d8834b07fe22ba099c1331f8e4ccc0fc413391da4ec448840dd8fba41ec046808f0dae0ef41a588ec80730034277836c806b001401c8035075900e601c803510be405400282ab0046003438c88fb059e243c381821d07c60fac5c088ea80b3008c208808d01220d7c47d935911f900e600280350fba008c046808f037900d63ee93330072150c02c8039068e00d43ee80dd044204cc44f831a826700e43ee93330d3e255a06ec4cb0fba4ccc00683470a92209c83d883d011a02441a7834b276204a436c86db122205ec09c831b0c46115c09985911291016601c87dd26660d1c49f86a911661a944fc831a807300d4413907b011a02440a08059026a00e4110834f069604a436d888d01ba1aa42c8898681bb02340488196807304d402c8141006a209c83d89fd0b7241d401c826501b900e61ea8089111a06841ac814f027a23748ce8038826b01640a08035035227f409a82658d4e1a9445d41a988ae08840d48473026906a6006907b06961b649d8883d0d4e188c09c88ae826b2354354898c80b300d4236803520f60164110834f025207841a586db011216dc0a08559111a150468481a880b300d42db814120f604d423d83e920ea016426081a9904e023404881a880b316dc83d847b20ea209c0468091243a016444681a981ba1a9c0cbc591119504d601a806f011200d42db8135032e0ac40d4846d003506a604481970562120a0cbc32b0db202240d4839106923a3408b803913fa065c132439181120234048808f1ec21a6c08b80748693022427083e904ca065c2414265869200320d4c32b0db216dc006808925ce06a413284e10036065c1a4c0b712510996048808f1f1e0d2478a41a98116023c76583490005065e0068139011200cc307861304ca3044124881f0d56014a09ac141006a41ec044834d02524b9c0cb8775026a003405b854e832f00d483d834d025246020a0c02310d21fcc83d80890556050457d8b2f004608841a58329240e47ea0a0c02308220d7c011803510d21fcc83d814104422c3c37883290dde0d343a98a32828341ec8cb882706961b6c2c080dd811a02442c889e4806b1f740a08197006a25fc06e894301b606a48cb89ac81bb4ccc06e41a9806a05044bf819710d21fcc4d180dd104e41ec0468091073e08849c4834a806b05040cb88690fe6209c006808d0122022c04791f7006a06a41dd839113ca00140d782ab016e04e40578a091dc20a2c76b439184420f2400283908793036c26087dd20f620f4006834706960c6c05b86d9290204e45a443bb8122023441391f70fba008c20883ba877f4ccc1af893e83530244046882723ee1f74011841103520eee4c3835f127e4ccc00288f083530244046882723ee0e644f2839f000a06a21cfc00d00460d1c0d78b13016d0e663ee800d0122022c26080db000a0c6c05b80af1e6a04e477e828b1dd50e46006890506631a7c0504035832e1f741ec80050c2a23c49998034832f041c4fe8245032e0c26351899504620904048808d104e47dc302808913d613044cf946d16e9091646086a31369041e2a781070a9e1a9c0cbc8bb033e0244046882723ee232c3ee9333014a22ca0a0c8690fe61a940a08197048a27f4178c6a911a90916048808d104e47dc3ee907b0046088435488cb000a22ac9d89333115e2214459423f804610444fe89e506be001418d4197832e00143ee8023011a023c4829197037b23b4910890e832f0504048808d104e47dc3ee802308220d1c99986a1032e27941af831a832f465c4ab41418fba26b435488c1000a23dc99991971285041e35388c08053) (ReplayFast.packedGroup 6 0xb4c6e28f5f249602341e38c7f0ad62f32078c1030dc20bd445194831aa2471a070c0bb040207b436f8423085a05c4013872f0dca1b8c71880cd1aee09d4140912b0002378c104804100fe1d8485182d31b8a492c63185d9080238ea066c17f093e06146e28e350ac6023205dc0270dee1bd437c828d051635dc05d88a907ba008a05dc72f0e621ca40bb81791b8a3d7c2264027804e02ec39786df0dca1b8c0eb81d903aa074c1c38e3b0b4207ac09240bb8dc252ec37a86fb019a009c71e81030e5e1bdc36f87310e521be40728a1b026e0384078815d080a38ec71c844d036e06ac7af938b1b2a375c6e2811106b602ec71b84bd196a44e426a8e32804f040c06686e10dbe1b9437a8271085a0cfc0b281eb2976009c44e416582061b7c3728a0527a20d240eb838c804f286c193920d14aa489c01340e181c2034407186e122a104de370934481e31b8436f86e50dc613144a040cd819a038406880e30dc203c48a8906281e3038406886e112d5033607886e1019a07fc1b080cd03de282a066c6f70dea0334505813702ca29620efc6f9139d059637c86f70dc21b8c03c83a303be13f209bc0cd0df21bdc0b285e1026e09a20b2c0cd14160fba09bc39b1c750336078872f0dbe1b9437a86e301be03341cd876502ca38f41c3813903ca0ddc0a48e3a819b03c404380cd04e209f445181710dee1be409b826989de185a09bc13704d10c7637b86f518aa0f9464842698df21bdc37287310dea09a4a618bcd1c92379430e916a84d31b9439886f51c8e360c7028def179a010410483c700fe492c3b08dcf21460b4a09bc6e30b7a528c092c6f70dea03fa066c0cd01be03c439786f70dea1b8c0eb88b51356168407f86f70dca1cc437a8e311c76530c1ff40ff829213bc0a340f181e207b449c40f184020eac71e831f010e05c437086f501e20e5c69e8139026e036471a86390d3a0002078c0e11c7a0c9418f831d0e5e1bdc3718125026e03c44ac883901fd04de39786f70dc6542c28980ff8b3e04dc71d40f19aee38e4909876b10361d8407880e11c7a38d42568269006644f40b784cb1b8a03fc1e88e3f0a2e38ea134c6f70df653dc179412581c21cbc37086df0dc618cc2488663277e09a409285170d72167c2008d831cae37bc73289f51cbd100637b86f519890ffe5e684ef15e10fee37b86f50cae32421fbc6f50df231c41f58cfe87e71be437b8cd487e31bdc37c8b4c87df1bdc37a8a5887d346cc03e43cf8dc25652013c1f5079e1b7c37281eb07d2009c1c643e98dbe1b941388027070d0f3e0fa91990dc252ec39786f70e621ca437a86f90df622741e7920d0592070c1f4827104ea11340af8e3c87d31b7c3728cc0879f1b7c3728263090e286a153c2a729760b5202bc12900ad0f2e3bc86c527850f261f5939f25010efe1f58d2a8147028c0548b810676164c4e88d51033a01d212dc25b21910ef6132886120f60b0c8718338848309044fe4331800a0cc21a0c34123390eee2da81f528c10ece0028b08815b02b406743ad8b6a40821cfc69f05c90e6631f80008237046c91d4391a67e26fc001436d9272078c3ca435988822f821abc7d305ee07060e088c48693521489f410194860402121c26504850bc61d9819484770bc468a914104760bc468a91fd05e21a1c68a431b87d644ea184c68715150bde1788d1522422ccc1ec89d885e31a7c68e41c183822512166c2f1059a31b4637818f20e10b3663782cd0d5a31ca166c2cd05ee0c24638904904fe31aa166cc6f059a41248cb8c6a861331cc17b8c6f18b20f8c184833b0d4647ec5804309983e31cc8248c6b05ee04e40028b7704b6417a17bcc6f20e231bc16682f71f2631c217bc2f118de0bdc6368bcf18e641249a88c6b232e307a17dc3d516510bde637907118de063c16642f198de0b363518b0085872b7456d86a301410aee0c7817b26fa051415d839b13610aee9be86a90d420e4c2b58b3484cb04e487583ef0e06349427d813921d60fbc38087031a4234949be8f2e801b00343a84255801a1df20c1c00d03050916006962080d70034035423f801a443210ec00d1cf107e6006928483bb00343a341db801a20ea0dec00d218906c6006874c835f003443741a9801a422a0cfc51704a9065e35392ba82f719ec30193a727ca180c37b8715091e196474088bd0b61050637786eb050e2e7a09ad14f193904ce0da8254820f1a1423786290dce1c9206ec03d2171033e5a086a71a65015e02b875f136d02fe34f8b3c817b1a8c5a140b38d3e02b63518b3c813b35043518b4513f21632048c09105760afc70540919bbe0ae46f0408f8fd61be44cc408da5d636ba045c1d5126102263f5835722f1016608188b88073101427386b7059a19a406c4035806a3f443698fec806b1b1c3648fce8053331c68c4023aafe008c561400f801e2b3a011c4b707b2130a00bc12900ad003e5658f9b002e003c197401789860f9c565800502420af4240400f95961a8c8cb8a48801b003400b88610052003c044805913f223a2007c00d004600e400b88610e0a1c6c044884d0442016401a800f10ea0fac9c286ab0d92270c8bf819e8113016401a800d004600e400b88610e0a1c6c336881f0cde003c43a88d5119e4ed450e4039806a003c01c8929232e0bea02cc6a3006900e601a801710c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1be424d811502ca483434b8301013638ac17281df0291026e37a86f9013635c46ef8d8d0c8a445c6ee409b813635ac0168d9082cb294c04d8da2822b013c37086ab0d2e407408a815705c604920abcd7b1afa35c44538d72824b038403e876121ae1ffc06481251cae37fc28181f8824b019c28095bd03b607447024115804e388c7128de1114e37da070c02701de03a46c940d5804e0a52069ce5b1ca23a4473640c99c82390c7488e46812f1b8404b80d52419029e39787310df21bec28480a70192034c06a83bb0bbd029e284800f004e029c02780e11c9e36147168df101de04142f78531099601f43b1876f0f4e49fc6d089fb1cc210ec22d872f0e621ca42a680f1836e2e2a070c49b001e029c0278027113217bc7a484cb01c2388c7128d7501e236b40db8d9301d20fa2078c1791401038624d800f014e013c07080f11bd1038600780a7009e0384077807d0ec61dbc44c85ef1e92132c24d927f024a04546cd4125801e029c02780f081c3126c00780a7009e03c46be404f81c235ec0278d7081e322642f78f490996029c00780f11ae2379c077807d0ec61dbc3d3954b1b4e027c08bc1b71b1903c644c85ef1e92029c007809b01e2045605785ef0df21bdc37a835281e3132c37a800f004e1cc437d82d91b3235ac21c80ef00fa1d8c3d3845d01e21a7ca2f40f187e213bc1cd8d9481371be437a86f7004e1cc404d82d906a5029e250800f004e36147168df101de010444c85ef1e9201f426584e30ec636843b7927e809356acad8400f81e2003c13586df050a1b8403184950cc60444009c6e1188a1a52007c00f014e004c078839b0756045c02483e32332199c37b86e10dbe1b9439884af0a0e045432f86bd1f6e0f1c578889d09dd029e00980f107360eac02486f50df2029c1fb8bf0814f003c33384af0a0e004c078839b0756045c02483e32332088437b86e50dea1bec09280d902ae3f84053804507f60cac38686f50bf619a469f915d2761029e37b86f5014d055e37b86f5226219a418e8c0e824b0f8c39786e10dbe1cc439486f50cbe2f3407a82fd03e1045e13580f0809303c4135801301e20604024800f022e46643338dfd1bf605b437086df02ad045e0078125022e371a092c049002605c400791990cce009c0928e211af23904b0e87610f1e428c0b2816d8a9a3a6a0b2c6e10dbe18cc32f87ab1c1e0bf47498105083a391a0abc9610cbd04960078117a332199c37084af0a0e04145aa4049801e012408ac667095e115477340498026003c078826b030e1b8436f86670cbe18cc01386f70df635b46d68db31b52478c16f87610ec6428c3b787ab04a236ac103804907221a446db819723b901260138dad056a0b2c00191dd0d2236da021cdb50c7236a2009c00f0cce03c437b86e50e621bd437c84af0a0e045c0098d7b008635b42a692eb02ea4bf42b98d6f296e0dcc29581fb19e635e41e38c3d08b1010e0138d750dee1b7c37287310dea1be413587eb011235cc08a82b505be04140db8d6b05aa012443988bf08220e3419f4013822e009c37b86f902ee010c13587eb0112045415a8dc31b820b7c0094043822e05e40bb872f0dee1bd437c86e31b66369402181d502ae0fb445494b713b617bc2d081251b7619a42e44157827205b208bc6f70dea1be437d802300f7356c663401380261f1c86b961d23c605dc6e4401381de466436f86e50dea0c3c18984110d920cfc09c838d004605dc4b08dd2801f03c411080270e5e1bdc39887290dea1be437d8165093655c46c28e2d008603bc0098b8b04d6381c16f91e10ec21da43c787c9030e1fac0448115022e0ad46e88ddb061e05dc8528157001d004e0b2849b1b0a009c71680ef2ae2010c07886f70df605e403d8761214605fc026826b1dce381c31982df04a2004c3c3417f82ca126c6c295710086009c71680ef02f201ec3b1876f0dc20ad40bf950b1cc247742318da082ff009c24d95711b0a38b4077848f0f0e1cc401392a50212262a0b2c4af050a03c2092c0271b5a0d8c1ba81371b51044637b86f9088a136c23f40f18222009c37b87310df635dc719816504de084471e94f7092a38d407886330c6a3a6c71f817f2ae604920bfc2b51aee009c70f80ef0dc238dc34d82cb1b2a00f43df856d10ad03c671984951c6a009c70f80ef0e5e1bdc39887290df21bec07895af088a38dc6469523089a20249c5876b02e25872078c0271c3e03bc71984db01e24a7c71b4165822238cc01384a1053104de16f95e923c1044608880270e5e1bdc39887290df21bec70f8d771c7e0b8c0218137053238f410886c923c64acc3b082b50ffe4cfc4df95b31b2a113471a82b90a0e383417c854d02f22bcc54b41379aee044413780010936009c70f80ef1c7e56f471a4111804e04dc14c81110dbe1b9470f8d77000238d407780430872478434187610ec61ffc7488e3b23220e1471881650d2238348b18f8d06ca04246e281e302dd05966bb80271c3e03bc39786e31c6e1f9c2b18dc5249616948124137822209bc22b84ae824b1a4416a4111804e126c14c83010cb22532078ce3309c63652070c0430082379a013c3cf004d02ee30b916a811b1b7c372912a804f038405d8171004e1b7c37287310dea1be4145808704ea0a046bb80011bc60824020807f0ec2428c0788e312256) (ReplayFast.packedGroup 6 0x1b4c8cc8667001e1cbc39486f50df212c424888a905ca44740ff826101c9003e01386f70dea1be400780130cce00e40278d7501aa0a5402e86491b0e1b2486a8d5c80bb003c01380130cce00e40278d7501aa0a5437b86f50116357436480991b0d013e0098667007212bc007804f004e1bdc37a805d1bc2388c30f807f0ed220c414a80970116357437a808b01b2009c37b814b018e1ab47174097a3321bdc37a86f90c66098433980bb106607bc663405d8026199c0078027052a003c01c804f01de004c03e87691062199c25786f70dea1be402e86330c92025c3648df31ca2187c33980bb03ea331a04bc63323321b8437c86e30cea19c4809826104c602dc41986950f6217d202ec01301161bd43338039001e009c37c805d012e402c7a088a8812f1bd437b8d5d004e1b8439886f90df60b445ad945f01a6379c30684dd0d35022e3708139192a442202ec6cf002500e624a80972ab2466401380eb00ba042489e80390222226404d8e2a8073009c398800f01c2453416880130cce125407d86f70df2042489e805d01d6025caac91990dc21b7c37a80ef0292010408a81b702ae2acc89f808b02ca14a432e803882cb009c0c0829a82af142419b414981de1254aac8de9022a00fc092c1b71b4d0386084913d00ba03ac0078013092a025caac80e1022204946f48d8d007a0452092c0e1227a556402091e10ec61dbc08a87b31b35045633380270dee1bd473887bf0c663a6c133856d1e820e9a088c00f0026025caac8667004e38946f080410f7e47ac2b186331b8628f4133410980ba03ac0078013092a025caac91990cce009c37b86f50df2132c29584e30f5a03840e281091c4a378402091eb05ca19a405d410981c204246f48d8d09f200f411f8e710f7e0b8c17086330abe37cc6f291911bdd042602091e10ec21d8c3fa876f24fe366c27c843d09710176075800f004e017426584db09c637ac71381151b390176075800f0026125404b95592332009c37b86f9021203ecab9805d1ca637ac713847f0082478421b87610ffe493c731850b066d0426075800f012e55640708027021237ac7138d9d200e43fc3d941098e5e1cc408440eb812e5564397873101d635fc084c11112464182075c10901d6466409280fb066d0496084913d092a35f40078d71004e35d404b80130cce1cc437a86f905b235ac15f87b30ee2430ca91863304ce3d0459b4109892a35f421e84f9001e35c40138d750996138c6b5927f07021db206acd710c3e35ea069c0270122364c6c682b71b210266180894c812f004c333800f01a9004e07580d30026003c092815702921284027809902ca042401387ff214605b404b957b005a37d20b6cddd0f56377a04bce251bee388c21c80968133003c00980d3024a055c0a484a1009e02640b2c105117d026604c81098ec2478403f409985fe12843ff8165021238447098e910872548c70c84851c2a079428080991066067c70e41659bd2379ca918e911bd637bc04c889882131ffc0338027041600b47128e2308724c6c0ee85630212370c1be95988293009c7168df101de01040a4415781a6004c0078027093612547168df1009e03bc0a4c07d0ec61dbc0468df1004e38b445f80fb0f663682092c6f70dea1be40928013029214bc00986e1169d0526319915a824b0e7c05d40d381a603ae370850503f9034e6c2849b0942003c009868322b6361c036815681933614036c2791aed004e009800f00da1a0c6f8406d802601b43418d8480db01b400980c90d063962064c041002601b431980270dc21b7c06984a11c5a392433193bf01de0b84180807d019204143b08e6b0ffe1a34a918e6081a7004c03689de81930744075407f804e01f403f80e102f2029e0db8dac812f08247e1406d8026003c24d80270dea1be46c284952ae201b41ae829504c2192444c816480db37c402080271c5a03bc03e87630ede1cbc398872900da025c5c587b30f9e36840d68dda812f17bc7af8e6b0ac23742036c72f0e621ca49758b8b036e37c40138e2d0dee1cc437c82d91b420afc93f881d163d004e053800f012e004c0368e6b1c9207446c28df10082009c71682e101de03ac72c849502ca002c046c02d1c3501b6394800f004e1cbc24d88f5009e01b406480d31bde38ac72b82e1024a07140e681c91066373c6ec924b296e097c0464125804e38ac077807d21ae08fc67b85011cbe39b4348802d1c31034e01381d101a6388c72580ef05c213fc2af82548193009c71080c901de479a075c4ff047d034e0e88067004e026c03e87610ffe3a447128de905c205249438e5b1ca61a440168e128137009c07780e11c4a06dc2af92eb1b5901b60138d751af635e46be8d8305c2157c03684ff1d22074497590c3037a35b407581b71ad5004e053800f0dee1bd437c809b1e9225340b284a1002635ec6bc8d831b0e02ec39b8c7708b1004e00784a1009e126c7a4894d002627ec070807d0ec21ffc06480d305de04940a482791c75026e00780270e62026c0b682d881371ca439786e50e62149404d80f5078e14b491a416d93f6004a0b2c0271b0a38b46f88e491cd639bc077804105c205260e88503047d026e370852514c627ec265800f004e026c6c28e2d1be2368408ac2ad24fd026e37080a70a4a298c4fd84db0dc628b400780270dea)) (q (ReplayFast.packedGroup 6 0x36a425984b10ed600fc031844310364acc23f80c522e1019e8af81392a9a36a40db8d8f00bb00f41c58e98809f014c013800f008a560401682df00ba0c4c3e390d721b202043998171009d017601680530dea011400786f700ce349c16f86f70272017403f8637191e357ca2d8c0c80cf1bdc37d82b518fa013437a82cf050a088439786df0e621ca437c86e300be43243538cf1142630341cd808f158204b45c5405f8dea1bdc64f40538dea1bec1678027001e0114ac0802d00121bdc14882990442199c341800105be014c0b880810ec21da485187c90626327c864824f048641f410740538dea1bec167872f0dee1cc439486f900a6113401f90b90d4e302456040538dee1be437d805f02aa31f40db82b501ba3652022c053008a1bd437c81f505c9014e02286f90dea22a2027c36322bd0116016800f0da2360201cc9af05a100b600780271c5235d4ac0802d0ec2428c0048df70dee1cc437a8039008a387c0c38023009e378414a82090cce0fcc0fd915f036e0d8c16c8253262e45a451c404f8df21bd401186fb004e387c37b828500f638b2022c00f004e38a46ba80091bee560401c8045004e364c01687630ede435c39786f70e621be40e1885705ce0ba407682b51c46132c7138445227a30dcad78e2b012213d40fc92451c4101160138dad001e38a46ba80091bee5604022804f001e009c7148d752b0200e40fa80530dea55dc0138e1f007e00b43b190950302370c085812f0ad24baa029c6f50dee35746a3851b199202bc52c404f809e1bdc37a86f903ea137c05d404f804e0e6c70f404580721bd401180271b5a00fc0168763212a1d8486b8067008a370c085812f0ad64baa022d4b7004e387c6d6879b1baa043407b81d506e6388417581c90306468c1228e2b1c1626bc7174039805a1d8c3b78027007205e46d6403982e2009c37b86f90df64e2c0db8d93007a461404f8e23099644e2016c0270dee1be437d82571c46401c74c807d010237846c9803f02e236b470f8089271602bc89c40138012003c0138d811c0638a46f69581083e55ea004c009001e009c37b86f50df6004c714802d1cce01140458039009e014c11382b71aba385c185900b072a3242029c027001e002437b86f5002600b4733803904d61cc437c86fb00da0b64168900b0736057c0db8db88073003c0098e38805b09e471c4013804e00243728731007200b413c8013056a014c805901d06e20e6c1e380771c5a37c415f81ad1b4101de01386f70dea1be437d808b02be01dc0d58dac80ef1bdc37a86fb0da63574a2f81ab1b4d014e15a82790dee1bd4029808b14b1014e0138e2d1be20adc70d4013805a09e401c80270026002437b87310dea1be437d805320160dc41cd837500ee022c036815f05b2025c0468124812f009c053408d8dee1bd4369861d1ab901de013800f2b02019c7168df11c92374402082e1039a087473786911cc213c411f4053805a09e401380090e6200e4168806d00a6004a036c6f70dea022c85b4053804e1b847168df1013239bc1808076805b00e4013800f00265604004829b00a6402c70f8de3005a3832029c6670492009c12f8e1f1bc601b416090070ed6206c3b187570ec21ffc02080271c3e1bdc02992b3018a0b8c170851f08123d62029c041004e387c37086cb1c7e01dc52986910a2a38dc71a911300a625d4300822a80db378c0138e1f00da009c3688e1e80db401c3b5881b00821bdc37a86fb059e357411392b3018a1a9428f403980260024007802704d600e470f826b04de38f4045825f0422009cac086d300da0ad437d86f70dea011411086e102964834155829d0596317c6ca935311223a62036c6f50dee357439786f90df653dc99f8e3309da183201cc0090dc2402ca7e86968027004c1358d76802700240368d8501161bd437b80271aea003c6c086d31aba289c37d804501e61cc414d8d7101aa517c11382d905a255cc8058d7f06e20dd42788d791ade0b840e681a8801300240648683004e003c0468013001218cc3988e67013639bc32c8e59095a38f41358038811b004c004800f012e023432686591cce39bc04dc0991be209ac71e409980821b2c17182c125650236007809704ba004c00486330dee1bec3418e59277e12b4a7b8df1008247843b087ff2a463984348808c812f0024064403985b237c4ab9804123c2398489791128027002401386831c5900260098027001209ac70f40138026009c0048d75001e38a433386331bc257643b48263053620c404b4013804e002400786cd1c510026319800f0026002436486d31cd2196400786671caa12b40139581009e010480391eb0ec639743b795730f66367a004c0130c66003c131803905c602641358097004e56043198843108e1ffc3b5807d200e00240278df310a219646f4409980720b8c3198013001e098c1308e39013238fc42188470cb21ffc3b58e352ba2002442840398c66004c00786f504ba098c13086fb059e009cac086670dee00e4027805d0536026442288470f8e1dac18995d11d320ad401f83908133466433386330dbe1be4338867509be286c44e405d804e560437a805d012f19d4338807f8df21bec26f81f51ab5017642288470f8e1dac18a961d082205c419f404f9bda09ac71c4039808247849598769044e2c32009c00f1b02) (q (ReplayFast.packedGroup 6 0x27e4011803f1909008e4fe804900fa008c601826510c241ec4fc80051746090445e822121c60d3c62481291a0e01fc2b58ce080ff0f5411885b90eea531c00d920513263422011c9fd044201f403f809d0d46012412088bd13f22bac09c905f15ee0aec59f802307c60bec2338e9c80ff27e41d9407d813a012400283eb00fa2e8c1e089d280fb01244fc800500fa08d4584407d80920fac01189f9000a0c2c56b8b3f07824c8443b8221270a1b24864404f980200c4641831b013900c6018804f03f634a4024856f1a05013e353804f00f71a7c5a0404f809e001403d8c1b16fd013e03d804906a204e4027809d00fa088482f86a5183630b203ec31f1e6a00c4836407b80920d4409c804f000a027447f894b0d4e417c46682212545013e03d831f0062012409882ab1412013a03dc031009204c4056403180f601f44fc8f37006101f60248241125e22f4696807d0cce4f2c2ba830d19c101f602483fd04b6300a03dc00500cf2e8c4fc8b088093019c024407787aa0cec2c983c521423cf2036c5251789015e02b89a480cf34fc34f8d3507b202f2031c0b31681017e42f8869202a1fcc9cd8fd480bb00145a3405390d21fcca52404f99761a842e94049997e1a8469f40458d3e300a01cc0391805002600490ea80871a7c696404190da2ab201fc6a3160900c6351803080731a7c60040358d4221b465f402d800a2eda014c0b90f2d009e37f84092702417c3ae86b100960adc85e40238cda2a4200cc719230e4d4c3ef82210fb2500c57a4013853a1a5c355937f22162f0a007c6ff253a2aa43ed92a10a06082c3e040098dfe19b436786c1253a3f545bd8bd5184a21d419587dd1786212c1db4007800e003c2538009093a4efc01380870dea1be44548a95009209dc71f8e1f0d9238f2007c007010e004c39787310dea1be437d9461004612a400c8491001e0aca00cc0130df2001c00c80230952021c37d938b0dea0fb48de916e8047001c04380090dea1be40114019800e021c00486f50df20064011c28f093e1a0c13d8e3f1c6a0e6454a4019800e021c00480270dea1be439488a909a2554c1f6916f0e5e447404280130dee12a428980e5001e05747378e2d0d96399a009c007010e12940048499277e009c25186f50df222a454a804904ee00d471e400f80121b8436f94ea8013001c00482830052006400380270e5e1bdc39887290dea1be437d802d001e127424f84991be2393c2a68b9119e6089c0dd8b2b010a45bc88e8038801f00a4975802d0032002400380270dee1cc437a86f90df6003c01183ed0ada2e44679828f010a37c4009822703d600e40b0402d805200b43338009000e1bdc37086df0dea00fc331808702b900fe13b8006805b00a400c8007093a126401f80270dea1be42a6802d19f637843698dec807f009c00c80070dea1be47118e4d0da606ec0fa954c805b1bdc37a86f90a9a187c67940298012001c1478007004e1cc437a86f9001e00a416c808507da2cdc0f580d3126226bc8b740298dea006400780230dee1be4016803f008206dc6d3861f19e615b401440418e5e1cc439480f0805b1cbc3988729005a03c201fc1b71b6500b6003800904ee006437086df0dea126433180d9036e010a00cc009000e062437b86f50df20f7a009ce6b1cb2157c975400980121bd437c83ed001f021c0034009801238e40138e1f0d56001c39787310e521bd437c86fb001e38f424f84a51c6a44742fb8e3301fa03344d785bd1c1a004c01192251b2a06dc143844d1bc60b4415b816080271be439c8388801f009c70f80091c721b4c8cc80070e5e1b7c37287310e521bd488e85f701fa26bc443841d086a38c407a8301070a44c4043898f2ac5002600384a71c7a009c70f86f50df2021c36788a8800f1bdc37a86f9000e002434f80ba801307d40208045005a002400786f5009e380c0098db900ba06dc6f682291b3d004e009802d001e00240278e030082009c02295810dee1bd401f955302ba01f47338761050a428c6f682a506c60cfc21081e91c8a317400c8dcc8027003c004804f1c060104022802d0dea1be4319801300ba36e402983ec80bb009cac086f70df202240db82b500ba367a029c6f5007e04dc1b181fb067d013e01686d1000d0106007802d000e1b4471c403da762303a003c027001e0114ac0802d00121bdc37a86fb00a600f42088395075610840fb805f056a001c6fd82e1062a1f1c86b8e9900fa00fc02040078dee1bec16f83150f8e435c86c90071d3201f4003803f009e369c6d88c7d06ca451c6d2405f804e560418b87c721ae436474c807d000e00fc020804f1b620d944ed8da4809f42740db8d8b05a6365a020cd8f036e36a201ec027001e0114ac0802d0012013c14a86670d06017c01e807d21724acc3b58e03018a0b8c16e881b0a3e38246fa8691099e380201ec03f007a010408b8da680bf009cac0806300be0b7c37a86fb059e1bdc37c82430d4e21844348cf1191e357c83d87f3041e278c15294132bcd018e1608ddc809f014c00486f70df20a140278e0700c60ad4033915f011204e4aa68da880cf003c0048e0300a60a1401380452b021bdc37a86f90df605c404084b30ed653ec40d84cb05ca1794291406380a60a14004804f1c0e003c7018027008a560401686f70df2019c0b881870102) (ReplayFast.packedGroup 6 0x1564378832307aa4f6423480ab0a4a070c0cc89ab040a0abc07c404f8b6e11b4a6f855b029e11b419185b729be0f5401d803700da0bec158834112060ec2021c3d508da0e3c295864f027a0f6c0d98340808328540a3403ba85a0104292852d0b6e11b4a6f8077000a11b42db8043008214ac132886120f646bc01d84cc8083001c2db846d29be139425e804f27b20c8c03b911b00ae288402086ed0d3a0c8202bc46d22364f648dd80432a2a333c85f404f800e16dc002846d29be1a0c38a826309ca445430584bf097a46ec021832300ee446c2348e830f4a08841de404388da54542db94df2376156c1168a58808301bc23685b7092630841bc40398d3e08f201ad0c91a461d72018c0071f11004601180350022181408e91fd00621a5c10980390e8a17c406540398c0a00c434a84c50e864e0c302869723fa084c08e80ca80631cac302811d117a00c49e5899f2b1e050a018c007235a119c01c80110e5a1cac302811d23fa22f49e5934f0f02267c3048cb12486037ca5d830100821c5c01840418532021c45e8605023a4f2c4cf872b07062e24a5b85f1104100ee2bd816a8073181408e91fd117a130460582030426267c1d09232806b008c008872d0e56181408e91ad23fa22f40a28a0d08ce05ec9e5934f0f0200d401d86612b3e3f7c8ef826124ee131401c403b800e181445e91fd235a04740088145141a119c0bd93cb269e1e0401a899f0e5a1aec01d865100821d14021928d138d010e92e81e9131d0106003885d008249744c785d703462082020c355138d00ee30288bd23fa46b408e8011028a2834233817b27964d3c3c080350e56048c0a081010c0a283439684b1000e17ac9484035800e267c0028491093200ec32a91cd239e00d446e811f07ea01cc59b403b800e267c7ef803b0ca6237480e403b9fbe1cb4395829921320b1401cd3a1034e001c3048a69298621744b74035800e1bcc10b88f911ba0d1408f8f2c8023004445e8605023a4f2c4cf8f93000a1d0439681630e5647f411091ad0f02119c01a827f27ba490c57f80df2976318c14c818d010e0cbc09080c121a1004600388bd0c0a04749e5899f1f261cb40b1872b235a47f479b878108ce00d40088cb10e2200c66878119283100463a08605023a1cb40b193cb117a267c3958781235a119c01a827f080e05c400881430062542c11d8ae323823f6201ac7410e5a1cac30493a1279204ca018c605117a04749e5899f0c663e4c0b181710d7e18cc302811b0d2e2bfc9e4901c8047008c91e8023006a0dfc0188c75059a00e42b48c80807300c4011803506fe0b3463a80390ada29d201cc309004500d6011923d006a00c48eb40358062008c91e8c8280630014018803500ce2e8201ac05d006300d401886a700f500d601a8363004600c404e80390d3e1a9402185e5007618cc65e8881015e0f2462486ab075e071c55b82ab22324c1402088b1091a3f9201dc0310d4a1a7c1f08039197a27b469c80af0c1600ec15381f08087008c018953f008a1cfc0214045800e408201ac0232a2a00d2020c5d91fdd00d602280318062008c01a837f00ad00d604e803903ea00c401a81472a5d00d61bf80228063008c38c8031013a0104342804f079608843188034809f01040278ce10ad2341a027c0631a5a1a8c350804e80c7008c1848038809f32e41ec8b3a808302740208d29272e00c404e83eb065600e401192a1285e0d9c183822104920b041d78291167a34cc14982590b3101060fa8038806300c402b8c030d462bac1ec804e807300e4031803100fa00e404e804106560fac69586a31a0d01f63518c0280c71a9c01c40578062300201fc32b07d6529a01cc0232a2a01f401c8d01008210445ff8151065634aa01cc09d00fa104403183e100ae01fc01f85b900722fd4681832b07d64e94a53812904421a9465580af17363cd201cc5c52a5e00e201fc09d007e2f9c2b48bf480ff5454011406380ae018a03ec07d168201f402b80be80fb001c011873f0759015e01180570e7e0c14020861500620274575832b15d60fac6958b2c80af010430a8031013a015c5758b3b06560fac44b8b2c80af1854011809d07b2015c1bf803e80af00c4601804f8d422f7a020c09d009e290402086a9150501060278a41004616ec02b9463065e01041138aa906162ac2020c04f1482008c018804114b608841fc8ab080af008c2078031155a296c302803f0d0e181a027c04f15060f64217404f8d422ac201fc3eb007e013c547840d20f6419409593b10096088444983eb0e160cac011952f10d615a420a85c7041e1fc43ec8953001a14dca2086190bfe2ab4a888aae809f0fac9d284150fe21f64024c17512a500fe1f5801d15561f44a1c4031804600fc390803f004600c4a768b3c807f00fc699803f004600c47c98b40807f00c401f80491f26008a024c02316760dfc5908569165900fe04e8031167a00fc62383e7057a166201fc9e700e100c635180231a661a1ca0a8023804600fc0678005007e2e8c0188c85009227b40118d33009e09940388861189241ec196834b0442015c3528cbc809f012401f80231a6602dc2e9403f8d3e027401180051742279c0188c83007e012487588690166009c6238071009d009e1f3802720b500fe0248139004619bc6008031190628bc04e40238062)))) (q (q (ReplayFast.packedGroup 6 0x10a02ec6f113a1010e8cb804300bd00ae015855c80870aac05785bb008628243a2805d00cd01160408fe6805b00b40358005008a0af416740819fd216247b7400f801e02042aa40998016017a04bc7af06b102560ec92f48047168401140918b4a008a047c1a1004502362d78022810316ac011407f812a0232023d3d106910056023801480f7108c931407187aa01c2006c069001901e61e98a7c80cf564c4eb403d859e019c350869f007a0f6400440758abe15849374071868610c2018c12700e90026004803080d700240b34067801230aa032c0090275017e004892a80a3002452c40458012326a01ec009170900ee0048bf08073002467f402d8012317a013c3c32721004e5de8022801f14f401140098012003c013806507c2002c00b8a2126324664232813d0436262c009400f801e002401385b90e321d1402240278012002c01383a2801f003c013d1bb0011003e007800900160e8a007c00f13f207cc03690be8033021c80c4009801227e400c4009845e00644fc8039007604e400c8009001e15d42b58d0b139a470c036802d00e2476c0138c40807707d401d8039001e15d46028bc71a921c141f5803d0e3628bc6a2403d801e017c6a2403b801e1c6410080ba807307d400e800f003227e4a0740359e6e0cca00cc019006a3cdc51d40358ad6006479b8392805b003c68b4019801e01e486a400980123cdc4fc895c8013003c5648009000a2e5a004c00f005a0014050801916e600d45bd83e70d46017c0288008806b001403682c28033003c00c8201198d0066002800f120e0b0c03b8a66802f14f429f86ed08d60b6a009c489055217543d88a0b05a1003e352869f002e003c01e919908a201ea007c017007a0ad430a871900760d448cc86a5007200d4333866f0cd601fc61a947117c6334463285790c162a24043800f186202040d292010bea424c257400f87d60cac0078013060e006201ac6a5007600f41a880170d3e51c45f18cd118ca1c6c1f588690fe600d4a528c32806b0f8426b8035014100ee01d803900ce46640358017029901ae01e826510c2209c19d8b81055627441f1818d18b21aac34c84b523ee02040114067802e2b4a01dc03b0072005c0f986150af21ed201dc01715a61a9413288690fe6005ca528810807300e400bc017007a1c642dd83e103e6019a00bc331016e0994430803d002e0cec01d81290cca0884224403b86760f8400583470b765184057826510d21fcc4308827038628940c6819900460234081803b00d6062c10291f70a4e51da046c199033a02bc1f08a090916039a035c3070076105c1664017816e0994430803d00160cc43ee907b002e0cbc2bc905880975674038403d8d4e00f434f8b5d0dfe236c4708719000a0b3c1a8839504ca219c42088610fba41ec42f8139082207ec0988b4b15fa547c871804b0d4a088c58d806b0492407412f82630d3a2d5c2fc86ef0dce25d43218f0b0d561acc087843f0d3224dc0ee81b109821f0c3dd802306220a842e1936f1f7e3f2c1f1836c80d7012c1b18001041a47e48c3818d021a0f8c0358c990bfa47bc785853b0045022e2cf802280a725e4011403d8d4e185411b84d304ca185401e869f0672014c5ae407f8e32136203dca890ae632ca01ecb8307aa029405b802304ca0cec34f86a716ba0dec59a403180f600f4018407b811600f40f98c90807b00f403d407d91ba274201ec08d1ac234642e48709007a2d4c03e873d10fa1fcc209830b1ab901f603f8d60807b358403f8d611a321c2404685c90e7a21d443e907b0fe6104c183807d14324c048838221014600f203ecc5508221b7403e8a58811b358468c808f011a3152047c709011e32441f38091273e1cf2048c005176a0cb40478c9107ce16bc2c285bd0b9a024483d87dd069a0d2ca4683b9021a012c105818d0326168c3cf87a904560ad426090968123023c4bd8c90811f296403681f30115023652c80db1255022e5618d470ae23462018c031192101fe52c841100fe1b72044c611049902060d085af05560d7c8968a7b01ae240a03fc3e307d62e04607407d857a24aa03dc005176901de05782ab0f2e441c0388afb04720c6446e81be80df01dc0374017a1c6439c110801680ef27e4581406f80de31e2039d08305ed01be34f8c7a800f001c687406d800e51fa033c00710e10176003841a809f001c08c4043800e3e42020c0071e4500ee003842a8037001c2f6400b800a1d24021923d08da4f649f88043210a1ba401d846d00ba1a2c00d92170dda14cc1c7837f0b6e156c005825d246e066c033849d008206dc27540418a321aac12e871f0e5a48f401184b509ba013c110806d0082162c2f4406d832a05a499a82f1294e1f3464588a517a5019e1c781b7027d002e02190850d16006c01d846d27b2030c90b85d9247a14fc01185b71dce0a0c13b845f0016018c24e91d880c7101c1ab87b902a62b8c2df8fb880bb010c84286e92559015e387836a809f445414a82d706a9010e23686b508da4f6400d9217007617640ad80ff008611b49ec803b009e13bc85f404f88da013c52c8037005e16dc05783a526c1010e2038042809f11b42db94df0ab5010e19f8d651fb9006e021804f08da0c8c2db94df07aa00ec2ac81e10dda150402b801b00da0bec1a08c11120642ca02bc5b708da) (ReplayFast.packedGroup 6 0x32ba009c0130d4a00ea009ccb30ae22a22008c69f01390026014801b000a02b404280b301961cac39686e9002200cc00480e713b603d405e93830026008c08280eb1356002c05781c328564e2c133849300c5008e00d80b3015a1cac04286e9001202f49c180130196276c07380330e5a00443738c0714c6032ca8584a900321e0c136827313d1004e05e80f50116008c0e989230186301a004c0850dd202b439580cb0166006c0438013020a4064004803d0a4a4e0c045950b09b612ba01ecf4910324a444ac808a8013032c00d80b30022004c004950b092a141ca408f44801302cc4f780cb003600240198087002612bc01e8f49103227cc4a6816f03ce00649969138807b032c0438013095e05f4292801b010a1b9c5314033819602b439680850dd600448fd80a1017e036445f807b172a01e2008c0850dce032c01e8011017e03645a74011807a004404286eb015a1cb40658009003600cc1e283c72016492c0e98045052601a402c404580aa2fa201ec011010a1b9c065801b01ca325402240338022032c05980090036001401e80db00d2040c0709123270600cc00c8493010e013414b4033800a0314019816e807b032c0048005007a31f446180050012004402a8247042201160438298807b021437384bb0525004605980bd003603d406580d5000a002407389db270602143758a6101fa00544d58f3d00220a4c13386e704324832008c04d2606124c00c40098036010c00480ad010a02cc39686eb0dce4f2c0778629023a0044a628a0d08ce11dc01e8013017a1dfc03880bf117d00f67a4803d0161004602180ad010a1b9c31480ef0c564f2c00d80111962490c22280e301f20ea200cc0a1003100be0228b6d0131008601b802f00420bea00cc357019e035c03a8fb880270064009403d807a5092004cc57001101de01e807680c700f403140ffa8ae002207dc03d026903e6083800881ef00f411940f5807a4f42079c03d08c103c601e8b9a81df3e1c00440ed801200f410a40eb807a5082073c03d0d7d01e601e807881cb00f454d40e1807a566a06fc03d1409037601e81be81b700f41eb40d9807a06d206bc03d0f71035601e902c81a7222c00440d198ce0022067c03d15c5033601e8c7e8197505400440c9807a4fc2063d4ed0011031601e8e96818700f4a8640c1a59e002205fc03d28d102f601e94848177515400440b9a106002205bd265001102d6828800881671c9c00440ada05e0022055c71f0011029e39f8008814b1c44004406f807a01ba051c03d0599028601e8406813f00f4647409d807a29da04dc03d14f1026601e8b7c811300f45ec40858e4a0022041c03d160d020601e8b0a80fb00f46444073807a19f2036c073001101ae95b800880d300f432d4067875e0022023c69f0d421a8c5f58bdd07b22b9a016c03d0206011a00ac03d23a500060028195001200f400083af073a048400a802d00ce0fac2b6806e80cf002400083af02420e742b680b4808b00f45af8b60805b00f416683eb16c50056004801500020ebc090839d0e7e452c345871f0dd616d42fb911d13b61d3c13b802d1ff63d0c7d9856d02ea0bdc78c8639271646f47f9402d807a101c0da83d50bc500562da8009007a1a2c39f914b00020ebc090839d16c62e1c0ac85f713b61d3c7a58f43051245cc7a68f330d922e3a009c03d00124f74a1980870d16418c37384b3180e542c22180e301a229841938f87292627cc89c81e68003002401e800523d200b400a804501060214a4293d12a1a3a5c4d5938303ae004c046805302aa008c37883cd27f600f40168001018242aa032d5150011011600491e9005a0054004868b27ba1c94258902f0e9e1ba4a85872b011500b6004868b2866021c9ee90632a2a40bc374874f2a161cac04580450356533200dd3dd00110056000802d003500060008e8502e200540bb8f3a802b0024a8a89da8003002401e800102e20054a868e9703ae0e0c13d9414802b47a40044001801247a401e8e971e7600040db81751e2d000601e8eed1d2e3cec03481712a1a075c7ed81d91fd2521407e93d113563dbc0e28065000209ec13682731fd63e647e78ee50f66005417081910eda3fb47e481db0d7e19643488ffe80cb00f400481712a1a075c7ed81d91fd23a5c79d836527ba158435f949717f9017e004800b06fe299a02ec2ed035d01460028b8e80970e740044027811a009a021c687001101060b98194806700cc63e82f2807b48f4004403b99e215a468b402d805a522c55e402d8b9600b201cc5710ada0072016c5c3153d00ae340800880531a2c004401b93de3fa2004c00923760262004c00900ca00244fc805e80133cdc0048051003600a42d98041005900a6172800980521a7c4fc80088053019434f8f370011009e0478022804b0cac385886a8037010c036801b0332067401480270096009492c9101005500a6021806d005200941ea82ab078a54ec378833c805347ec021801b0676023c0c6806d004a00a4414887701122adc25a86ab23ee00e41669385007500a682b8043066a00f4194801b00da4e8c012802880370f54514804300da00941ea805d00ce006c2ab806b004a0aac2ae8303234101ae019833c8037010c03680250b6a0f5403580af000a006c0e181f5271640c4830807c80d7465c02f406783d6)) (q (ReplayFast.packedGroup 6 0x2c096800d19bd004e00587d90fe2028c07f80cd0829003e0058003000204b40048bf319be028c60e8c3f01fe003600580388013002c0008003025a028c004800d17de01240058003000204b486980a2801b002c0048001000604b4051800d00821a8c20a87ed213e1a7c80a90e5003a0bdc0c78b1e801b002c0048001000604b405180b9001a0cac9cf92db077e0bda006c00b0146427c00d400980160004001812d014603341f58bef01fe002c00b80408003000c009800100ca03fc0174001800605c4007836313b6007c06086fd004205e40ba8025002a0024000804500f639ea004c6ab1d110006005802502ea179409480090b4e0002004c02501821ba40b8836313b6001c2f985ef00120034011806e801305c44ed80070116542c01380a100320024627400d801615b42e58b8d001a3d3a012c00b172615b45ce4023a13e01b200fc0030027002c00f8039170d003e0078065001606542bb8b62801f031c0328ad10d462daa001c013000a003c4fc8a67002600140328025014200bc0158003001e27e40b88f350046001c05e802d01ce070498284928057031c0074003801e031c0078037007a01140328005002600944fc817100560b1c164800b032a00bc050800701be01cc05e80e7038a000c9c5802d09260702016c0071761000e7878e771e3a3c4c07880031e363c7c104808d01d2170431b805c805700dc0078319233205c41f082d70152001c01681ad036e00c49064025801e019415580250632037437780072419009600780c7001e4c04015910700b60aac8cc807113161654222844b13f612aa00ec00b0ae2335a007c013003a00140078092803b003c00280130d3e2d42007c005001e004c21380130ae2065406086e7280e2322007c01302e2002c002800f00a10056037800b0ada028a009c013004a005400e80650ada2fda00ec0c7003a005400980650d4615b4574401d802a004c032856d17f100560058025002a004c00e806500162fbc5f2870901fe002c0668bc11a5e439c14e87cd202a1cec9ab86ab1fbe2fb2012c0130aee002c032857117c9005e00580650aee011a00ac00b002600540328bf2802b15b4009806517f9004e0058013014615b40374013a0ca41ec3f789e3002a15b4692869f0d421a8c00940158016419483d87ef13c633f4832907b0fde278c005869f0d4233d479b8ca8802732dc68d83d91671002e01485b9001602ac37485550026154a005c0150e56154c00591bb002e0e8a006c065001a1ab40128c0d13f200d2012c033001b003400286ad00760086007805f171d003e090856d1731003601080250d5a1aac01f8021001a21d419587d706d201ba006c00d00421c1c19585fb10b241ec8328129001e152c051400f80de14e40074021801a17ec195870707d6434c4a9952f082a1fbc42c8565004100fe1f18081156e03ea012c6a7001b1ab4006809f0086003435686ab053e1f343ea923b065600ec04d806f06c618cc3558f5502b2015ca8587370c6e18fc7a3951d20050036012832b0e0e012c31d824b007e254c026905710924ec48328225009e4a840298565039e044ca55800d0f2214dc84a812e80a705d4832404f804a013482b93da809b0fac4e9403f87d600fa025c3eb0656413c01fc7d70fb241ec3f893b8804b1ab4012809f13f20202012c6ad004a0cac35683eb007600fc4fc8d2b148d00fe01d83eb1a562b02012cb3513f2345a010c06f0e0e0fac2fd832b0d5a008420987ef20f621641a68533025200ec552812d28a2336a010c06f0e0e1acc35683eb0d4e00848698953049617ec1958307082a54bc01f87ef039e088483d87dd10b20d340878b352602310c2c3836e80430fac012401f8aee010200ac03b002611d42328007002a007c073800f017a032400580eb0042075c0ea82fb012a001c0328029180e00240314021801603ac061806a803f004c2dc85550dd200a4060401588ca001c249849701a602f2009c465000e007c0098493092a46f406880bc802711947af801f0aa216e423a80070026128c252802b001203f403281ab009606e409e804d01a203cc00a802101ce018a026c0b713dd012e2dc80530122143c9c1868d016a030446c86eb043d002613b8008808b0a24004403d84e2002201bc27d001100ae1418008804709ac004401f830e0022009c029096200240c3800b01d606e405d40078056002403380a50156007c39580070026155407680af002d004e00380a50156029c064801f0e5a06dc0a7813d002603cc4c593148027001c05280ab014e053c06480370435001e05280ab014e007c01e8007031e004a003c0a70e5a1cac05280af2236524c01180f103863cd40e9807f2616182c0034023800a0184011403d8012029405580a7019202f407a801f0e5a1cac0758105001602bc4d581c3000a4e2c01e82d9086609c40118471222a5202011c0a50046055201ec0a51316008e305804e803f007c00591bb0745007e01d801f0046113c01e86a30ae22c7a01ec57119b5008e01d801f0aee15a4501401f814a02ac053803b00ca00740028023032a0a8c00f8b4b11ce4df4316401f8d462ae400f8d528077019c004403380121a7c3538615000a012c04b8aef126a2dac04481cb00ee2f2a009c0131985008e03e86a30105006e5f6812d16d1004e00987b50ae2) (q (ReplayFast.packedGroup 2 0x48400683e1015e518434f8ac503960cbc155807115f603da006c001150d002600080c7150d001e000800502422b34003806514b9001e0058ac101362a5c1f593a502521ed42dd8a8707c202bc440800703860cbc20a8ac7011e28fc3f640038f6a000600280650002000c004800f001a000c0968012801b) (ReplayFast.packedGroup 1 0xa401d80050002000c79b83b4800b27e4001c001000e00440058009000616ec00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33896 : (runProg 6 (evenMask 217) (s33896,get4 s33896 0) p33896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h80 h84 h100 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7820,(R u1 Z3 1)⟩,⟨(R u80 Z803 80),Z4666,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1590,Z5482,Z1590,Z1590⟩,⟨(R u57 Z2522 57),Z6426,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3982,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1009 84),(R Z4850 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1765,Z5625,Z1765,Z1765⟩,⟨(R u84 Z2701 84),Z6818,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z367 71),Z4286,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z5237,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z5789 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7028,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4518 u107 107),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1386,Z5367,Z1386,Z1386⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6010,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3388,Z7396,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z4699 u120 120),Z864,Z864⟩,⟨(R u80 Z1638 80),(R Z5512 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u54 Z2579 54),Z6498,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z270,(R Z4038 u120 120),Z270,Z270⟩,⟨(R Z1046 u53 53),(R Z4870 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1856 100),(R Z5708 u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6896,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4339,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),Z5269,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2055 u36 36),(R (R Z5810 u107 107) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3119,Z7158,Z3119,Z3119⟩⟩,⟨⟨(R u78 Z635 78),(R Z4556 u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1431 84),Z5391,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2344 u125 125),Z6094,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),Z4776,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1675 1),(R Z5553 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2635,Z6570,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z314 7),Z4215,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u54 Z1089 54),(R Z4891 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u117 Z1905 117),Z5732,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u54 Z2879 54),Z6926,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u78 Z477 78),Z4382,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1279 121),(R Z5289 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R (R Z5836 u120 120) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),Z7258,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4591 u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1475,Z5421,Z1475,Z1475⟩,⟨Z2403,Z6182,Z2403,Z2403⟩,⟨Z3525,Z7634,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),(R Z4812 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1738 u36 36),(R (R Z5585 u120 120) u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2662,Z6666,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z331 71),(R Z4244 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5208,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,(R Z5765 u120 120),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6980,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z519,Z4430,Z519,Z519⟩,⟨Z1340,Z5314,Z1340,Z1340⟩,⟨(R u44 Z2196 44),(R Z5862 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3351,Z7337,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),Z4623,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5458,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6358,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3595,(R Z7751 u28 28),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7852,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4672 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1602 u127 127),(R Z5493 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2542 121),Z6446,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z194,Z3996,Z194,Z194⟩,⟨(R u84 Z1013 84),(R Z4856 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1790 u36 36),(R Z5635 u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6867,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z387,Z4295,Z387,Z387⟩,⟨Z1191,Z5241,Z1191,Z1191⟩,⟨(R u71 Z2012 71),(R Z5794 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z7044,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 Z589 80),Z4527,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1391,Z5375,Z1391,Z1391⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨Z3415,(R Z7502 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R Z4722 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1643,(R Z5518 u120 120),Z1643,Z1643⟩,⟨(R Z2607 u118 118),Z6514,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4048 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u117 Z1056 117),(R (R Z4875 u107 107) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5716 u127 127),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6905,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z440,Z4347,Z440,Z440⟩,⟨Z1235,(R Z5274 u120 120),Z1235,Z1235⟩,⟨(R u100 Z2061 100),Z5817,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3200 126),(R Z7217 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z651,Z4564,Z651,Z651⟩,⟨Z1436,Z5398,Z1436,Z1436⟩,⟨(R u126 Z2377 126),Z6118,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3491,(R Z7592 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z4782,Z917,Z917⟩,⟨(R u65 Z1695 65),(R Z5563 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,Z6594,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),(R Z4220 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z4896,Z1105,Z1105⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨Z2885,Z6931,Z2885,Z2885⟩⟩,⟨⟨Z481,Z4391,Z481,Z481⟩,⟨Z1296,Z5293,Z1296,Z1296⟩,⟨Z2136,(R Z5842 u127 127),Z2136,Z2136⟩,⟨Z3318,Z7277,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R Z4598 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1497 u125 125),Z5426,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2412,Z6202,Z2412,Z2412⟩,⟨Z3550,(R Z7647 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R Z4817 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1743,Z5610,Z1743,Z1743⟩,⟨Z2667,Z6686,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z335 7),(R Z4251 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5213 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1974 u118 118),(R Z5771 u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2956 121),Z6989,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z541 u107 107),Z4439,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1364 u28 28),Z5322,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2243 44),(R (R Z5872 u120 120) u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3357,Z7348,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4631,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1558,Z5466,Z1558,Z1558⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6374,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3611,(R Z7760 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4683 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R Z5498 u127 127),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4014 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z4861,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1797 100),Z5641,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2761 117),Z6888,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4315,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1204 u20 20),(R Z5259 u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2019 71),(R Z5800 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4535,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1422 84),Z5380,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6054,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z7510,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),(R (R Z4727 u120 120) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u80 Z1651 80),Z5536,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2612 u118 118),(R Z6534 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z296,Z4196,Z296,Z296⟩,⟨(R u117 Z1067 117),(R Z4880 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z5720 u107 107),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2834,Z6916,Z2834,Z2834⟩⟩,⟨⟨Z464,(R Z4358 u120 120),Z464,Z464⟩,⟨(R u57 Z1248 57),(R Z5279 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z5822 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3206 126),Z7235,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4571,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1443,Z5403,Z1443,Z1443⟩,⟨(R u126 Z2386 126),Z6134,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z7598,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4797,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1703 65),Z5572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6626,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z4227,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u118 118),Z5193,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1928,(R (R Z5751 u120 120) u127 127),Z1928,Z1928⟩,⟨(R u54 Z2894 54),(R Z6961 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u78 Z485 78),Z4399,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1317,(R Z5300 u120 120),Z1317,Z1317⟩,⟨Z2171,(R Z5850 u120 120),Z2171,Z2171⟩,⟨Z3323,Z7292,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),(R Z4603 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1533 126),(R Z5434 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2423,Z6226,Z2423,Z2423⟩,⟨Z3566,(R Z7696 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z4828,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1751 100),Z5615,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6713,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z4271,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5221 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R Z5776 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z7003,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,Z4447,Z546,Z546⟩,⟨Z1372,Z5333,Z1372,Z1372⟩,⟨(R u44 Z2249 44),Z5974,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3375,(R Z7359 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4647 u127 127),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1566,Z5471,Z1566,Z1566⟩,⟨(R u80 Z2490 80),Z6394,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3616,(R Z7768 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4688,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1633,(R Z5506 u120 120),Z1633,Z1633⟩,⟨(R u54 Z2567 54),Z6482,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4026,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1021 84),Z4866,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1848 100),(R Z5646 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6892,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),Z5263,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,(R Z5805 u107 107),Z2030,Z2030⟩,⟨Z3071,Z7140,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z628 78),Z4546,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1427,(R (R Z5387 u107 107) u120 120),Z1427,Z1427⟩,⟨Z2334,Z6070,Z2334,Z2334⟩,⟨Z3430,(R Z7526 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),Z4771,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1663 1),Z5544,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6550 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z306 7),Z4210,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R Z4886 u120 120),Z1079,Z1079⟩,⟨(R Z1894 u53 53),Z5725,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2851 u53 53),Z6921,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z470,(R Z4366 u127 127),Z470,Z470⟩,⟨(R u121 Z1271 121),(R (R Z5284 u107 107) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z5829 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7250 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4584,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5409 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6150,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3519,Z7615,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),(R Z4804 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1729,(R Z5578 u120 120),Z1729,Z1729⟩,⟨Z2658,Z6646,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z4235,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),Z5201,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u54 Z1943 54),(R Z5756 u107 107),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z2946 57),Z6973,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R Z4412 u120 120),Z503,Z503⟩,⟨Z1336,Z5305,Z1336,Z1336⟩,⟨Z2187,Z5855,Z2187,Z2187⟩,⟨Z3328,Z7320,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4616 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 Z1541 126),(R Z5440 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6282,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3575,(R Z7734 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3884,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1005 84),(R Z4835 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1755,(R Z5619 u107 107),Z1755,Z1755⟩,⟨Z2694,(R Z6754 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z363 71),(R Z4278 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5228,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z5781,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7021,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u44 Z561 44),Z4462,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1378,Z5345,Z1378,Z1378⟩,⟨(R u44 Z2258 44),Z5994,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3382,Z7383,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4654,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1581,(R (R Z5478 u107 107) u120 120),Z1581,Z1581⟩,⟨Z2507,(R Z6410 u28 28),Z2507,Z2507⟩,⟨Z3633,Z7781,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7830,(R u1 Z4 1)⟩,⟨(R u80 Z804 80),Z4668,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1591,(R Z5485 u120 120),Z1591,Z1591⟩,⟨(R u121 Z2535 121),Z6430,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3984,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1010 84),Z4851,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1787 u36 36),Z5626,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6839 u28 28),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4290,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1175 71),(R Z5238 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R Z5790 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z7034,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z580,(R Z4519 u107 107),Z580,Z580⟩,⟨Z1388,(R Z5370 u120 120),Z1388,Z1388⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6018,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3390,Z7489,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z4703,Z873,Z873⟩,⟨(R u80 Z1640 80),Z5514,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2584 u58 58),Z6502,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u78 Z287 78),Z4042,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1049 u53 53),(R Z4871 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1857 100),Z5709,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6898,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4342,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5270,Z1222,Z1222⟩,⟨(R Z2056 u36 36),(R (R Z5814 u107 107) u120 120),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z3120 u108 108),Z7176,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z638,Z4559,Z638,Z638⟩,⟨Z1432,(R Z5394 u120 120),Z1432,Z1432⟩,⟨(R Z2345 u125 125),Z6098,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3447,(R Z7589 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z4777,Z907,Z907⟩,⟨(R u65 Z1689 65),(R (R Z5556 u107 107) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,Z6574,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z315 7),Z4216,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1095 54),Z4892,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u117 Z1909 117),(R Z5735 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u54 Z2881 54),Z6927,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u78 Z478 78),Z4383,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1280 121),Z5290,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z5837 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z7260,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4594 u107 107),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1487,(R Z5422 u107 107),Z1487,Z1487⟩,⟨Z2404,Z6190,Z2404,Z2404⟩,⟨Z3545,Z7636,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z4813,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1739 100),(R Z5586 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2663,Z6670,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),Z4246,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5209,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,Z5766,Z1963,Z1963⟩,⟨(R u121 Z2952 121),Z6981,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z522,Z4431,Z522,Z522⟩,⟨Z1341,Z5317,Z1341,Z1341⟩,⟨(R u44 Z2198 44),(R Z5866 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3352,Z7338,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),Z4624,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,(R Z5461 u120 120),Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6362 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3596,(R Z7752 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),Z4674,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1603 u127 127),Z5494,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6450,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4006,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1014 84),Z4857,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1791,(R Z5637 u127 127),Z1791,Z1791⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6884,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4302 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,(R Z5244 u120 120),Z1197,Z1197⟩,⟨(R u71 Z2013 71),(R Z5796 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z7046,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4530,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1392,Z5376,Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),Z6034,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3417,Z7503,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R Z4723 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u80 Z1646 80),Z5519,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2608 u118 118),Z6522,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u78 Z291 78),Z4191,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u117 Z1058 117),Z4876,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5717 u107 107),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2825,Z6908,Z2825,Z2825⟩⟩,⟨⟨Z450,Z4348,Z450,Z450⟩,⟨(R u57 Z1239 57),Z5275,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2067 100),Z5818,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3202 126),Z7220,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4566,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u84 Z1437 84),(R Z5400 u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2380 126),Z6122,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R Z7594 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4788,Z932,Z932⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z6602,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z4223,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z4901 u120 120),Z1108,Z1108⟩,⟨Z1924,(R Z5744 u120 120),Z1924,Z1924⟩,⟨Z2888,Z6947,Z2888,Z2888⟩⟩,⟨⟨Z482,Z4392,Z482,Z482⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5295 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2140 44),(R Z5844 u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3319,Z7285,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R Z4599 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u125 125),(R Z5428 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2413,Z6206,Z2413,Z2413⟩,⟨Z3551,(R Z7649 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),Z4820,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1746,Z5611,Z1746,Z1746⟩,⟨Z2668,Z6702,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z337 7),Z4255,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5214,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1975 u118 118),Z5772,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2957 121),(R Z6995 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4442,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1365 u28 28),(R Z5324 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2245 44),Z5954,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3359,Z7350,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4639 u120 120),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1560,Z5467,Z1560,Z1560⟩,⟨Z2482,Z6378,Z2482,Z2482⟩,⟨Z3613,(R Z7761 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4684 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5500 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6466,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4017,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1018 84),Z4862,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1817 u107 107),(R Z5642 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2764 117),Z6889,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4319,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u20 20),Z5260,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2021 71),(R (R Z5801 u107 107) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z7098,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4542 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1423,(R Z5381 u127 127),Z1423,Z1423⟩,⟨Z2323,Z6058,Z2323,Z2323⟩,⟨Z3425,Z7511,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R Z4730 u127 127),Z895,Z895⟩,⟨(R u80 Z1652 80),(R Z5539 u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2613,(R Z6538 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z302 7),Z4199,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1070,(R Z4882 u127 127),Z1070,Z1070⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z5722 u107 107) u120 120),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2843,Z6918,Z2843,Z2843⟩⟩,⟨⟨(R Z465 u14 14),(R Z4359 u120 120),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5280 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z5825 u120 120),Z2083,Z2083⟩,⟨(R u126 Z3209 126),Z7243,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4578 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,(R Z5405 u120 120),Z1447,Z1447⟩,⟨(R u126 Z2388 126),Z6138,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,Z7600,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),Z4799,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5574 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z6630,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4228,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),Z5197,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1931,(R Z5752 u127 127),Z1931,Z1931⟩,⟨Z2897,Z6968,Z2897,Z2897⟩⟩,⟨⟨Z486,Z4403,Z486,Z486⟩,⟨Z1322,Z5301,Z1322,Z1322⟩,⟨(R Z2183 u108 108),(R (R Z5851 u120 120) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3325,Z7308,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4610 u107 107) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 Z1535 126),Z5436,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2427,Z6230,Z2427,Z2427⟩,⟨Z3570,Z7699,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4829 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1752 100),(R Z5616 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6719,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z344 7),Z4272,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5222,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7006,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z548,Z4451,Z548,Z548⟩,⟨Z1373,Z5334,Z1373,Z1373⟩,⟨(R u44 Z2252 44),Z5978,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3376,(R Z7361 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z4648 u127 127),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1574,(R Z5472 u127 127),Z1574,Z1574⟩,⟨(R u80 Z2495 80),Z6398,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3619,Z7777,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z4690 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1634,(R (R Z5507 u120 120) u127 127),Z1634,Z1634⟩,⟨(R u54 Z2572 54),Z6486,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z247,Z4027,Z247,Z247⟩,⟨(R u84 Z1022 84),(R Z4867 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z1850 100),(R Z5650 u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6893,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4331,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R Z5265 u120 120),Z1210,Z1210⟩,⟨Z2044,(R (R Z5806 u107 107) u127 127),Z2044,Z2044⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7142,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4547,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1428 84),(R Z5388 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,Z6074,Z2336,Z2336⟩,⟨Z3441,Z7567,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u84 Z903 84),Z4773,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1666 1),(R Z5548 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,(R Z6558 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z308 7),Z4211,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z4887,Z1082,Z1082⟩,⟨(R Z1897 u53 53),Z5726,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),(R Z6922 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4367 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1274 121),Z5285,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z5830,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7252 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4586 u127 127),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5410,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6158,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3521,Z7630,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z4805,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1734 u36 36),Z5579,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2659,Z6650,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),(R Z4241 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨Z1951,(R (R Z5758 u107 107) u120 120),Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z6975,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R Z4419 u127 127),Z514,Z514⟩,⟨Z1337,(R Z5310 u120 120),Z1337,Z1337⟩,⟨(R Z2188 u108 108),(R Z5856 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3331,(R Z7322 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4618 u107 107) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5441,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2449 u107 107),Z6286,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3589,(R Z7736 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3885,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1006 84),Z4836,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1756,(R (R Z5622 u107 107) u120 120),Z1756,Z1756⟩,⟨(R u100 Z2695 100),Z6755,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4279 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5229,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R Z5786 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7024,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4466 u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1379,Z5346,Z1379,Z1379⟩,⟨(R u44 Z2261 44),Z5998,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3384,Z7389,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4655,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1582,(R Z5479 u107 107),Z1582,Z1582⟩,⟨(R u57 Z2509 57),Z6414,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z7789,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7831,(R u1 Z5 1)⟩,⟨(R u80 Z809 80),(R Z4670 u127 127),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1600,Z5488,Z1600,Z1600⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6438,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3986,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1011 84),Z4852,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1788 u36 36),(R Z5629 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2706 100),(R Z6843 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4291,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1177,Z5239,Z1177,Z1177⟩,⟨(R u71 Z2007 71),(R Z5791 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7035,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4520 u107 107),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1389,Z5371,Z1389,Z1389⟩,⟨Z2295,Z6022,Z2295,Z2295⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z881,(R Z4707 u127 127),Z881,Z881⟩,⟨Z1641,Z5515,Z1641,Z1641⟩,⟨Z2596,Z6506,Z2596,Z2596⟩⟩,⟨⟨(R u78 Z288 78),Z4044,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1051,(R (R Z4873 u107 107) u120 120),Z1051,Z1051⟩,⟨(R u100 Z1860 100),Z5710,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6899,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),Z5271,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u100 Z2057 100),(R (R (R Z5815 u107 107) u120 120) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z3121 u108 108),Z7203,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z641,Z4562,Z641,Z641⟩,⟨(R u84 Z1434 84),(R Z5396 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2346 u125 125),Z6102,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3449,(R Z7590 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z4778,Z909,Z909⟩,⟨(R u65 Z1692 65),(R (R Z5558 u107 107) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,Z6582,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z316 7),(R Z4218 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z4893 u127 127),Z1103,Z1103⟩,⟨(R u117 Z1911 117),Z5738,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u54 Z2882 54),Z6929,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4386 u107 107),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1282,(R Z5291 u127 127),Z1282,Z1282⟩,⟨(R u121 Z2128 121),(R Z5840 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7262,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z705,(R Z4595 u107 107),Z705,Z705⟩,⟨(R Z1495 u125 125),Z5424,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2407,(R Z6194 u28 28),Z2407,Z2407⟩,⟨Z3546,Z7637,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨Z958,Z4815,Z958,Z958⟩,⟨(R u100 Z1740 100),(R Z5605 u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2664,Z6678,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z333 71),Z4247,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z5211,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u118 118),Z5768,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2953 121),(R Z6982 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z525,(R Z4434 u107 107),Z525,Z525⟩,⟨Z1358,(R Z5318 u107 107),Z1358,Z1358⟩,⟨Z2202,(R (R Z5867 u120 120) u127 127),Z2202,Z2202⟩,⟨Z3353,Z7340,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),Z4627,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,(R Z5464 u107 107),Z1554,Z1554⟩,⟨Z2454,Z6366,Z2454,Z2454⟩,⟨Z3609,(R Z7753 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4675,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1604 u127 127),(R Z5496 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6454 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1015 84),(R Z4859 u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z1792 100),Z5638,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2757 117),Z6885,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4303 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,(R Z5246 u127 127),Z1202,Z1202⟩,⟨(R u71 Z2016 71),(R Z5797 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z7063,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4531,Z599,Z599⟩,⟨Z1393,Z5377,Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z6046,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3420,Z7505,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),(R Z4724 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u80 Z1649 80),Z5534,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2610,Z6526,Z2610,Z2610⟩⟩,⟨⟨Z292,Z4194,Z292,Z292⟩,⟨(R u117 Z1062 117),Z4877,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 Z1867 100),(R Z5718 u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2830,Z6911,Z2830,Z2830⟩⟩,⟨⟨Z456,Z4350,Z456,Z456⟩,⟨(R u57 Z1242 57),(R Z5277 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2069 100),(R Z5820 u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3203 126),Z7225,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4567,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u84 Z1438 84),Z5401,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2382 126),Z6126,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,(R Z7595 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z4793,Z935,Z935⟩,⟨(R u65 Z1700 65),(R Z5569 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6610,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z320 71),Z4224,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R (R Z4902 u120 120) u127 127),Z1114,Z1114⟩,⟨Z1925,Z5745,Z1925,Z1925⟩,⟨(R u54 Z2890 54),Z6950,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u78 Z483 78),Z4394,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2151 44),Z5845,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3321,Z7286,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),(R Z4600 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z5429,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2420,Z6214,Z2420,Z2420⟩,⟨Z3563,Z7654,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R Z4823 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1749 100),Z5612,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2671,Z6706,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z4259,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5215,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u118 118),(R Z5773 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2961 121),(R Z6996 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z544 u107 107),Z4443,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1368,(R Z5326 u127 127),Z1368,Z1368⟩,⟨(R u44 Z2246 44),Z5958,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3372,(R Z7356 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z790 80),(R Z4640 u120 120),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1563,Z5468,Z1563,Z1563⟩,⟨Z2488,Z6382,Z2488,Z2488⟩,⟨Z3614,(R Z7762 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5501,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6470,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4019,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1019 84),Z4863,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1845 100),(R Z5644 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6890,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),Z5261,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5802 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7112,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,(R Z4543 u120 120),Z625,Z625⟩,⟨(R u84 Z1425 84),(R Z5382 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2330,(R Z6062 u28 28),Z2330,Z2330⟩,⟨Z3427,Z7513,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4768,Z897,Z897⟩,⟨Z1654,Z5540,Z1654,Z1654⟩,⟨Z2619,(R Z6542 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z304 7),Z4200,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z4883,Z1076,Z1076⟩,⟨Z1871,(R Z5723 u107 107),Z1871,Z1871⟩,⟨(R Z2848 u53 53),Z6919,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4360 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1268 121),(R (R Z5282 u107 107) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z5826,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7247,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4579 u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1461,Z5406,Z1461,Z1461⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6142,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3506,Z7603,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z4800,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1706,Z5575,Z1706,Z1706⟩,⟨Z2656,Z6634,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z4231,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),(R Z5199 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1937,(R Z5754 u107 107),Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z6971,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z490,(R Z4410 u120 120),Z490,Z490⟩,⟨Z1326,(R Z5302 u127 127),Z1326,Z1326⟩,⟨(R Z2185 u108 108),(R Z5852 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3326,Z7309,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4611 u107 107) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5437,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2429,Z6250,Z2429,Z2429⟩,⟨Z3572,Z7717,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1003 84),Z4830,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1753 100),(R Z5617 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6738 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z361 71),Z4274,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5224,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R Z5778 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7016,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4458 u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1375,(R Z5339 u127 127),Z1375,Z1375⟩,⟨(R u44 Z2254 44),Z5986,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3378,Z7365,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4650,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1579,(R Z5473 u107 107),Z1579,Z1579⟩,⟨(R u80 Z2500 80),Z6402,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3620,Z7779,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4691 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u80 Z1635 80),(R Z5508 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u54 Z2573 54),Z6490,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R Z268 u14 14),Z4030,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1023,(R Z4868 u107 107),Z1023,Z1023⟩,⟨(R u100 Z1851 100),(R (R Z5651 u120 120) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6894,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z5266,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2052 u36 36),(R (R Z5808 u107 107) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3115,Z7143,Z3115,Z3115⟩⟩,⟨⟨(R u78 Z631 78),(R Z4551 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1429 84),(R (R Z5389 u107 107) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,Z6078,Z2339,Z2339⟩,⟨Z3443,(R Z7568 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),Z4774,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R Z6562 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z309 7),Z4212,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1083 54),(R Z4888 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u117 Z1900 117),(R Z5729 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2864 117),Z6923,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z473 78),Z4371,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z5831 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7254 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4587 u127 127),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5411 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨Z3522,Z7631,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),(R Z4810 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1735 u36 36),(R Z5580 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2660,Z6654,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z329 71),(R Z4242 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5205 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,(R Z5759 u107 107),Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6976,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z515,Z4426,Z515,Z515⟩,⟨Z1338,(R (R Z5311 u120 120) u127 127),Z1338,Z1338⟩,⟨(R u44 Z2191 44),(R Z5860 u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3333,Z7332,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4619 u107 107) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1544 126),Z5454,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6350,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3591,(R Z7738 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3886,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1007 84),(R Z4837 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1757,(R Z5623 u107 107),Z1757,Z1757⟩,⟨(R u84 Z2696 84),Z6794,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4283,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1171 71),(R Z5232 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R (R Z5787 u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7025,Z3018,Z3018⟩⟩,⟨⟨Z574,(R Z4467 u127 127),Z574,Z574⟩,⟨Z1384,(R Z5351 u127 127),Z1384,Z1384⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6002,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3385,Z7390,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z801 80),(R Z4662 u120 120),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1584,(R (R Z5480 u107 107) u127 127),Z1584,Z1584⟩,⟨(R u57 Z2515 57),Z6418,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3641,Z7796,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7834,(R u1 Z6 1)⟩,⟨Z811,(R Z4671 u127 127),Z811,Z811⟩,⟨(R Z1601 u127 127),(R Z5491 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2541 121),Z6442,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3990,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1012 84),Z4853,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1789 u36 36),Z5632,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2707 84),Z6854,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z370 71),Z4292,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z5240,Z1182,Z1182⟩,⟨(R u71 Z2010 71),(R (R Z5793 u107 107) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),(R Z7043 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 Z584 80),Z4523,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1390,(R Z5373 u107 107),Z1390,Z1390⟩,⟨Z2308,Z6026,Z2308,Z2308⟩,⟨Z3413,Z7501,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z4721 u120 120),Z882,Z882⟩,⟨(R u80 Z1642 80),Z5516,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2602,Z6510,Z2602,Z2602⟩⟩,⟨⟨Z289,(R Z4046 u127 127),Z289,Z289⟩,⟨(R u117 Z1053 117),(R Z4874 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1863 100),(R Z5714 u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6900,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z436,Z4346,Z436,Z436⟩,⟨(R Z1232 u120 120),Z5272,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2058,(R (R Z5816 u107 107) u127 127),Z2058,Z2058⟩,⟨(R Z3123 u108 108),(R Z7205 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z644,Z4563,Z644,Z644⟩,⟨(R u84 Z1435 84),Z5397,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u125 125),Z6114,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,(R Z7591 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,(R Z4781 u120 120),Z915,Z915⟩,⟨(R u65 Z1694 65),Z5560,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z6590,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),(R Z4219 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,(R Z4895 u120 120),Z1104,Z1104⟩,⟨(R u117 Z1914 117),(R Z5740 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2884,Z6930,Z2884,Z2884⟩⟩,⟨⟨Z480,(R Z4387 u107 107),Z480,Z480⟩,⟨Z1288,Z5292,Z1288,Z1288⟩,⟨(R Z2131 u107 107),Z5841,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3317,Z7276,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R Z4596 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1496 u125 125),Z5425,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2411,Z6198,Z2411,Z2411⟩,⟨Z3547,Z7642,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z4816,Z969,Z969⟩,⟨(R u100 Z1741 100),(R Z5608 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2666,Z6682,Z2666,Z2666⟩⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨(R u7 Z1143 7),Z5212,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1973 u118 118),Z5769,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2955 121),Z6983,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z540,(R Z4435 u107 107),Z540,Z540⟩,⟨(R Z1363 u28 28),Z5320,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R Z5868 u127 127),Z2207,Z2207⟩,⟨Z3355,(R Z7343 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4628,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1557,Z5465,Z1557,Z1557⟩,⟨(R u44 Z2459 44),Z6370,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3610,(R Z7754 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z4682 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1605 u127 127),Z5497,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),Z6458,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4011,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1016 84),Z4860,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z1794 100),(R Z5640 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2758 117),Z6887,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4311 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),Z5258,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z5799 u107 107) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z7086,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z615,Z4532,Z615,Z615⟩,⟨Z1421,(R Z5379 u120 120),Z1421,Z1421⟩,⟨(R (R Z2319 u46 46) u61 61),Z6050,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z7506,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R (R Z4726 u120 120) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1650,Z5535,Z1650,Z1650⟩,⟨(R Z2611 u118 118),Z6530,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z293 78),Z4195,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u117 Z1064 117),Z4878,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5719 u107 107),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2832,Z6914,Z2832,Z2832⟩⟩,⟨⟨(R Z462 u14 14),Z4351,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1244 57),(R Z5278 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2074 100),Z5821,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3205 126),Z7227,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4570,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u84 Z1440 84),(R Z5402 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6130 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R Z4796 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5571 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6622,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),Z4226,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1119,(R Z4903 u127 127),Z1119,Z1119⟩,⟨(R u54 Z1927 54),(R Z5750 u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2891 54),Z6959,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u78 Z484 78),Z4396,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5298,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5846 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z7291,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),(R Z4602 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1530 126),Z5433,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2422,Z6222,Z2422,Z2422⟩,⟨Z3564,(R Z7692 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),(R Z4825 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1750 100),(R Z5614 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2677,Z6710,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z340 7),Z4263,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5219 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7002,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4446,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,Z5327,Z1369,Z1369⟩,⟨(R u44 Z2248 44),Z5962,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3373,(R Z7357 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z791 80),(R Z4646 u127 127),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1564,(R Z5470 u120 120),Z1564,Z1564⟩,⟨(R u80 Z2489 80),Z6390,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3615,(R Z7766 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4687,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5502 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2564,Z6474,Z2564,Z2564⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1020 84),(R Z4865 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z1847 100),Z5645,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6891 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4327,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u20 20),Z5262,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2023 71),(R (R Z5804 u107 107) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7132 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4544 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1426,(R Z5383 u107 107),Z1426,Z1426⟩,⟨Z2332,Z6066,Z2332,Z2332⟩,⟨Z3428,(R Z7522 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z4770,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1659,(R Z5542 u107 107),Z1659,Z1659⟩,⟨Z2620,(R Z6546 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z305 7),Z4203,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z4884,Z1077,Z1077⟩,⟨Z1893,(R (R Z5724 u107 107) u127 127),Z1893,Z1893⟩,⟨Z2850,Z6920,Z2850,Z2850⟩⟩,⟨⟨Z469,Z4362,Z469,Z469⟩,⟨(R u121 Z1270 121),(R Z5283 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2091 57),(R Z5827 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3231,(R Z7248 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4582,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5407 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6146,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z7604,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,Z4803,Z943,Z943⟩,⟨Z1712,(R Z5576 u127 127),Z1712,Z1712⟩,⟨Z2657,Z6642,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),Z4232,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),Z5200,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1940 54),(R Z5755 u107 107),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2941 57),(R Z6972 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z499,(R Z4411 u120 120),Z499,Z499⟩,⟨Z1328,(R Z5304 u120 120),Z1328,Z1328⟩,⟨(R Z2186 u108 108),(R Z5854 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3327,(R Z7310 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4614 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 Z1539 126),Z5438,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2431,(R Z6254 u28 28),Z2431,Z2431⟩,⟨Z3574,Z7732,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u84 Z1004 84),Z4832,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1754 100),(R Z5618 u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6739,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4275,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1165 71),Z5227,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R Z5780 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7019,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4459 u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1376,Z5342,Z1376,Z1376⟩,⟨(R u44 Z2255 44),(R Z5990 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3380,Z7372,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4651,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1580,(R Z5474 u107 107),Z1580,Z1580⟩,⟨(R Z2501 u108 108),Z6406,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3632,Z7780,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z4698 u120 120),Z859,Z859⟩,⟨Z1637,Z5511,Z1637,Z1637⟩,⟨Z2576,(R Z6494 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R Z269 u14 14),Z4031,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1044,(R Z4869 u107 107),Z1044,Z1044⟩,⟨(R u100 Z1854 100),(R Z5652 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6895,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4335 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R Z5268 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2053 u36 36),(R Z5809 u107 107),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3118 u108 108),Z7144,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4554 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1430,Z5390,Z1430,Z1430⟩,⟨(R Z2342 u125 125),Z6082,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,(R Z7578 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R Z4775 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1674 1),(R Z5550 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,(R Z6566 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z4214,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,Z4889,Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z5730,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6925,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z476,Z4379,Z476,Z476⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z5835 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),(R Z7255 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4590 u107 107),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R Z1473 u61 61),(R Z5415 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,Z6166,Z2402,Z2402⟩,⟨Z3524,(R Z7633 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),Z4811,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1736 u36 36),(R Z5584 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2661,Z6662,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z330 71),(R Z4243 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5206,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1955,(R (R Z5760 u107 107) u127 127),Z1955,Z1955⟩,⟨(R u121 Z2949 121),Z6979,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z517,Z4427,Z517,Z517⟩,⟨Z1339,Z5313,Z1339,Z1339⟩,⟨(R u44 Z2194 44),(R (R Z5861 u120 120) u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3341,Z7334,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),Z4622,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5456,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2451 u127 127),Z6354,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,(R Z7739 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3955,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z4849,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1763,(R (R Z5624 u107 107) u127 127),Z1763,Z1763⟩,⟨(R u100 Z2700 100),(R Z6808 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z366 71),Z4284,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5234 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z5788 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z7026,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z577 80),Z4515,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1385,Z5365,Z1385,Z1385⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6006,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3386,Z7391,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z802 80),(R Z4663 u120 120),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1585,Z5481,Z1585,Z1585⟩,⟨(R u57 Z2521 57),Z6422,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,Z7818,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33896 ok33896)
