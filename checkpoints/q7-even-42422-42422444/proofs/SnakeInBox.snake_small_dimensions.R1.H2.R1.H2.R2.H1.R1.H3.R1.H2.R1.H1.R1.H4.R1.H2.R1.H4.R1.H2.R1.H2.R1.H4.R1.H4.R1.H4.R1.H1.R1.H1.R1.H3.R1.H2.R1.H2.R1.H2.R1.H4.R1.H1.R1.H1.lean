import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s28423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 9371900851529957670964) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630405) (lf 1103496269726875696) (lf 1630405) (lf 1630405)) (node (lf 630829) (lf 909834889216999492) (lf 630829) (lf 630829))) (node (node (lf 1187977) (lf 1106032) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (node (lf 13893198023) (lf 5903624713299868942348) (lf 13893198023) (lf 13893198023)) (lf 17249018089)) (node (node (lf 14027202705) (lf 139646433361931) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 1035947767908483158) (lf 101716973740197) (lf 101716973740197)) (node (lf 999920078253867210) (lf 8191029990041315360788) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326223)) (node (node (lf 14832328853) (lf 8043591158634331406380) (lf 14832328853) (lf 14832328853)) (node (lf 141300197744801) (lf 1103490769752735756) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 7674611231267590848538) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 1138823) (lf 139647037456408) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 9150620987438333214772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908873) (lf 1103509465343000646) (lf 1908873) (lf 1908873)) (node (lf 140203773452463) (lf 8781532989073698357310) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758505101) (lf 918839882200645643) (lf 13758505101) (lf 13758505101)) (node (lf 4228259887) (lf 1026922977138868282) (lf 4228259887) (lf 4228259887)) (node (lf 15101206733) (lf 7010438364923710062604) (lf 15101206733) (lf 15101206733)) (lf 1720444884563509310)) (node (node (lf 7748434236364146507923) (lf 12885426200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 8486511200076538052698) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701911) (lf 6125012669280108625942) (lf 69825498701911) (lf 69825498701911)) (lf 3293467)) (node (node (lf 2214846491) (lf 7527109346167288709164) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1103472078725873686) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 882806692772347936) (lf 61029808136231) (lf 61029808136231)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 864790088797028363) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 123158187999296) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 5903633718300100444168) (lf 1679437) (lf 1679437)) (lf 2007219)) (node (node (lf 647215) (lf 1026937269984591883) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 1117004865827684428) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 7305658327697637818380) (lf 1744981) (lf 1744981)) (lf 17249018081)) (node (node (lf 1237015) (lf 112157702848536) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1035953266137808996) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 6125057705276382412822) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 10625612834976808763408) (lf 1144008871808516140) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11953868503918561476612) (lf 1103473178908606496) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870067985174806694) (lf 8191210142822503530532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 125358553464916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989720716) (lf 828753600028393480) (lf 990906280989720716) (lf 990906280989720716)) (lf 8523800679)) (node (node (lf 5435957261) (lf 139646433148939) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 1008922871206690900) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950549) (lf 7453340366678639755276) (lf 16711950549) (lf 16711950549)) (lf 3211529)) (node (node (lf 1261025489527668744) (lf 1144034160575987736) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105565935583406) (lf 1103478674856214536) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101206689) (lf 936849887629803542) (lf 15101206689) (lf 15101206689)) (lf 3391803)) (node (node (lf 12013838499) (lf 105565196386356) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 1103512761596231716) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908965) (lf 8191291208715307974694) (lf 1908965) (lf 1908965)) (lf 3359091)))) (node (node (node (node (lf 548869) (lf 1105931) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 1144013269855027252) (lf 15369347237) (lf 15369347237)) (node (lf 15638077639) (lf 134703329247300) (lf 15638077639) (lf 15638077639)) (node (lf 69826572574767) (lf 999907981276201030) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 352267) (lf 17046757502) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 15435956326) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 6493920523659648335884) (lf 16040714439) (lf 16040714439)) (lf 9445854497302812360888)) (node (node (lf 1812111379) (lf 918828887084204056) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1035951066443415638) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 8191075026037589147668) (lf 15101305051) (lf 15101305051)) (lf 3227927)) (node (node (lf 12684894357) (lf 9150395803058917769260) (lf 12684894357) (lf 12684894357)) (node (lf 106115288670369) (lf 1103469879568367636) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 7674701303260138422298) (lf 125909316706469) (lf 125909316706469)) (lf 3342663))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 116560715481146) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175202411205714526218) (lf 1103509465611436106) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856716849) (lf 8781587032269226901566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552835717) (lf 112155958018059) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 8412670166292385923136) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 8559964867118130970636) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140204310388959)) (node (node (lf 46730922074117) (lf 917528) (lf 46730922074117) (lf 46730922074117)) (node (lf 105016045559979) (lf 9371972930014716657754) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 6051252714582900473878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244321)) (node (node (lf 2080595991) (lf 864785692227010604) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 134702523662358) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 999900283084193824) (lf 131407143526599) (lf 131407143526599)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 98961818288139) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 136352327729216) (lf 15637717129) (lf 15637717129)) (node (lf 42336231399437) (lf 828744803935240200) (lf 42336231399437) (lf 42336231399437)) (lf 1859795)) (node (node (lf 1433745) (lf 1117009263874179083) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 9371927886321861476428) (lf 62126769446959) (lf 62126769446959)) (node (lf 186922681532436) (lf 7305676342096147333132) (lf 186922681532436) (lf 186922681532436)) (lf 3162371)) (node (node (lf 84023517438318590189256710) (lf 1035944469373550616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 9372063007504822370404) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 828753600967917590) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178801)) (node (node (lf 15100813457) (lf 8412724198492798189612) (lf 15100813457) (lf 15100813457)) (node (lf 13758931139) (lf 1103489671583268896) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 882806693175001126) (lf 66528037642343) (lf 66528037642343)) (lf 3539297))) (node (node (node (lf 581639) (lf 704523) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 139652204838996) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 8560036922513145774088) (lf 6376005711) (lf 6376005711)) (lf 16712130791)) (node (node (lf 3288604689) (lf 1144034161180262490) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 981901274516242516) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 7453376395475658784780) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 85232590957989897410068490) (lf 1144037459110920216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139650796044462) (lf 1103490769484300296) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859683) (lf 8560145016600784257046) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 12013887651) (lf 125356405981236) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1103490771497566246) (lf 1630279) (lf 1630279)) (node (lf 16040681643) (lf 1044936280029069354) (lf 16040681643) (lf 16040681643)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 102258473893899) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 8412724202890844700724) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638077637) (lf 134705074077790) (lf 15638077637) (lf 15638077637)) (node (lf 13503521126143398363182) (lf 999913478834339920) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1400971) (lf 918836587893719098) (lf 1400971) (lf 1400971)) (node (lf 846773498580123812) (lf 17046683760) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 62128917192781) (lf 7305577262904345001996) (lf 62128917192781) (lf 62128917192781)) (lf 2007261)) (node (node (lf 10403094675) (lf 1026915279751708696) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 125351842578518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305037) (lf 8191102047635353419796) (lf 15101305037) (lf 15101305037)) (lf 3408153)) (node (node (lf 12684796045) (lf 116559775957036) (lf 12684796045) (lf 12684796045)) (node (lf 7121298999747529801888) (lf 134702523645972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003056068993060733092) (lf 828752502127362080) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342667))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 125356808634426) (lf 15637733541) (lf 15637733541)) (node (lf 13893214411) (lf 1103512766159634536) (lf 13893214411) (lf 13893214411)) (node (lf 62129454063665) (lf 8191291226307494019142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253969) (lf 1026932874555457612) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 981890279399964736) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 7453178237092054122508) (lf 5704933443) (lf 5704933443)) (lf 1153061708850118878)) (node (node (lf 10182981059645083369476) (lf 981886979388424216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911211163) (lf 1144034160576168026) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862875) (lf 7010483406417541988374) (lf 140202833862875) (lf 140202833862875)) (lf 3195173)) (node (node (lf 6375596055) (lf 918828889500385324) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1103492969447112726) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 8560181050895361425440) (lf 135805726941351) (lf 135805726941351)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 1116991671687872523) (lf 11074084997) (lf 11074084997)) (node (lf 15637880969) (lf 119860458373196) (lf 15637880969) (lf 15637880969)) (node (lf 114912724082829) (lf 8559964864919107715080) (lf 114912724082829) (lf 114912724082829)) (lf 2040053)) (node (node (lf 1433735) (lf 123154362794070) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 8486529206778466173004) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 828759097855049740) (lf 52232641470535) (lf 52232641470535)) (lf 3252619)) (node (node (lf 1237126) (lf 125351037157400) (lf 1237126) (lf 1237126)) (node (lf 1548461) (lf 1103458883646619656) (lf 1548461) (lf 1548461)) (node (lf 15101321425) (lf 8191102048734865047574) (lf 15101321425) (lf 15101321425)) (lf 3309873)) (node (node (lf 1335331) (lf 1026915280557473836) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 1103512761327796256) (lf 125907840311491) (lf 125907840311491)) (node (lf 1621361844068098150) (lf 999900283486847014) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3228009))) (node (node (node (lf 1630343) (lf 15033171979) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 17046683734) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 891813890416492552) (lf 7449731147) (lf 7449731147)) (lf 206716307161192)) (node (node (lf 10805715085) (lf 1144037459110920203) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 8486529211176512684116) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224209946) (lf 8191264172823892541452) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260685)) (node (node (lf 120409073868947) (lf 1144039658134208536) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 1103509461182251016) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876195) (lf 8191291199919214952470) (lf 1876195) (lf 1876195)) (lf 3440961)) (node (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 1103478677137915946) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15973564586) (lf 999900284157935664) (lf 15973564586) (lf 15973564586)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 126452897726488) (lf 1138821) (lf 1138821)) (node (lf 1324083581831888902) (lf 1026919678603984948) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15637979273) (lf 1103490773510832196) (lf 15637979273) (lf 15637979273)) (node (lf 16040911055) (lf 1071978769453793374) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797105876965343236) (lf 1116994970222805003) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846773498580074636) (lf 1144016568389910586) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396716473473078755344) (lf 8559955859918876213260) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2089087)) (node (node (lf 12013723795) (lf 918833285130780696) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 136347495825494) (lf 16711688377) (lf 16711688377)) (node (lf 1810637) (lf 999900282278887444) (lf 1810637) (lf 1810637)) (lf 3162395)) (node (node (lf 990895282853200020) (lf 125355869110316) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9445602264933327044768) (lf 1103509461987557396) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616135) (lf 8191102054232423186464) (lf 61029942616135) (lf 61029942616135)) (lf 3260753))) (node (node (node (lf 872488965) (lf 1026915282369413164) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 139650460008506) (lf 12416508041) (lf 12416508041)) (node (lf 13893198019) (lf 6493920521460625080328) (lf 13893198019) (lf 13893198019)) (node (lf 1666396739890462770) (lf 8560289163674697580624) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385035) (lf 1144026463994478603) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 8412670172889455689804) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 7453205258689818394636) (lf 14295916691) (lf 14295916691)) (lf 1148553160883421374)) (node (node (lf 12147925125) (lf 1026926274868150296) (lf 12147925125) (lf 12147925125)) (node (lf 855787295844155546) (lf 9371981940512506298464) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 139653010940122) (lf 7674566193072293806102) (lf 139653010940122) (lf 139653010940122)) (lf 3227943)) (node (node (lf 35736342700049) (lf 8412670155297269645356) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 1103478676064174106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 882806693040783396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244383))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279761125512) (lf 13691125836) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 990906280989769924) (lf 7305631303900850290696) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023543)) (node (node (lf 1187857) (lf 9060614230) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 9150621000632472748108) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 909828289194442764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3449251)) (node (node (lf 18143619751945) (lf 139646433148952) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405487) (lf 1103469878763061256) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025113761) (lf 7674638250666331865110) (lf 123710025113761) (lf 123710025113761)) (lf 3424565)) (node (node (lf 3422871587) (lf 9150620983040286703660) (lf 3422871587) (lf 3422871587)) (node (lf 13758931077) (lf 1103489671851704356) (lf 13758931077) (lf 13758931077)) (node (lf 16712016103) (lf 7453376409769309945894) (lf 16712016103) (lf 16712016103)) (lf 3244399))) (node (node (node (lf 1188959098322862084) (lf 15436144742) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 125359358771296) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 8781505937789120135176) (lf 14027448523) (lf 14027448523)) (lf 141303956300009)) (node (node (lf 11879456905) (lf 1144039658738401380) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 9150621005030519259220) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 6124994653782087483412) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 12684894363) (lf 139646433361944) (lf 12684894363) (lf 12684894363)) (node (lf 106115691389105) (lf 1103472078054785036) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 828750302701420570) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 11611185315) (lf 8412634130898297126964) (lf 11611185315) (lf 11611185315)) (node (lf 15503777987) (lf 1103486374122078256) (lf 15503777987) (lf 15503777987)) (node (lf 925773) (lf 891817192172601406) (lf 925773) (lf 925773)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 981883680853770292) (lf 125906229436579) (lf 125906229436579)) (node (lf 15637995717) (lf 1103503966308384816) (lf 15637995717) (lf 15637995717)) (node (lf 1957999) (lf 936856486981271620) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 917515) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 15301738596) (lf 3020201997) (lf 3020201997)) (node (lf 14966972619) (lf 6051198665889813790732) (lf 14966972619) (lf 14966972619)) (lf 141303956185273)) (node (node (lf 7674638256168252833928) (lf 1144050653250650123) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973740181) (lf 119854284357718) (lf 101716973740181) (lf 101716973740181)) (node (lf 999920078253867162) (lf 6125039689778361270292) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195157)) (node (node (lf 12684845197) (lf 8264952087519248678956) (lf 12684845197) (lf 12684845197)) (node (lf 106115557171377) (lf 1103496267310956556) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 7674638252865355120666) (lf 7047258181) (lf 7047258181)) (lf 3227975))) (node (node (node (lf 1204359) (lf 810742494416699403) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1116991671688364084) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476048404616) (lf 1103512763877933126) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1144045712428351662) (lf 8560181067388035842110) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112711552868493) (lf 105558888153099) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 9150611983537613340730) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 7305586270103599759372) (lf 14027432081) (lf 14027432081)) (lf 141304358887647)) (node (node (lf 1220629) (lf 13690830872) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 1008926170815397978) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701855) (lf 828747003898052630) (lf 69825498701855) (lf 69825498701855)) (lf 3326235)) (node (node (lf 2214846487) (lf 8264979109117012951084) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1103473178237517846) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 891813892027105312) (lf 131407277777095) (lf 131407277777095)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 918833285130780683) (lf 2483134469) (lf 2483134469)) (node (lf 15637815461) (lf 125357211287616) (lf 15637815461) (lf 15637815461)) (node (lf 44535388921925) (lf 6124994647185017716744) (lf 44535388921925) (lf 44535388921925)) (lf 2023651)) (node (node (lf 81605370723245044590002182) (lf 1035944471588290644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1144026463994560588) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647172) (lf 7453232280287582666764) (lf 186922681647172) (lf 186922681647172)) (lf 17249018049)) (node (node (lf 47830433718291) (lf 1117004865827602456) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685107373) (lf 9371981942711529554020) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 7305649325995941199894) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)) (node (node (lf 10625756950164884619280) (lf 8412697176895033917484) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11953940561512599404548) (lf 1103478676466827296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 828755801064947750) (lf 1908841) (lf 1908841)) (lf 3440993))) (node (node (node (lf 73735) (lf 14227767307) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 126458065109076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 7305658325498614562824) (lf 1695823) (lf 1695823)) (lf 8523800663)) (node (node (lf 2214731785) (lf 1026940568519524363) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 1117009263874195540) (lf 12953460881) (lf 12953460881)) (node (lf 2040021) (lf 8191210129628363997196) (lf 2040021) (lf 2040021)) (lf 3227913)) (node (node (lf 1269787) (lf 1026943867054456856) (lf 1269787) (lf 1269787)) (node (lf 139650863194298) (lf 134702523547656) (lf 139650863194298) (lf 139650863194298)) (node (lf 17248821409) (lf 999900282413105174) (lf 17248821409) (lf 17248821409)) (lf 3440955)) (node (node (lf 15235063971) (lf 112162266251316) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 1103478676869480486) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040041) (lf 8560289140584953397286) (lf 2040041) (lf 2040041)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 94567060045848) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 8265123228703135580212) (lf 12148056197) (lf 12148056197)) (node (lf 1908935) (lf 134703463465030) (lf 1908935) (lf 1908935)) (node (lf 69826438291535) (lf 1044943977549987910) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 614411) (lf 17046683659) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 828743704692031500) (lf 16040845519) (lf 16040845519)) (lf 2105589)) (node (node (lf 3422724115) (lf 954857684640038936) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 123152819290198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853205) (lf 8560009907512451268628) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 14832378005) (lf 102266124582956) (lf 14832378005) (lf 14832378005)) (node (lf 141300197695665) (lf 1103472078591655956) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474179749) (lf 7674755346455666966554) (lf 128108474179749) (lf 128108474179749)) (lf 3162443))) (node (node (node (lf 1335435) (lf 837764092583575563) (lf 1335435) (lf 1335435)) (node (lf 11879637157) (lf 12482953274) (lf 11879637157) (lf 11879637157)) (node (lf 12175256455500821782538) (lf 1103509466014089296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7584161873) (lf 8560289153779092930622) (lf 7584161873) (lf 7584161873))) (node (node (lf 13758734477) (lf 981896874993221643) (lf 13758734477) (lf 13758734477)) (node (lf 4228243495) (lf 954868681635692608) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8781325796003048243212) (lf 1728595) (lf 1728595)) (lf 140204310388927)) (node (node (lf 46732801155093) (lf 17046683672) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399583387) (lf 1035947768579670106) (lf 103916399583387) (lf 103916399583387)) (node (lf 105785658228184424664121374) (lf 6125039690877872898070) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277089)) (node (node (lf 4228112411) (lf 7822338316140471222316) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1103486372377247766) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1044936279357980704) (lf 131407143526567) (lf 131407143526567)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 1026919677798285323) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 139650862661696) (lf 12416589961) (lf 12416589961)) (node (lf 5436448837) (lf 7010438362724686807048) (lf 5436448837) (lf 5436448837)) (lf 1859763)) (node (node (lf 1695889) (lf 1144030862645379156) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 8412724216084984234060) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916693) (lf 7453250294686092181516) (lf 14295916693) (lf 14295916693)) (lf 3187075)) (node (node (lf 10256777031044682629126) (lf 116555749425176) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581245) (lf 1144040757645934694) (lf 1581245) (lf 1581245)) (node (lf 193520556703776) (lf 7231871356900223533078) (lf 193520556703776) (lf 193520556703776)) (lf 3211569)) (node (node (lf 15101075617) (lf 1008900882047959084) (lf 15101075617) (lf 15101075617)) (node (lf 14295802051) (lf 1103490771094913056) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642341) (lf 891813892429758502) (lf 66528037642341) (lf 66528037642341)) (lf 3391845))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (node (lf 12550774955) (lf 15033172054) (lf 12550774955) (lf 12550774955)) (node (lf 7449747535) (lf 7674638242969750470664) (lf 7449747535) (lf 7449747535)) (lf 17114783975)) (node (node (lf 5436088337) (lf 1144034160575987723) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 9150566961834990714964) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 8191246158425383026700) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 12550627475) (lf 1035953265466703896) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1103492968507588616) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7674728322658879438870) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 1103496269055787046) (lf 56630687883331) (lf 56630687883331)) (node (lf 15235375275) (lf 8560226092389193351210) (lf 15235375275) (lf 15235375275)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 112155286503435) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1008905280094470196) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027366537) (lf 134705745166440) (lf 14027366537) (lf 14027366537)) (node (lf 13503584177088541343790) (lf 1044949475108126800) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1663115) (lf 102260353220619) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 139654620758136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 7453151215494289850380) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007229)) (node (node (lf 12013707411) (lf 94565516541976) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 1144039658134208598) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 855785094202769428) (lf 1843421) (lf 1843421)) (lf 3424537)) (node (node (lf 14832279693) (lf 11543429164) (lf 14832279693) (lf 14832279693)) (node (lf 9445602264933595545776) (lf 1103489670777962516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099004218327990436) (lf 828753601639006240) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178833))) (node (node (node (lf 1597603) (lf 94567060389932) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 126456320278586) (lf 12416589991) (lf 12416589991)) (node (lf 120410282221763) (lf 5460866824533992112136) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 8781587036667273412678) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 112157702848523) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1116998268758130752) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 8191048000041778364428) (lf 6107619411) (lf 6107619411)) (lf 1153061708850118846)) (node (node (lf 12147925139) (lf 1026922976333217816) (lf 12147925139) (lf 12147925139)) (node (lf 102816351084699) (lf 9372063002007264231514) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 7231844335302459260950) (lf 140202833862863) (lf 140202833862863)) (lf 3227941)) (node (node (lf 6375858207) (lf 9150503889449974857772) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1103496267982045206) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 8781695102167609573408) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 1144013269854748683) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 123158993305676) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 8781325793804024987656) (lf 112713566560397) (lf 112713566560397)) (lf 2007269)) (node (node (lf 1695879) (lf 123151745466379) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333678096) (lf 1026932872743518284) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65427317907527) (lf 7453277316283856453644) (lf 65427317907527) (lf 65427317907527)) (lf 3318163)) (node (node (lf 18143619768341) (lf 126450683002904) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1103463281693196296) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 8560036930209727168534) (lf 17248821471) (lf 17248821471)) (lf 3326257)) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 1103475378200330276) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835916005) (lf 1044936279760633894) (lf 136904835916005) (lf 136904835916005)) (lf 3309929))) (node (node (node (lf 1122313) (lf 15301927012) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 125358956118106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 936849886690279432) (lf 6375989319) (lf 6375989319)) (lf 206716307161192)) (node (node (lf 11879456909) (lf 125351842578443) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1026937270790029396) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 8560199054298754662412) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293453)) (node (node (lf 981886983751221386) (lf 126451354222616) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926222913568) (lf 1103512759717183496) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 8560226081394077073430) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 10773132750418740527108) (lf 9371810779537410097204) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736550504854511622) (lf 134702523826218) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15168258218) (lf 1044936280431722544) (lf 15168258218) (lf 15168258218)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 9060614168) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 9150611980239078457396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908945) (lf 1103509465208782916) (lf 1908945) (lf 1908945)) (node (lf 16040911023) (lf 1071984267011932264) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 1144016568994218042) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 981886980865081402) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 8781316788803793485836) (lf 14027448525) (lf 14027448525)) (lf 69826438225983)) (node (node (lf 14161207443) (lf 1026919677798285336) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 139646433362006) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826911) (lf 7231979442191768993812) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 990895282853200012) (lf 11543642156) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9445602263833815416992) (lf 1103512760522489876) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616103) (lf 8560036935707285307424) (lf 61029942616103) (lf 61029942616103)) (lf 3293521))) (node (node (node (lf 1409359877) (lf 1116987273641295883) (lf 1409359877) (lf 1409359877)) (node (lf 15637880999) (lf 112163071557696) (lf 15637880999) (lf 15637880999)) (node (lf 14698537163) (lf 828743704423596040) (lf 14698537163) (lf 14698537163)) (node (lf 2023669) (lf 8781695136252470034526) (lf 2023669) (lf 2023669))) (node (node (lf 647179) (lf 116557292945492) (lf 647179) (lf 647179)) (node (lf 12819226795) (lf 954875278705459276) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 828752500785184780) (lf 14698569923) (lf 14698569923)) (lf 17249067257)) (node (node (lf 14295408773) (lf 1144019866924613656) (lf 14295408773) (lf 14295408773)) (node (lf 846779546229620890) (lf 1117015860944175200) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621479630) (lf 8191075027137100775446) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260711)) (node (node (lf 53328528744465) (lf 954857686519414828) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 134702523695130) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 936849888569327652) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 12885426187) (lf 13221666949) (lf 13221666949)) (node (lf 1044936280432230536) (lf 136353133035596) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 936861435992506508) (lf 7674566185375712411656) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523817079)) (node (node (lf 1140957193) (lf 7516897291) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 1117004865827897420) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419007622332438) (lf 936849886958714892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3514795)) (node (node (lf 1261025489527685140) (lf 1008926169741606936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140200686117051) (lf 1103472077786349576) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305041) (lf 855785094336987158) (lf 15101305041) (lf 15101305041)) (lf 3506485)) (node (node (lf 6644097059) (lf 1116987273641852972) (lf 6644097059) (lf 6644097059)) (node (lf 15369674949) (lf 1103490771363348516) (lf 15369674949) (lf 15369674949)) (node (lf 1908967) (lf 7674737338654227218470) (lf 1908967) (lf 1908967)) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 15435874315) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 15033303136) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 8560226073697495678984) (lf 14027448519) (lf 14027448519)) (lf 17249018103)) (node (node (lf 14026940553) (lf 1144039658134208523) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856932) (lf 1117009263874408532) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066907) (lf 6493929535256949604372) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 14832378011) (lf 1144050653250650136) (lf 14832378011) (lf 14832378011)) (node (lf 106115691389089) (lf 1103475376589717516) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 828753601236353050) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 12148056227) (lf 918833287546896436) (lf 12148056227) (lf 12148056227)) (node (lf 15503843527) (lf 1103489672657010736) (lf 15503843527) (lf 15503843527)) (node (lf 925741) (lf 909831590682116158) (lf 925741) (lf 925741)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 1008905279020646452) (lf 12148121765) (lf 12148121765)) (node (lf 13356277897) (lf 1103509463866605616) (lf 13356277897) (lf 13356277897)) (node (lf 69826572574823) (lf 1044942878038360132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 106507) (lf 1138800) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 136354743648356) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (lf 17249018041)) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1117012562409111638) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253801626) (lf 828750302298767380) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162391)) (node (node (lf 14832328845) (lf 8412526040109193527340) (lf 14832328845) (lf 14832328845)) (node (lf 106115557171361) (lf 1103509461450686476) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139018789) (lf 936849887898239002) (lf 57731139018789) (lf 57731139018789)) (lf 3260743))) (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 105565599039546) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1103496271471706186) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 8191291221909447508030) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988677) (lf 105560632983563) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 1116994970223247418) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 7453160222693544607756) (lf 123709085556881) (lf 123709085556881)) (lf 141304358887615)) (node (node (lf 29138736029715) (lf 704536) (lf 29138736029715) (lf 29138736029715)) (node (lf 1414164371814563866) (lf 9150593986731289870426) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909938767) (lf 7305604289999667413014) (lf 52232909938767) (lf 52232909938767)) (lf 3178785)) (node (node (lf 4228128799) (lf 8412553061706957799468) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 1103475377260806166) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777063) (lf 909828290536620064) (lf 131407277777063) (lf 131407277777063)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 918833289358835764) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 126456722931776) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 6272568599774962565128) (lf 44535388921869) (lf 44535388921869)) (lf 2023635)) (node (node (lf 1187979) (lf 116557293158484) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 981896876469731404) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 8191102043237306908684) (lf 186922681647124) (lf 186922681647124)) (lf 17248821441)) (node (node (lf 47830836387863) (lf 1144026463994478616) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548475) (lf 1117018059967430756) (lf 1548475) (lf 1548475)) (node (lf 193520556818512) (lf 7674584207470803320854) (lf 193520556818512) (lf 193520556818512)) (lf 3244331)) (node (node (lf 10625756967207516225552) (lf 981879284283686956) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953940565910645915652) (lf 134702523744288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243941) (lf 828759099599880230) (lf 62129454243941) (lf 62129454243941)) (lf 3490145))) (node (node (node (lf 188423) (lf 14228217940) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 14227996756) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 7674593206973476683784) (lf 5436465227) (lf 5436465227)) (lf 7986798679)) (node (node (lf 3288473609) (lf 119854284357643) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 1144030862041071700) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2040033) (lf 8560145011103226118156) (lf 2040033) (lf 2040033)) (lf 3260681)) (node (node (lf 10404224882845061103626) (lf 1035951066443415576) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1144019871287689390) (lf 1103486371437723656) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 141302345375905) (lf 1044936278686892054) (lf 141302345375905) (lf 141302345375905)) (lf 3506491)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 134702523793446) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040878283) (lf 8781650069469870669862) (lf 16040878283) (lf 16040878283)) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 94560952975371) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 981883682330198068) (lf 15369412773) (lf 15369412773)) (node (lf 1630345) (lf 134703731900490) (lf 1630345) (lf 1630345)) (node (lf 69826438291503) (lf 1071965575314260038) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155211) (lf 17046790270) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 139653412798566) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7010429357724455305228) (lf 1712209) (lf 1712209)) (lf 2105565)) (node (node (lf 1812127763) (lf 94563771711512) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 1117015860944044118) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853197) (lf 828753600833699860) (lf 14832853197) (lf 14832853197)) (lf 3293463)) (node (node (lf 12684894349) (lf 105564659515436) (lf 12684894349) (lf 12684894349)) (node (lf 141300197695649) (lf 1103473178103300116) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099005867797004484) (lf 8560226083593100328986) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3195211))) (node (node (node (lf 1597579) (lf 918828887084204043) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 119859250413626) (lf 12416508069) (lf 12416508069)) (node (lf 12175256455500754599946) (lf 1103512764549021776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161841) (lf 8781650082664010203198) (lf 7584161841) (lf 7584161841))) (node (node (lf 7527046280383705464964) (lf 1008918473160097803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1026926274868330560) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 6272586616372495335436) (lf 5839167571) (lf 5839167571)) (lf 140204310257855)) (node (node (lf 10182836929063844724740) (lf 918836583665713176) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911276715) (lf 9371981937213971415130) (lf 105015911276715) (lf 105015911276715)) (node (lf 105785658228184424395685918) (lf 6493974572352735019030) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326241)) (node (node (lf 6375596059) (lf 8265060173910305767468) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1103489670912180246) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 7674701306558673305632) (lf 127008828350631) (lf 127008828350631)) (lf 3490135))) (node (node (node (lf 9463472261) (lf 98963563118603) (lf 9463472261) (lf 9463472261)) (node (lf 15637881009) (lf 116561923440716) (lf 15637881009) (lf 15637881009)) (node (lf 44535388872717) (lf 7305586267904576503816) (lf 44535388872717) (lf 44535388872717)) (lf 1728691)) (node (node (lf 1433739) (lf 119855827861590) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 1008918474234003532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295802005) (lf 8191120057635816423436) (lf 14295802005) (lf 14295802005)) (lf 3195139)) (node (node (lf 10134634630) (lf 119852807929880) (lf 10134634630) (lf 10134634630)) (node (lf 12685058221) (lf 9372063008604333998182) (lf 12685058221) (lf 12685058221)) (node (lf 15101321437) (lf 7305658333195195957270) (lf 15101321437) (lf 15101321437)) (lf 3244337)) (node (node (lf 123708011454609) (lf 9371954890327439704108) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543875) (lf 1103496268653133856) (lf 15369543875) (lf 15369543875)) (node (lf 1621357445551800420) (lf 909828290939273254) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178857))) (node (node (node (lf 1237127) (lf 14630469643) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 15301640278) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 8560081958509419560968) (lf 5302214727) (lf 5302214727)) (lf 139654621749478)) (node (node (lf 5436219409) (lf 123152819290123) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 8412724220483030745172) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 8781541968785162420236) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195149)) (node (node (lf 14698111123) (lf 125351842578456) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 1103496267042521096) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024035) (lf 7674737329858134196246) (lf 6913024035) (lf 6913024035)) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 12080513076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 1103509463195516966) (lf 56630687948871) (lf 56630687948871)) (node (lf 15973761226) (lf 855785096081817648) (lf 15973761226) (lf 15973761226)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 9371954894725486215220) (lf 125906229436549) (lf 125906229436549)) (node (lf 1908933) (lf 134706147819630) (lf 1908933) (lf 1908933)) (node (lf 110621361578709332299202606) (lf 1071971072872398928) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155085) (lf 1026922976333217803) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 8043699252721969889338) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396716465226540220432) (lf 7674512144379207122956) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1810621)) (node (node (lf 14161191059) (lf 1116987273641295896) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 126451354222678) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832804045) (lf 891813891221798932) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 846764701211852940) (lf 119858310889516) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9445602264933595545760) (lf 1103490770289606676) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099005867796758692) (lf 7305658338692754096160) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 981879282806915083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 12483166266) (lf 11879637129) (lf 11879637129)) (node (lf 13758980291) (lf 7453115184498247565320) (lf 13758980291) (lf 13758980291)) (node (lf 974899) (lf 8560289158177139441734) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 1117004865827602443) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 954875276960628812) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 8781343810401557757964) (lf 14698586323) (lf 14698586323)) (lf 1153061708849987774)) (node (node (lf 14295408787) (lf 102262098051096) (lf 14295408787) (lf 14295408787)) (node (lf 855787295844221098) (lf 1026943867859796064) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202699612367) (lf 7305631311597431685142) (lf 140202699612367) (lf 140202699612367)) (lf 3162407)) (node (node (lf 1318945) (lf 954857684774584364) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1103509462121775126) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 828753601907441700) (lf 135805189808295) (lf 135805189808295)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230564) (lf 125358016593996) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 121509793849485) (lf 6125039683181291503624) (lf 121509793849485) (lf 121509793849485)) (lf 2007253)) (node (node (lf 1695919) (lf 125353386082390) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333661712) (lf 9150611993433217990732) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232641372183) (lf 855785093665898508) (lf 52232641372183) (lf 52232641372183)) (lf 3326211)) (node (node (lf 13745439023113) (lf 7516897304) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956091) (lf 1103464381204840456) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 7305676347593705472022) (lf 15101321377) (lf 15101321377)) (lf 3375413)) (node (node (lf 2885984291) (lf 9371972904725949218860) (lf 2885984291) (lf 2885984291)) (node (lf 14295867589) (lf 1103478676735262756) (lf 14295867589) (lf 14295867589)) (node (lf 15638257893) (lf 1071957877524906022) (lf 15638257893) (lf 15638257893)) (lf 3342697))) (node (node (node (lf 9739988966106397196292) (lf 15301640203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 14630649946) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 999900281473581064) (lf 7449731143) (lf 7449731143)) (lf 25233924214)) (node (node (lf 14026940557) (lf 1117018059967332363) (lf 14026940557) (lf 14026940557)) (node (lf 837768498751226002) (lf 9150611997831264501844) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610379350219) (lf 8781559983183671934988) (lf 122610379350219) (lf 122610379350219)) (lf 3326221)) (node (node (lf 10805797013) (lf 1144040757645852696) (lf 10805797013) (lf 10805797013)) (node (lf 106115691421873) (lf 1103463281961631756) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 8560289131788860375062) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 918833285802065972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 1103509463463952426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857051963562) (lf 8191291214212866113584) (lf 130857051963562) (lf 130857051963562)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 7516389387) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 9371972909123995729972) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1712265) (lf 1103496271203270726) (lf 1712265) (lf 1712265)) (node (lf 17114718415) (lf 8191237178713918963774) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797121270329483274) (lf 1144016568389681163) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288719403) (lf 8412724206189379584058) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 6051207673089068548108) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563640414)) (node (node (lf 12013756563) (lf 98963563118616) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1144050653250650198) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7674701299961603538964) (lf 53332690034775) (lf 53332690034775)) (lf 3244315)) (node (node (lf 990895282450497676) (lf 136350985551916) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1597507) (lf 1103466581167652886) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 7010555469509138186272) (lf 57731273252903) (lf 57731273252903)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 12080701492) (lf 2483101701) (lf 2483101701)) (node (lf 15637733513) (lf 116561118134336) (lf 15637733513) (lf 15637733513)) (node (lf 14698504387) (lf 7010429355525432049672) (lf 14698504387) (lf 14698504387)) (lf 2007267)) (node (node (lf 385055) (lf 981901276059746388) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 9371900864724097204300) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 7453223273088327909388) (lf 14698569875) (lf 14698569875)) (lf 17249067233)) (node (node (lf 14295670933) (lf 1008918473160097816) (lf 14295670933) (lf 14295670933)) (node (lf 855786745484361882) (lf 1144037459111051360) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139653010940110) (lf 8560009908611962896406) (lf 139653010940110) (lf 139653010940110)) (lf 3309863)) (node (node (lf 53330676293657) (lf 981879282807259180) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 1103509462390210586) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 999900283352629284) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 12886040640) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432214152) (lf 139651667968076) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 990906280989769868) (lf 8191075019440519381000) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121147495)) (node (node (lf 2214731789) (lf 136348502523990) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 9372062994310682837068) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248573974) (lf 1044936278015803404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 119854284357656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200686117039) (lf 1103473177297993736) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101304993) (lf 882806692101259286) (lf 15101304993) (lf 15101304993)) (lf 3522869)) (node (node (lf 11208532131) (lf 1144008871808729132) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 1103496268921569316) (lf 14295801989) (lf 14295801989)) (node (lf 16712016101) (lf 8191246172719034187814) (lf 16712016101) (lf 16712016101)) (lf 3309935))) (node (node (node (lf 1188963496839159814) (lf 15436177510) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3020251173) (lf 136354475212896) (lf 3020251173) (lf 3020251173)) (node (lf 14966989007) (lf 5534689831825006821388) (lf 14966989007) (lf 14966989007)) (lf 141303956299961)) (node (node (lf 11879587985) (lf 136347495825419) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856916) (lf 1144030862041284692) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 828744804740546580) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 10403094669) (lf 98967589650476) (lf 10403094669) (lf 10403094669)) (node (lf 106115691323553) (lf 1103478675124649996) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859779) (lf 7305658335394219212826) (lf 1859779) (lf 1859779)) (lf 3342661)) (node (node (lf 15369281699) (lf 8486457135990288580660) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 1103490772168654896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 827469) (lf 936853188446388286) (lf 827469) (lf 827469)) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 98963563397172) (lf 11611185285) (lf 11611185285)) (node (lf 1712327) (lf 1103512762401538096) (lf 1712327) (lf 1712327)) (node (lf 62129856897071) (lf 936857586492899398) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 221195) (lf 16644104312) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 139653278580836) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 6272559594774731063308) (lf 14966972615) (lf 14966972615)) (lf 16712016057)) (node (node (lf 1543675923) (lf 837764092583575576) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1026943867054456918) (lf 103916265447573) (lf 103916265447573)) (node (lf 990912328639266970) (lf 7305631310497920057364) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211543)) (node (node (lf 10805747853) (lf 810742498443296812) (lf 10805747853) (lf 10805747853)) (node (lf 106115557105825) (lf 1103464382010146836) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134550210374361710628) (lf 999900282681540634) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3293511))) (node (node (node (lf 1597575) (lf 11543085067) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 112162668904506) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 1103503968053215306) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 8560226103384309628990) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472325) (lf 954875276826345483) (lf 13758472325) (lf 13758472325)) (node (lf 4228243499) (lf 8043699256020504772672) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 7674521151578461880332) (lf 15101206673) (lf 15101206673)) (lf 141304358756543)) (node (node (lf 29138736029701) (lf 15301640216) (lf 29138736029701) (lf 29138736029701)) (node (lf 1414162721943142426) (lf 1026940569324912730) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 7674539171474529533974) (lf 69825364451415) (lf 69825364451415)) (lf 3211553)) (node (node (lf 6375612447) (lf 837764096207568940) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1103478675795738646) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 936849888300892192) (lf 128108608413863) (lf 128108608413863)) (lf 3539285))) (node (node (node (lf 2483200005) (lf 98965106901044) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 12885819456) (lf 15637880997) (lf 15637880997)) (node (lf 5167996997) (lf 6493929528659879837704) (lf 5167996997) (lf 5167996997)) (lf 2023603)) (node (node (lf 1187975) (lf 116555749425163) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 9150566957436944203852) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531270608053633044) (lf 7010528436916257636364) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1157564758855778496)) (node (node (lf 10256524826167014998022) (lf 1026937269984591896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559221) (lf 1144039658134306916) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818464) (lf 8560027923010472411158) (lf 193520556818464) (lf 193520556818464)) (lf 3309867)) (node (node (lf 12953329809) (lf 9371927868729675431980) (lf 12953329809) (lf 12953329809)) (node (lf 11953940565911115702276) (lf 1103486373048336416) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 66527500755045) (lf 855785095410728998) (lf 66527500755045) (lf 66527500755045)) (lf 3514795))) (node (node (node (lf 319495) (lf 1106006) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 136353669906516) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 8191102041038283653128) (lf 5436465223) (lf 5436465223)) (lf 17114800375)) (node (node (lf 5435957257) (lf 1117012562409111563) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8265123246295321624660) (lf 1466419) (lf 1466419)) (node (lf 16644833492) (lf 7453367388276404027404) (lf 16644833492) (lf 16644833492)) (lf 3293449)) (node (node (lf 10404368998033136959498) (lf 123152819290136) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 139650863194286) (lf 1103489669972656136) (lf 139650863194286) (lf 139650863194286)) (node (lf 9445746397716005126304) (lf 1071957876451164182) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522875)) (node (node (lf 12013854883) (lf 12080300084) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 1103489671985922086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040878251) (lf 936849888971980842) (lf 16040878251) (lf 16040878251)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 1105944) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 9371927873127721943092) (lf 15369281669) (lf 15369281669)) (node (lf 1712325) (lf 134704134553680) (lf 1712325) (lf 1712325)) (node (lf 13503584177088541540430) (lf 936859785516154954) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1269899) (lf 918836583665713163) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 16643981424) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 7231790286609372577804) (lf 62128917192783) (lf 62128917192783)) (lf 2105533)) (node (node (lf 10134659219) (lf 1008900880973791256) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1035953265466703958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810651) (lf 7305658332095684329492) (lf 1810651) (lf 1810651)) (lf 3326231)) (node (node (lf 14832377997) (lf 112161729380396) (lf 14832377997) (lf 14832377997)) (node (lf 141300197630113) (lf 1103478675661520916) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004452) (lf 8781587012478017601562) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3244363))) (node (node (node (lf 1335443) (lf 918828891312324652) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 123157785346106) (lf 11208532105) (lf 11208532105)) (node (lf 120410416455883) (lf 1103509466953613406) (lf 120410416455883) (lf 120410416455883)) (node (lf 7583965233) (lf 8781695118660283990078) (lf 7583965233) (lf 7583965233))) (node (node (lf 139275) (lf 1026932871938015243) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 105560633163840) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (lf 140203773386943)) (node (node (lf 10182981044251920580612) (lf 954865381221548056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276699) (lf 1117012562409291866) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 828750302432985110) (lf 123710025195727) (lf 123710025195727)) (lf 3178789)) (node (node (lf 4228112407) (lf 8412634126500250615852) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1103490770423824406) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 8781505950983259668512) (lf 135805726941383) (lf 135805726941383)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 1116991672695062580) (lf 10000343173) (lf 10000343173)) (node (lf 15637815433) (lf 13690912844) (lf 15637815433) (lf 15637815433)) (node (lf 5436448781) (lf 8191029983444245594120) (lf 5436448781) (lf 5436448781)) (lf 1108019663920054450)) (node (node (lf 1695883) (lf 119852807929867) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 9371954907919625748556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 8781415867995595816972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907)) (node (node (lf 10134634630) (lf 123151745466392) (lf 10134634630) (lf 10134634630)) (node (lf 1548469) (lf 1144050653250650224) (lf 1548469) (lf 1548469)) (node (lf 123710025212113) (lf 7674593214670058078230) (lf 123710025212113) (lf 123710025212113)) (lf 3260721)) (node (node (lf 123158188531856) (lf 8486529189186280128556) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111747289283) (lf 1103509462792863776) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361843598311524) (lf 936849888703545382) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211625))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 917590) (lf 12550791339) (lf 12550791339)) (node (lf 6375989323) (lf 855785093397463048) (lf 6375989323) (lf 6375989323)) (lf 2039929)) (node (node (lf 9731940489) (lf 1144037459715145824) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 1008922872280514644) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 7674755338759085572108) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244301)) (node (node (lf 14698373275) (lf 1117018059967332376) (lf 14698373275) (lf 14698373275)) (node (lf 175926223028272) (lf 1103503963624030216) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 8191246163922941165590) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 1103512761730449446) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15973761194) (lf 936849889374634032) (lf 15973761194) (lf 15973761194)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 119855827861528) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 8486529193584326639668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613961) (lf 1103509464806129726) (lf 1613961) (lf 1613961)) (node (lf 17114718439) (lf 1044957171689521246) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887652990688889487364) (lf 102262098051083) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846771849111306380) (lf 918836586081779770) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078771728) (lf 8191020978444014092300) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140753864720572)) (node (node (lf 10403111059) (lf 1144008871808172056) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 1144040757645852758) (lf 16711622837) (lf 16711622837)) (node (lf 1810645) (lf 936849887495585812) (lf 1810645) (lf 1810645)) (lf 3522841)) (node (node (lf 990879889287708812) (lf 123156845821996) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9445602264933595480224) (lf 1103496267847827476) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892455) (lf 7674593220167616217120) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 1089541) (lf 1089541)) (node (lf 15637815463) (lf 136351925076026) (lf 15637815463) (lf 15637815463)) (node (lf 14698520779) (lf 6124985639985762959368) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 8781650087062056714310) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 1144026464598868044) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 8265096220299510841420) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 828750301761896460) (lf 14295916739) (lf 14295916739)) (lf 1153061708313116862)) (node (node (lf 117110136283283) (lf 918839882200645656) (lf 117110136283283) (lf 117110136283283)) (node (lf 855787295844221082) (lf 9371972933313251541088) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123160269373646) (lf 7453205264187376533526) (lf 123160269373646) (lf 123160269373646)) (lf 3211559)) (node (node (lf 35736342749209) (lf 8265096202707324796972) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235375299) (lf 1103512760656707606) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 855785095276511268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 12482723851) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881714614408) (lf 126457528238156) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724033677) (lf 828750301493461000) (lf 114912724033677) (lf 114912724033677)) (lf 2007221)) (node (node (lf 927837190414745734) (lf 126452897726550) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879702701) (lf 1035940071998275660) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 882806691430170636) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3350935)) (node (node (lf 18143619768329) (lf 136347495612440) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732696719620923834398) (lf 1103466580228128776) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 141302345490641) (lf 7305703369191469744150) (lf 141302345490641) (lf 141302345490641)) (lf 3391797)) (node (node (lf 2886000675) (lf 1035922479812231212) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 134702523777060) (lf 15369609413) (lf 15369609413)) (node (lf 15638257893) (lf 8191210143922015158310) (lf 15638257893) (lf 15638257893)) (lf 3162479))) (node (node (node (lf 9739988966106397196292) (lf 15301959780) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 136354072559706) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1044936277747367944) (lf 7449862223) (lf 7449862223)) (lf 25233924200)) (node (node (lf 10805715081) (lf 1117018061242564708) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 1035944470044786772) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 8781650055176219508748) (lf 121510733373595) (lf 121510733373595)) (lf 3162383)) (node (node (lf 10805797005) (lf 136347495825432) (lf 10805797005) (lf 10805797005)) (node (lf 106115691421857) (lf 1103464381473275916) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892579) (lf 6125039693076896153626) (lf 1892579) (lf 1892579)) (lf 3178821)) (node (node (lf 10773348927598900822020) (lf 8265060178308352278580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165251) (lf 134702523875376) (lf 13893165251) (lf 13893165251)) (node (lf 925797) (lf 8560289146082511536176) (lf 925797) (lf 925797)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 136347495104523) (lf 1597573) (lf 1597573)) (node (lf 1324114368627269638) (lf 1035926877858742324) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15638077577) (lf 1103503967784779846) (lf 15638077577) (lf 15638077577)) (node (lf 17114718383) (lf 8560172060188781084734) (lf 17114718383) (lf 17114718383))) (node (node (lf 11611021453) (lf 918839882200645639) (lf 11611021453) (lf 11611021453)) (node (lf 3288719399) (lf 1008908578629353530) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 6272568601973985820684) (lf 15101206735) (lf 15101206735)) (lf 1720444884563640382)) (node (node (lf 14161240211) (lf 12482723864) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 8412724223781565628506) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 8781505944386189901844) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 990895282853150860) (lf 139649520484396) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4765294659) (lf 1103469879702585366) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 855785095008075808) (lf 56631493189671) (lf 56631493189671)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 12080021515) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 12885606464) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 8191020976244990836744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007251)) (node (node (lf 647199) (lf 1026937272333533268) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1026932871938097228) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 828753600296828940) (lf 981901281160872082) (lf 981901281160872082)) (lf 17249067201)) (node (node (lf 954862087049461892) (lf 1026932871938015256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559227) (lf 9372063005305799114848) (lf 12953559227) (lf 12953559227)) (node (lf 139652943790286) (lf 8781370837496880168982) (lf 139652943790286) (lf 139652943790286)) (lf 3326247)) (node (node (lf 53330676293649) (lf 1035922479141011500) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412128261) (lf 1103472079396962336) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266164902) (lf 1044936279626416164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 13691314252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 14227783764) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 8560009900915381501960) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147479)) (node (node (lf 3288473613) (lf 139647037456470) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 981901273039814740) (lf 11879686289) (lf 11879686289)) (node (lf 1843413) (lf 7305766414088694906892) (lf 1843413) (lf 1843413)) (lf 3178761)) (node (node (lf 1261025489527685128) (lf 1117012562409111576) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 140200551866543) (lf 1103475376321282056) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821457) (lf 891813891356016662) (lf 17248821457) (lf 17248821457)) (lf 3359035)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 1103509463061299236) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 8191264187117543702566) (lf 16712016101) (lf 16712016101)) (lf 3342703))) (node (node (node (lf 1122437) (lf 917511) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 139653010145376) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 5682263784414951669772) (lf 16040730831) (lf 16040730831)) (lf 16712130745)) (node (node (lf 14027071633) (lf 136348770959472) (lf 14027071633) (lf 14027071633)) (node (lf 169328347742228) (lf 1026940568519524438) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 7305586274501646270484) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)) (node (node (lf 12684845205) (lf 7527082324569524437036) (lf 12684845205) (lf 12684845205)) (node (lf 141300197744817) (lf 134702523580428) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859747) (lf 8191102050933888303130) (lf 1859747) (lf 1859747)) (lf 3162439)) (node (node (lf 99517413499043) (lf 954862084565925940) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027382981) (lf 1103492971191943216) (lf 14027382981) (lf 14027382981)) (node (lf 827437) (lf 1044939579503476798) (lf 827437) (lf 827437)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p28423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a2139c09104e539560488e548b2b194c2ca45918ca616422c9c6530b25133e32a84ce861b195c18643118cae0c42185c65706151a2632886889ceb195c73a4e4180de39027bec6bd0d2d3dee1618f148e831d0413140759e5e01d27bcc08702120592371c57d0069065e37187e90e9a0b342fd82d2832b065c34a81949eeb0a847ba4f77820a05327bac0e906da0b320a8c06d02a139ae2ac8e6a9ee7190c2f943fd80e20ff23b4c5550a790e663de876887230e643478390937b14844de47918ed61e4238cc7f70e313dc604280df04fe010c04b4f6f80620f9a7b6c08f1ec93dae01983e69ed3121c2e046fd8b0a2d0210dc0670435030e37e80c29ecf040423d80d69ecb04047b1c47d01ad1b5e36b809a9ec30b6c06b4f5f8c5212520a7c071029d3d761b681c09eb71dfc36f4e8580c63a127acc3a308593bbe77780c29da30a947684f5582021e0a3c6c7f90f191e0e04882b101ad1bde03180c30dee1fdc36f8079000e1fea37dc0c30dee1bec3fb87e90dbe1e0c7aa83ee9eaf01bc15980d69ea706ac0438f529eab002403c4f53821a3bc27a8c03901353d3e072846d0da13a161698e851da13d36232806307460fc27a5c06307e13d263c984948e031c040614f4781861bdc3fb86df00f13d16031815702911c0e2a187029e873c343cb46d180c61b42769c6f701851fee769821a8fc71fec3f186389e7b018c79e4f419e1a1d3279fc0e300fb018c03e4f3d807a01d279dc15701c60a7c39e4f398a86234a79bc0631d993cd6031803f00ed3bee1b682d29dbb150c24b473d80c63bec3de873d0432003c0038edc9df7018c373870d1df53bbe777821e9dbf00540618edf0d991d1e3de87468ef71fa43bd4f3383be0a52770c10f02991e263b587888daf1b5c06146f98df2030a732c31f01863b840b247038186125c73286f6825b00ec03180e300ee1c0c0964f319e360dca797cf0f03813cb603180db012e01dc795cf0d0ddd098618f82609e5312cc28e84ee9e4f147459b4f25856a0d92791c08904c13c861aa836e8ec31fec3b04f1f8f3a1dac37a4f1d8e8e1ef43794f1b8fde1dc2763c4af1d8d1b6e36d87a49e33196c33947b18ff61ec23f7c7f10fdd1bfe37f80c28f5b1eb43e388048f431fec3d04e8385d20bf23a0c7411d060b3278bc6630a421a82760c2e905f51ff63ff87fd1d811c0e38187f90dc13c5623f80d69e27122c29d414d80da053277bc2e91ded3c463fb87408443075c2d082208e731fa439c4f0f8e523c363f486e29e17055c0e04ef180ca030c778814a9def0bec74e83228ebf1ffc3af47438e863bdc16746ed8ff21bb2767cecf059d3c0e3fc87429ddf3bbc39c4eeb80ce3c0a39ac1a10186026436bc6f70fee1baa369c78901861b5c38046cb8e6a1cf436586d30dbe1e1c7754f098df6030a368c0c30dee1bec36586d10dbe1e0c775ceeb00f13c1e3f487829e0b1cf43de87869e07075c10d4f01874613541fa4eff81fe3bf62b081ce9df701d400281469df3025c16686ed1def1fe43a54ef581263bce23c80d69ddb3bb406147098fd21c22778c7091ddf1fa437d4eed8dfa39dc0a347518da61d42775c00907e11c163fb87049dd3019401e80e302ae3b3603a80c31d9a1b7a38fc7db0e3d3b6676c87349dcf06a40a34ee58fee1cd238dc7f90e351dfe3fb877e9dc7059c0618ee18e363b7e3fc86f88e771c940e1470b8e161f6c39d4edd828e01d476dc7051db31fdc36f4ed78ff21c0a76ac6d30e793b4e39e80c30da61bfa0b9c08f02e53b460eb821882e7045c0b94ecf81861d24766c7f70ded3b2e06483689c97392c3384ec9811e05ca727c65b1c9d3a7674e875e9d230d2c28c8e909d8f13143d286750db71b6c3f946dd8dba1ff2762c0a108c13b0e3d282e90db61d6c17e4ec18cb61a823abc7fb0ead1b663f786d90ee20dba36ec6dd0fd619d275fc2c506dd3af625684c49d770d3c34b4eb986ca3ade06a853c9d6b048c17e4eb39d42151a758c63705f93abe32d86749d5b078c01a4eab837a151a3e1c547095a1f0c754c7a309893a9e25784ee9d4b06f41b84ea38a8a3a863d087fb0f813a7e25984ee9d3b1ffc3aa4e9b8a1a1a5a3d1c7f10f453a6607f839a8e2b1b6c38a4e978f6a1f1c3b24e958f3e1ebe3ff87ae8fcb18e43d987f10fc91ea63ff87a88eb31fc43ac4e938a3202840e4819a9d23071c050819a9cb318f472c4e8f86961a5a746c2bb04e53a2e2a287ef0fe21f0a2c6c6530b193a2635d868895b312b4261428983be0a241394ad786b60cda2abc3af0aad2b465688ad70b8a172c56c4ad795b6171c56b4ad195aa2b4c2e48ad09d0f0b3c742c7351d071fdc3a44e8186860cea73fc4870a6d39f635f8e7b86921a5a73cc7851cef1f6c3854e7586820bac1854e73819e034c01a41e383c2078c3274e718cce14e2737c48b01ad39b6288845c9cd711f429b4e698a221182733c4930efe39963fb87929cc70adc31145578126120421f454f8aae153c34b4e618cae08342ca4203842a080c01a4e5f8a3239761a886969cb718fc72cc34b1caf146434b4e5583ca09ca3e5c7fb0f95394e2d98e409ca3045408f8198893f127c25380d69c9f19cc726c69f1c971fac724c7ff0ff9391e32f86749c8b12dc25c80349c8719d431a82fa9c83079415c82289c7f147471ec4b309d9) (q (ReplayFast.packedGroup 6 0x6cc78441f383a607ca859c0f3050e02b2858c6610d3d42be07e80d6850b0ac414290ad83be09ca855c2b506fa0d823fec7fd0fd542a62228443191d402680483eea14f03fc0788c94a14b00e42228098a14713ac213509f84f2427a850c059027d427e04b8f1d1e4542762d98228a1371b0434b50998192073a84bc71f0de2026284acf430929424e04882bb01ad424608e8ec8a11f1b34370508d80ba00d2845c6bd0d61422614e81d504ee098a843c4750b320fc2842c33105760d82841c3311d19420607980aca0ff0e540c58696a0fb1464055819ea0f7392434e4803895a200a83cc5211e2e41de2a390758f8a2012401cf17098a1e8c401507385ba0e6a838c205061541be1eb858ca0db0aec1b3506b8916188a834c0f50951419e0558298a0cb03d405650638a3e151a830c2eb0675417e25a84cea0bb0d54192505b868e1a5a3b1c7630eb23a0a82cc26b1d01415e2b885eca0ab072c1ca50538a1a10dc28050518a1e05bc281504f8aea00d2278c51f09e14136043808b204e12bc754cea90f65412e15d8364a09306f42a550478276133a822c5750ae600d2821c4b50a0141063228500a07f194c34b503d86861a5a81dcf1b06e140e60e480d6a06f04f418750358ca63972819c35306e140c621b863d0bd940be13585eea05b15c42c7502b84d60cd2193c2e9064d40a616e83928d5b1ab419b47ef9e521ecc3f78674a04f12bc279502585760cc41b4502380ce1e1c7838ed51e12002c10d5021811a03c406b501f8a323a441a580d7011a066a80ec50d0a0d406e3768780a0330e8c80bc3f1202b3d6c03c4f63890e13ec0e485369cf303fc7b147e980ca13543f48e790295404e01f901181ca01e2807c5770bd94036289819ea01700fc1f890099eb601da803ccf50b4233a2802c1170299400e31285990c2140061b681a500e93ffe0d781469ffb0384022844d01351d0e13b81d50e853fee0c581891f293fe60c686968dc715fc3714ff789d214da7fac47d0a793fce01e80789fe300c4089811507fa16a62d485af0c9d3fbe24b85f909253bf61c480fd1df93fb628b86969fd7146405643b187660ec43274fe9869e0c2a7f3ced904350e1e1c783870d2d3f9609f851703353f8e25784ec9fc3025c30080989fbf043c0a74fdd8c861a22782cf0504393f6e23487c687070e0c34b4fd98072113403b8fd79e5602627eac2b705c93f4e30e86b09fa315c42c64fcf80da035a7e6c0db007201da7e4c5150d2d099618f82a70e323c447e4800f04c93f2e079828d05c93f2618f81ab02c93f1e786807a9f8b15dc2f94fc3873e0fba7bdc06d1ef53f0610d801307e13ede2458fb69f7f121c1fe4fbd853e166c31386109cdf0b0c7374fbb8ae217ca782cf0507e53ee62bb85bc9e1f3c3c0e14fb78d5e3ea27dac2e906413ece22680989f631b7c03c4f9f8f8e3e7a147c28f0d2d3ebe00483ee9f5b194434b4e87853e166c3138e8704353eae26a814a8e771f1c39d4f498f8e3d227d4c2c30c453e9e01782169f4b04cc0fd80348f7b1a9c34b46138f7a184a7c7cf8f06c13e8e2f985710afe085a7d0c3a707f93e7e36f807c9f3b13a40b34f9b8b2e0ff27ccc31d02c9162e2c5825a9f2f195c328831a9f2b158c34b4f938f120fc27c8c59d1e5a3baa7c7c2c30d613e361b581ce9f170e7c1f849118bee24427c4c2c31f0f122406b4743853a1d0c1314f858d5e14f27c1c6af1f030b0c1b34f7f805e046418682169cb30f5c72c858c9ecf0b0c06b4f5f863a0dac1b04f599e1a01f27a9c08904ee07543a04f518ee60dc27a7c3ad0756193a7a5c1ad0f8d1a9616186a506cd1d16072829d007a09dc0ea82631e021d127a2c7c50a893cee06f804304fe3be2796cf0507e13c0678680788e830a743a04ef9810a3be236bc0850dad1fee03387fa9ddf019c777473581ba1cd277dc0ed1ebd3ba60458f4e9d0b0a7c74246cb80d21b2a76ec1a31dd1098604482609da7039c24947ff88d23b723fcc2a11df51fde0458f588fe30aac7a9422180d208823f4c46f1e0104b6084812c8fcf021479647e180e23d9a3efc1a31e891f760d18f3a8fb7119c7a547d7810a3d4203cc06300f101ee031807a80ef018c03b4165810e059210cc0670431026e042809a84c702241314167810e059a0b4c08702d10fc603483f0812f021404b4429811610a21f7c06907dd0fd603483f487e701a41f9421d80ce087210fc067043d052e032814a829301940a4414780ca051a213c08b084d10ae045842a8133021404c409d810a0272132c08904c910b6045842c8f571fc43d547138fe21c4a367c7e90d9d1f463f487d08e671fa439947c78fee3b4a364c7f70d911e2e3fb87d68eeb1fdc3c547738eea1dca3b3c7750ecd1d763ba875c8e2f1dd438b47c58f8e1f123dac7c70f691e963e387a48dab1ffc36a476b8ed61f7a3eac76b0fa91e763b5879c8efb1dac3be47bd8f7a1f723e9c7bd0fa51eee3ed87ba8e571f6c39546cd8ff21b323bcc7f90ef11cc63fc87308c731f9c31c46d58fc218e200ac6d500291b3e36780148d9b1b3400a46c98d92005203ac0e300c601d2768c0671da13b9e08680651dcd3de60d08f789d1b02447464e898ca23a2273fc5551cfd0a260488288887f024c21f40ad811a02b22c7c6530b1d0c3e32b830e9ca701bc729422980de) (ReplayFast.packedGroup 6 0x85a8d7c327112946b62d08818a35705bc28251a98a06193419d4327810e022419351a78916469615e80d6a34712442a251a1836a0b741cb519f8db6391a87ec5e321f946760e590fea33705bc8c2519986820cd28cbc64b0b7946560728818a25709dc7ba4819903244aa8c9c48b0d5e14ea8c8c6bd0d69463e16b821689b712b426d518d92da25041de894a8fcf00e43f34721823e1c828c5c06b01de39ba8c4c1d3230f0aac10c5185896a140a8c1c57b0069392e32d8e4b0d3946061b48367067e0cea8bfc11f09fe3b228bec04b0b0a0f0a8bdc48309fa14ea8bcc57d086a17b28bbc1dd045145d613582909dbf021c08681a91dbd449e2d091269fd7031c00b8feaa2e714640cf51718eea10a28b7c515099d45b625784c28dbb1b7434e5141871a45027fbc5511fed45a6126916885130ca4144516b836213540a4473384fe0a7c79d916b06d61bbc39981f305ee0c6a8b5c27f012d0b2e1658372a2d308fc2c75167835e1cf28b2c6bb0d2d456e286845c8abf068c071915a8ab7156c2af51638112075c366516181ba02628afc58d0c92133a2afc55f0d2d45760358023002e195c32a813f16a5456e0ab8f0f00ed456613f809a8adf15bc2c651578f020e2e3c6842887070e2c1c1475d8f4e1d7417f4f1983ae1fea775c2a51dd51ff63fe8f1883b715c42c941d983b6076436a514d8db619c28a4c56f0b1d1cd60438734a28b1e3439b473d85561cf22dfc75705fd16ee2df86430b75450606381ce9aef068c6bb513f801a0fd280bc1551a0d3ace21b85ec9d1302ac2304d31868a0d9262ec3a3084d23460a985468d97031c0e78fb88d0f178c27186cb101e234462e815502ae1a1c246807100d6108c1dd886f10c212b475984c691a3317440786cb02aa055c343848d00e201ac46884e3084622ec1dd85471d42132240cc013000e405a365c68718ba039c40c80c7101e073c069807100de01b48a28d3b1a7a34d4695853d08ce1674365821f055a0aac69f86af1a61317640c80c7039e034c038806f00d63a2462e8c5f18aa31648a0913f0a793a2640c9145101d38d63338e8890330c6471a86c30bc61a24334914110324524037914d1ba145561e191538ef21b827dcc06d00d63ee28a8c34b1fd9453e36f877f07dd406e80d80989c6b178c36184e306321a243349141229238d443c914d8b3a385a805c39f2015452e7a082cea283034c333853c9f7334147dc8c3b00da01ac624c15318913ee60368d0500d6315a71dc023002e0d3c09f4d059a0a055c0ac8cfc9a0b34140aa8d2e9bcb055c6d44c4f818e0d2c0e74c3f80da01ac6278c5d02a630fa343d14101a614f43438de51f7221e271ac0c700de01b40358023002e319c6a8815502ae37446888d99027e0c540e74de581a60344038806f0b2e188c6f1ce351bc637742cc8de49c6b38ec71a859b1c6d38ee2ce85a11c751a1e343841b1c2141ee83d87be9f7301c403786691f7145260388e089e8b3d1440251478ee6201a8a0d141101d41f61a8907ca283450489b86670d0e43f48a2c86f228706f442c51418cce44dc34390fd062e203c27188610046005c09f80c7039e01c4037883d0256341c6858d03227f167443c86170b7d44f61ad833f072d44ee2878696a2733a8c26151378cce178c7444da380e201b40358c719abe31c40ab8da2a26b358463981571b4d44ce038806f0ade16f2898c12b1d7944be372878507de002403b512d8bd217ac2db512b8d96086a894c1d3224f0ab410d512589263c067808796a2471dec3c751218aee17d288fc0cb039d447630c85770b6d446e2299119875210fa84fc2a301be3c22390c4fb1d91059618f82790e420594002800f213d1c86390871f0e8e1bc41308007012d445e1a28e56a22b13ac0b4509f853a427a0a5c1a9021a052a889c06503621bfa888c3b70c9d443e27e8556a21b016c26683e6a217046c0a6510986a2066c80681111d91441e32f8a6ea20b0cfc34b51038cd61ac2880c65d0ce143363628e7a8c6b18cc31a90cca1ff144c2b350fd863243b287dc19b0332014c05650f9886e117a872c56f21c943de2b882670bdd43d6346843108b904de1778137061d43ce28f84eca1e30d44055829487bf0f341ef80349edf006c7b74fc5812602447e250ef8cd243b63618688a1d74324046809105ba081414950e9840a0c427f3cfe700f1439e6f48cdd04f237ca7b9c09301223dca872c5d50b19438e1a3830aa1c3062c1c34fad8d863eb286fc093011e143c28250dd8d86178c34450d98126023486c46398f4a18e286dc6bf0d2d435628c845c9163180445850c3812602447dd48398a124352417c839105d20a6861888d10514366250845c9073024c04885fd1f7620e2869c34b011a023c86950d78fda1d5c76050d58126023c2988504a1a7144c0e5819a9163024c04885ff1161434625784c48eb71d6c3d28ebca19f12bc09590cd898a432e17e875d0f4d3f9604680290032023c7f28194a18f02340488294a18b0d34862488d8692023404890c690bb22341aa885ca03311b480c50c9a18620a2458cfbb1161431e16e8294a18b081414b505b8cae416a861c093012217fc7dd8876a0e70d2483950c180ae02b285fc68b03d707a40f5864ea17b1ec43e08546a177040425450b980ce074c36450b7811611bc3e350b58556))) (q (q (ReplayFast.packedGroup 6 0x2c9210ac03502d64892101c215040530ee6828c57189230ea950c08f01220cea8f1d1e304e548660629218a52b024c94a498b86aa262a94fcff50a0939f60b68e7ca53b14f4282529b85620adc2f75299856209ca7d9c0451f654a5e175830ca52b0ea401a51fb820e05221dac3b5087d17562b885d484070d3c1014aeba462141a571c35506e1292657191fb15d5080e10189cd252928de51b8a48a52b04cc1865293807601da948c11b0c9d39360648364960b04cc01a49cd85da0bbc01a49c1939a271c28e89c08bab17542f74ae78cb6393236ec65b0db92b7e2908b0492b72b7c4ad48ef827a0c42474c8ef11d2147446f4ae181564352515c3551455256e570852715cd25364a6895b0a4e253a4b0c961251f14744ac4a3786aa28da946c113022a193a3e1c12b0f8547a628c845ea353143c2804a2f85d228ba899c1cf032917562b885f3090a08242ea5109813e066a740d03901ae027c8844e7d897a140a2eac3510b1e0a442eb8e6284270d442b8826b0bde084c2ea816f0a1e46a47c183388bab47a413583510156082414b42138ae209ac2f785f3090a024c9468e810c8e44cc8f4865304d615c42f985ef090a4a3474086470126146410990f1086a39f490f85d51cc544ce946835102de143c8d483391cde3edc2eac5d5226547a613585710be617bc24291e9087d482e1ac80d6a19b144c8664e8181260d44740833502de0d6406b8027087e482c1bf90f0a51b0d4404f82e1052949f6014927c943f171c2e58a1ea51705bc283528982ea41b2943c0c906cd4a1628983451ef94a0e2219124a50348b4338505b8d8a416a93fc2b506cd49f600c813f243949ee4ed81f1144549e633187ad0d3949de065853ea4eb0d1484dc51321352b8e25784b315c51296252849d01ad49ce20a8256a30715e48c15271879e133a3d6c7ad09b11fbe32f8ad702c61fba937c1fb041600d21fdc3fb0b7949b61b382c3057e16ea935cf1f092549a63ba86eaa4cf1ea43f547ab89661eac2775265814e45ca931c163033141de83b86a09f4f01647d352618632481a92fc02f249d497685e8e3ea0f741ec2a34b038a3e148458149bd8a3e26f24a6c51f0a42253289bc317226d496e1728256a4b30074017813ea4af04f40cf47ab8f5613628f0c49b23c13e1e0388f86897f00cc25f525582de489a0c0c1810d2d494e28e8546a4a30ec41fe50cb8256432a927c19903364936029813ea497032c29e4e4d9c9a19d2924c0d5057a1afc29b86b6a48f19ac3595245841a1642751cea322d9490e02b819ca48314748d1523f845a16f2836c33b20da0cda8f8c12b23e148f609590d0a477146c35a5239837a0dca745ce8b0ce948de0cc819d01e202b291ac20f0b2948ce1eb920e885f11f42178458a463120c29e4021811e0084912522fa43e0cd2916c65b0cba2a32507c483090a47ba501ca03141e14745044a038a42147c501522980d601c406380d3245148ae1ca823f072d48a62548422a44f0d1490a5225866e0ce4048921ea447023c04883389fcb03140e78fe4a443032c29b521f85e20bcc01a521d811e02340ce521b8aea07b290cc1cf033547ae8f59210a42f0d6c1ca52158332067407881cea427179c32752118d7e0d6c35a520f8bc21632906c1c7072d3ad625586371d69482e32991169d6b3ad426752098bb21a22903c5d921dd1eae3d587b2a3df1aec8f74aff8a3e2bfa586c5270a3e2c32902c2411b792c1e2938b06a407192c19a52018aea07f42c751ff8db219ca8fec367066947ee2568b049d8b146476251f98256131231ac12b0c6947de31d863d0b6d47d63e98786a3e7148434e504f8b2a163c1f2904e9d7f0d4c75f51f1a19644c28f7c6670d6144461da91109d2b18fc34b46358c6a3a5250ec5fd143947b60f782faa3d7191c56b47c38a421f0a7a8cf51100d47a61d491c2a3cf1d5c7418a30a3970d248e545bf8b7e19d2823c13500692bfe2908afe87c714541f19046a3731aec8dc51e58062007c09f51e3805e3b228f0c4a301ad426e328909aa3bf3cc433a51dd8246058c0ce51db81fe066a8ecc6bf0d613a7674e8fb4a3af19ac2e05101876e0ea42c650e58b924402758c3d721c93a5633a87ed0eae1e8475845d39c7e3a5475e456f8ba615ba8eac6610c0a1a728e9c6690b6d2b7e28f852115bd16fe2df87ec9613149c58451d181da3d228e7c63b0d2d47361238392a3970b7414c51c98bae163a8e3c3d908c1084e1f282130b2542c630290b0a38b167472551c38412164a77bc3551ded47061048594a37f08242c751bd8eba13228ddc5db0b7546e633386b4a36f0b7c14c4eb19d621312892c0e722494426289910882cb0a840b24fa584163e927bfc10f1efd3be606f8ef88e8302243a0512f81ce44ba84fc085213d42d603390b48fd306c43f4500388ea400a7f8c4891fe13bee2358efa9d0b039474244db8cbe136a8c5c08d231545660219158a2c7019c8b15115835a445287cc50d21f146d601e81f29f6703847d951b3856a42ba7ecc0e11fb1098615382608fff03ac3ff47f981d21fe23fbc46d0fed08861548220825b056409651ab8a1e46aa8cdc50b233545062b19140a2c301048b04e898a323a2286cc51121b14276160909c8faf036c3eb4ad7867e2b5a8ccc2eb23310a2615d82889cab0ae472a51b180aa) (ReplayFast.packedGroup 6 0x11d48d65155807e0e84224915525d7036c03c52e98d7e4ad435a474f838a1cac3a752e78072025a0a4c10d02914b960868166a5c7186c13685eea5c30d2c0cd41eb83d609ca96fc48309fa446296ec4e90906446296dc1a302ae01d296cc0390abd4b5e1d184eb08594aa60f58e8c9e833d041664d07874611b41f84c399a0e4aa461c52d58112021c65652d39912320c7a98c86a59f00cc01882f51e9d4b363be86f4a597013c09f52a781ee073a92ac481075e0ff291dc59b22521cfc3ea85cca453408c1f8800d801a1fee00987fa8c2317ec30851eb8a1214c428151c981ca452c03c51bb858245da8cfd19f15b1468602e8f6b042d46562328494a30b017410b4fdd862e08348c2830b0d1e3f742c751858c96163a8a8c341061d450e241843ea20b15c48e450e5887a140286dc31924c2423e7208254a0d3017494a4ff988a241a27d5c5a10b36382a7a3c29f23293bce04780ff1de53cbe0c78ff89d4f018c7a34e5981da0b3c24a879d0ea5368e01d810901c6059c95380769b4311b41d183ee9a770e041bb86969a5f06c47d54d0782b2055c67d4d018bc240b262bc5e10ae246fa61fc5710bdd23a6753876e9037142c8c241bf837e219a3b8c34b11d11c4e20a82588cff0d4c91d44d38d7e0e9632a915085f33964914421d81b640620dfc86f018e01bc036806b043a146c34382f9039e139c407883d10120c6c42c88871f72368c0de8e470cbe048c2668d2f18ae364c0df85bf1b42050c69d42f9843a146c34380d30a6e30fc35f883d101e221c72387ed0f4244c443086552599087661f867f10de008c0128f2f0a3a203c10e91d9242220f443582f510aa0be427190cb10c10be627386550a1612d428085e50c9d0876407886f2286216479780c7039e203c038806b043a135462c8da302aa341c680831a843b3cbc06381cf00e201b469a84d109a601ac6208d2f10de203c41e881b00c2436c75287710eda1c4c0ec815b024e049417c80790dbe3b9410c821d01720fac84742f980da07640358c4100e234d403080b3015e039410c8d2d0e6e08fc3668d29074a0be436a50db80da031c0e78d2f187e0d4c8dc831a903701c4037806d1a5613546ca480b901617ec40d4f2f901e1a1c61f84e70caa145c797834b21b53cbe343886f018e0c6c42c81cf1e5d34ee1cf8fb0987f30fc4338d3b10de391c3f58e49111214848ea88809a7721bc965888910f21b743018d3aa03b1b9403b4d3b80e201bc8dd4d098aee40ba680c023002e138c09f4c3f8fde221a40ac06d187e205468481571a0120560aa81591a751fbe43792cb0d0d19fe80e867f0d0e221a356c6470c8a05bc82883450d5919fe80e90e511ba199c3f7886f018e008c00b84e30cfe04fc0e78fb91029439680e888710de14843338888a03b1fbc42c901d10de06f4407501d8cb221bc33a87f50ee60dcc3f987c50a9618bc44041bf8fea1dcc3f987c5037e152407683729fd71784439c8730bee22026f2cd631bca31d2797c1bd1b513cb62879254989f0d1419b482188ea074c79647ef8fde222462788210dba180c0378c4f0cde1fbc336807123753a9e3b08322902f19bc27347ef81a61fbc40b8536917b10dc80e48178d7e18ec47c47ef989e21bc41e86bf104218ec3f788f90696196433a87ed102e0d4c355886b0f621d84321886710aa38fc7da842504be17d244dc1a31e5e01f240bc81700463b2435f86590cea1fcc3e287ed0eae151c0da88550c763a0c09186971fd6065240bc6bf0cb219d43f987c52342151a3f7c6bf104220f462786590c76191c43791eb02c6226c40b91050a2e22f43f788ba902f19d43f687a10f623a9c4669131102d23e62878e8e919718ec89d432385d20c8a45bc7f321c9226e32290509043146c41e886f189e1914967882110ce148440a8e470fda1e843ab91311196142c44d8123099e0f541ed88b70bfa23e244dce8320a2226a7c9cf9300294b3e9678866a5a3172446c485f9102124442f52cf90de1474627866f10d6139c35f863b259947162d091c4989f4b3c273886f0046005c34386670cfe208409f88151f72313c474c50f1f59208643788e90a42147c46648159042148440a52cf89c6221a966c50b1d1d4b2e43385211111317e0aa815318bd4b2617486d4a58f17841068d469f6300f485c8fb0a58b176c2de508fa11e01e2961c4d50fbd40ae1a1902aa52f40bc1359202a013054c80452178d7e485a8f4c0ab23d14a2e287928aa33b1b148ce5175868645d28acc0df22b139f62878e7ca25f0d0494b473381b61cca776c0651dd941fe1a5907e9e5b16847969126a013068c8fd47df82ae44bc73b87df0022001480442d985c20b6406b52b38d7a142495950cba2620ba486552c186a2426a838c34d20e1188633586210d654afe2c6920107bd4af61a68696a57703fc78a52b9839a4ad295bc2b7215d4ad61ae80d6a56714c42b35217867e485a2e0c5ef1caa170290cc08f011a4862958c08d0126117a957c08f0126141a899c08f011a031489952ad8c8a191c0904021868a03341b38020a55703bc05643d38ae60f4c2c6416581be0592954c15902a6311a953c71b0dc14a962d8864ea5470d2c0e5900c923f0d5448f4d0581f6096a624c4b509723b22100c5750402163a592c19f033604448504b0d80b604fa56fcb0d15be)) (q (ReplayFast.packedGroup 6 0x3dd464c859d082e323c1cf8f91192e11cc1f887871daa3bac643938b1916092c9488c88a7173dd464c841d081a32549c58c90a74f093464551f5a3ea1742948c2bd012203dc03592f5192a42dc06b4f8990ee16742cd8c911f12326a0a5c21b0e16052a8e8c62923a13b760a6811925210aa60808c95274e036407c8c330202325407e8c811dba321406482a919224ea411442a981fa320407c8c3302ae068c04480630202325406c87df09aa3cf464b86df1e1a1f1c15382a9191a4eae7db8c9aa75300cc06583fca74f11942338c9324aa324276ec08902ae068c1528edd0e7a11a42358c8b191a325c64d93a586f23e0a7afc157271d3c8e14e82771e823d7c79153a389aa4e3a9d0c77f1ca63904648859707e51c0e2348702a73f101c64a534b8d5e17a49a5853ea73b322c1168c82a7374dec64153998b2e188a9cbc06b01f2035a9cac1a505421f1a153c089054e3c2276cc46708ca11a42358c911926325c64d809324aa4adc76c8c889eab0a7c1528c891eaa321a9b7c47f0d5e154429e508d9e9e42327c8c06b01ee105c647840d083a324464a839f08ce108464c88772716122c06b829b057a0b046438f91190942de14f80ed0916121464b8c930116119c03490b71e0e4c5c78450b7874610841f8859d1931400e0348c8901da00f403c86df2006321414f93811936122c2428c97192642dc98bc1b1035a4dbc63e5003991203b401e80790dbe1dfc801859726e6326c2458485192e324c6d084d5262e31f2801cf4d192612148018c9aa72703dc8538c33272300f49c6538f829a31f2007c00f04314e360738078a70b4e141f8538b882e323c1cf8c9b0c221894644824126994e26644824b19154e1e0768631092d400e80187daa69b16649a69087270b47d42e64f1981123c629c1cc87210a31fa9bed37d270303b49bfc2ad23594df6619937b848a322a885c15118f91bde64a8597053e3f9c5ba86f708ce11ac2348c911936325c76c8c810fba442c63e4fe78006002c7f34ed9890e01c42d18c9910ee186c76c80d6a5e3022c23286f69db303dc61985b3190a165c9bd8c8d0802323c9788ed920254dee24393798d5e1da2885c14d221604642d453778d3214f2801c39f191e184420a8c988c2318a415180ed20060b3c2cc846726ee1f6430853778c520a8c0769003059e16643e885ff0b99400e15190030e914dce64482a301da46b4642937326eb08b4645537399124dcc64c82a301da320c01e80790dbe400e3c59002a6e70a8c07691ad190a4dc611d8c8aa6df401463f4f7584a2322a3a7cf7506da06943a7432986520d44746536d86a2027c0cf4a33931628cc2ff8a86946717fc518ca4306aa28c24c6ca4506aa28ca4c5c98d1316267a549d17704b9247e48f892a946f28dc549536b974209ec5bb4f0b81c63c2a9b4c5fd13654d9e28c8460a6cb146422c4f0181ce3c0478f5363873e421a993cc31184216845f6519580ba0f9a7b5c0570ca619541d493269e3f110c8ca4ea98ca6195400e8f6a97d32fa42cd859d18452fa65f7859917d1248678f8494802300441f7491f923e248229dc4af1d5213b2067c53b019e035a1c2c55101fe0e140e75361827a0d3c28b921ca6bf0834882454b8922152a9aec0930122023c19c833d0d2a193428350c5811a0244862535b811a023c28b92e0a6b314541f092b0a53b144c7be40cf819e024c047929ca273024c046845d256212341dd9138a6af1a343479218a6ab0cfc95051218126024489048ff8c8e192c2db48f791fe17dc86188f6a6a7367c0ab8d5a90ef430c43b5351847216f28a4c22f2291465e3239196a69f1f5439f534d99061614647534b8a7a142428353499f8a03340678623012602442f853478e461e442165345812602442f953438122023c9845029869240a2984c33f06714186048808f0682418243ec66b0aee4c2243bcfc510fa21dc2e2888485eb00cc01882f4a6830ad406b4433879e10cc22f533f869a0814148533d88621162957c4851f51287e32886550cae288c9578afa942f287c50b85c914314cee32a865710c2203c095883ca67313f429b533781ce03946004f579eae16e299ac483091617b2999c9710bee25e2998c5f712ed4cbe2fb891ca65b2dc4995c24716c52b367ad807a95972b3456585f916692b362fe85f715994ca62349124a64f114c1f352438d22194c3498655075244641f384fd24854c960d791fa95db2bbc2fb8aeca64703f414c532181ce3cd298fc5f9092d4c760ef9068957f17dc2fc8abea637111489253198ca6194432a8af495f317244b64af595ea2bec2e28af8a62f05340178228a627194c32a9313262b17242e58af0a627194c32a8af795e6171c57b531182461a44349921ca55f04ac4bb49618d2218fc06792af0a6d25364a6896112d14c3e2bb85eea61b15dc30b85ee9fdb19541a88feca6170d6c1c953098c2e16da95bc48b256d4c1e21b91aaa60b19ac30b85b8a607194c797530189be0f9a62dc0e501d203b462d4c418352068462052ff8a86071297ec06301ca0a740614f3b86da0a8479d4f419e823cf23d6c4ad0cc63c5c29087aca5f7010406e80970c02458297cc6950529448e1d0842922460f0a955c04d25554bde28b84cea5eb024415e92baa5e71a4c3488198a5e30aac10f52ef853e4bb62ce9228a35b) (ReplayFast.packedGroup 6 0x1f746404221a782052c64d85a5190a054463e81a9028e324408d810505860af46468c87063e4454732816908e6119c2748c97192a187c2a88f128297052c64493c10fd1052e95d80d5028e32442d28c8502a231f40d4810505620ad46438c8d03ae0c7c0a582210fd2325c39b93bf0e3632547fb8168a577051c64885a5190a16842d587e9828e324423a815118fa06a408d80870b4a32142d08eee8b57051c648815118fa0414011802901b24efc06b8c9508fa11e464b87e91925169601785a50b564f0464486d1856608a22d5c5a52576054463e81a9010e051c648811b0b56326c645823b0472326461985990da116ae2d2802f0b554aee0a38c91005e11d464d85ab858208a22d2c16302a2051c2d29371271516962d28c9502c64eac15f93b502a231f40d48087028e3244032811b020a008c014847f2576035c64092a501f61b7c61987050f8e055c23993b90d5e325a2d2d3b31912058c9d582bf276a165c0a88c7d0352021c0a38c9100ca046c23385ab0dfe1c0464d87510f12169464c863107e60b4c64b836b1f054ed60a38151278216d4644823727154eae9d593b49ccb054463e80870352041408d80651cc94eae0b181471922054463e80230052170c9c582c12756118c23380d7192a429c08080fb190232247a0cc3302ae3d029d5c151028e058c2e1938b058216d42cb815118fa06a404381471922046c64582390da230ca9c5d2ad11fe16dc3248120a6ef4e2c64253478c524eaa84ec03f277e3c0424a8c930882443a7cdc6e500f91c3608d8e41190e0224753414782a231f4032811b028e118c243848108f6122464b8c93192a326c0d8808b277e1c043ce84010816323c64c86251e3d051e0a38e770dca1034619870d190a3e6c64484012026323a7cdcf9b05664f4c84e470d881a30cc0a38e770dca1c3476a811b1f124d1c64480b51f354d1e08d92d78ed601e27c4d0110ed7001c10c414782a231f40188b7527b232340a380b1017e06c40d181a9192e320463f811d023e4b5c64283fd0ed616a464a90a7193610247c48c988ed73e6c644811b00622dd41fe85970b52087c64d873f0c521e743b584970c2a15049bb52d7857e4b5a0a3d3d9191a054463e811b020a008c0148147081a30cc0ab8401080e102c6408c8f192a32648d9803f277e3b649a353d982a231f408d8105004606bc0a3840d1866055c2008407081632046478c9519323b6401f93bf1f364d1e644863111063a9a80ecfe71ddd3e6e0a88c7d00ca046c018901d05660ad41588c85191a321c0d780891f363c249df939e8e171c2c775501d82a231f408d8105004600a406b939701b203f46198c8102ae068c0a38eed1cee000c80e52d78052008c06b815118fa00c45ba81b1034606a464b8c8118fe3d8c08e82e107f945269d98c84a13b427464d4f9b8e723e6c77551158e3a1ce40eb82188ff7118c244848b090a324464b92d7192516d6011802901b24efc06b847f192916b63fd83f48b5711d411e8c3326e608dc368859919310b862d685b50c9d046e0178b7505360b842d58c9b0452445463e8119023610aa88ac29b0b56326c01782e10452186430b9115192202f40829149268d4ee68b58c970a7a15542a893b302054d1e6978147192e14f42aa93b91901452614d85ab193600bc17082290c32169430b8597222a324406080b30062006c3878e770f121b941f883f300120e8c1cf8c9700f2324c647853f0a7a30cc27c84fd117a452498052a5992a429c07d8c811866055c03e511585c242742d58c9aa13b00bc84e45ab85c20a8c9db442b8b564a92170cc85054a321c1558c8d05c20cc49a382ad193610ac64b86af269612f429f442b990a0a9464382ad193617a464982ab191a0b841988c7f063a008c7aa8c950182041427591150e461e44216842b074642a49ebc40119210b86642829f191200a414d93470556323401180d7054a321c0178e8d05c20d829a3cc850556323414d93d706d20ab464d84851926122464883a30916325c1528c87055632340608105063a0cc463f84eb268e44529ebc2ad0c3a326a7aac2ad193611fc7aa52138d56484a9eac6b10c8617b2381c1a70e054ebe2cd82ad04361cfc3ce876b275d052e15684d50b42052a9e9c46b08ea11c464a8c911926024c3f053d1856e3c529e7c73f1dca1e2436f83f1001201ea9e6cc87011209dc76753cb8c561ffa9dfc0e701d64efa9e4c49307161e529e1c08901164f0c64353c79eea30ca9e2c41b19314f0e2f48c92a78303a407293bf99023e4461953b185464ec29dec0e500f94eee2038c9087e713541f953b982ae4e2c61953b7a76632229dad37119313d066198c8d06da0a840719375190600f47a08277190e394c7208c910b2e17a480c8c92a76708cc64553b18c4e0b4a7dec03f0802323a7c4c07110ee035c849829b057e0ad46438c851912075c7c4821b0e7e1dac7de53af855a118c243847b0902185464b8c951926039c9788523092d45de0738ea685530304059829b00de21dc1d193af0b2e39041149177190e00bc641829d007a322403c86df0efe0fbc0a68c7d09aa0aa47378c96a75f02cc80c803d27394eb607e8fcea75311941d08428a69b323c1cf934c847b08d411e8c890c2232627c8cf91271708e46454f919f221034648529181da18c478f4f91990a)))) (q (q (ReplayFast.packedGroup 6 0x1eec11f83430a5a0c3c2a081be84430aec619806f190a01c4648806d044231f40068c8d055606bc40c873d08ce3d7c6458c951dfa320211ed1490fd2326c15d8c33055a1f843c18c87047a3bac77286df0ff6324423a88188ff70aec6198fbd00f11f861568877057630cc06a84630ff6206464887e1090e120464a8c971926189497893af035a06cc0eb8c7f191a321c198828503a6320a3fdc2bb04791fa643b82bb1866051c15b8c9501ae4efc2318489090a122c6488c93192e3d340458f070f121ba480c803d190608ac642861d057630cc00690b500fa32347af836706fa3202209c2a31e110aee9c4937b1eea32643fd8c9b10ee01ac3f48c9501f6104c23d80d719064ddc7ba8c990c4e0a6c9e08f911902166c0e9821b1d0e1ce413b874d190e1fe415d8c8c8ff73dd464c887700d61fa464a80fb082611ec06b93c1058a3e4464082bd058632341b6937b25a5104e3f48c9501f63dd464c88771f2232040358c910ff6104c64d847f01ae0b0415e82c3190a321c6468eeb0e721d34895939a882732443f48c951eea3264313937b08264d323fdc0fb1eea326443b806b0b3a16646428c9b05823c523f4d3770fd2442a3fbc29f08ce16749c387971e0e1ce47e047e9853e4f047ba8c991f2232040d1840d1922119c976470d801a0532385c4671f150ace6488c850e1a320c3858c9b27021844159470d853e01a49df8463001a4df464d84850916324c64b808b07464c5c7848f0727460fba385c2c501aa42dc8018c328def322431893c1045207740f28c830e86321a2dac06301160a8c23191d11d4e42a401b83a71ce516b62008c8f24aa102c01f8c9319324ecc64486311e0110ae06c8078873312349e086f686af32642d18c9a863f17a40458c9285634e9c64c423d986608860718c81278232249df8c951dfa322a0a3c10127a1046e6408c3302ae046c0a38c8919163c4c05a80bf00de052e39e8c848237052c08d82b71ec9052e04988771926326423684091921051e03787dd1909046e6408c3319121f746428f410aa21abc231853c801b2dd40a38c91029631fc08e811f001a11d4239846d08ce326c64b8c93192a179432786a90aa245ea006c23d190a003464b81471922046c9df93c10442325464480d50aa20adc15885371936321c2d08eeb228a16b208dc1471922054463e823d190a003464b814b18fe008c014811b034606bc6408c8d1f2215542d58c3319360c7c73c8c9527023224857837d223d0c7e2aa80d5063d0ace9e38c988237046c646800d192e0acc1ab8c9b2786122c35793990855046e0a38c9102a231f411e8c8500ca046c1ab8c9b27863c2478687390856167464c918925ae0e64641442b823608f47778c84873309246194357856608f464281471922046c2d08eef028e324411e8c850b42180c0068c97029631fc01180290112022c43d8c871926120c27e80d724ee17ac8eb42b3847a32140068c97029631fc0a38c9101aa0acc044808b190e324c15e84fd193614fc2f585a123ae21ea159c23d190a054463e806502363c2439c82b319360af47688c868567051c648811b0b42087a11ec00d192e08f415c8c870112046c1598c892782054463e8065057e32340d787010f2216b437f839901aa10ac640836d035e14fc34c83568b5b052c63f8147192213a427e87f7192510ae11e80d5001a325c0a58c7f0aaa0c7e0b68536847b052c63f811f023a00bc5ba842b063e08f4619814719224ecc9b9442b993610ac114423d828e08f464845ab89164de22d2c48326710c7e0068c970442052c63f815118fa019408d80230052325473c847d1902035c0d185510a6e13f4649808b0f8e1b7c9524221804600a406c93bf01ae11f464a400d801a32140a88c7d0362051c64884d502364ecc6448c8b278208e41168c33190600f403c86e90e1a3a9c3c48597227d00361108c89028e324418f8c9b0b4216942d5800c8b4b051c648815118fa04141588c870e1634ba18fc2211912054463e81b1028e324426a811b020a0adc2da93c31de108869e0800d82a231f40d881471922135408d800d0b42326c9e1815118fa046c0d88147192213540828ef0801b408c00683f48297051c648815118fa019408d8087035216946428eed19120c7c9e085970296325c26a84730e021e242d6414b8fd232340148eed19120884011814b1936058c0a38c910062006c3578e6508da1fec6494e658296326c3f48c8d0d5e00a47768c890442008c9e08e6501ae054463e81a9010e019408d81050df21c6c1b4831d02d213a493b47e99dda1fa46444eed8296326c0a88c7d0352021c0a38c91023604140118029056e16d473280d7272e03f40808c33190232540ab84671dd93c4e9d28c8c9ccb052c64d815118fa06a404381471922019408d8463090a122c3808c93192e1e241d184d507dd1fee2f48369243e460218fcc890442169464281471922054463e802300520c7c64487e9191a4f040a58c9b02a231f40d48087028e324408d81051de213543f8cfb7192d1fa611093c10296326c2d28c8502a231f40d48087028e3244032811b004600a43f486f90dfe1fc4732878d073213546438c970ff6035c2f48c93074610b427492770a6e1a642aa835706da32023f4c1471922054463e802300520c7e231846701ae325407d90a71866) (q (ReplayFast.packedGroup 6 0x1b7c9d093cc85670bac8a84289847a052c0cb8c85001a00dc0eb870d18fa0aec6198157190203f46448c8b06f64a1c1168c83214e0364031831b047647bc64c8e530c624f3211ec14b001a075c3868c7d057630cc0ab8c8101fa322c064837b06c2429c2aa8f8319364dcc7968e7f192100de15d8c330e1a31f464581d70192055c640837b06c203f485381a9036231fc64b832f1f0608f42968c9a801b1c3463e8037001a13d211ec1d7214e1c3463e81b1192e06a463f82bb18662dd42d68f6305c100360eb803708f61b7c788870d18fa06a463f814b032e321400682b31912036406482bb18660a24643823d27390a260e39084847b075479140378296065c642800d056632240eb80d9057630cc0318ecd006e00fc01e8399191d00360eb80c9001a2dd4044808b010e321c6498c7f03ca0cc48418ec909ee4db469d83608443068c7854197832e320c0e982210e861b7a110c19719060aec619803d0441065e3868c7d03ae031c15d8c33001a065c0ab8c81214e08f436f85b5191e0a2439f87390f120c7c044808b190e4c74649431f857630cc0eb870d18fa055c64090a70b6a323c06c80631e120e142008c911f5e4e32144c1d70e1a31f415d8c33032e055c64090a7047a1b7c10c82bb1866001c9c6423d82960aec619870d18fa065c645815719020dec0eb80d900c62dd4772831f0f8e06a40d88ed118fe325c6438289066205ec3de8e4c832f075c06c842b191208f41b5819708f508f62158c8902961c3463e81d7057630cc18f823d0362068c64b8c81214e11ec36f86e91dca1e741ab8c9127023e0c64d435783ae1c3463e81a31902429c0d88c97035231fc0a580cb018e031415d8c33001a1bdc647909d0c6218a41ab93468def01741d3803503a2086c2cb8fa088f7075c06c82bb00fa30ca11ec23d03ad10ae0a58c8b06f20acc18fc089010e4e0a159c70d18fa075c07e8c81034608f606c82bb1866018c7cf414b8e1a31f40eb80d9057630cc64681af047a322407e8c8102ae052c9db823d83ae036415d8c3300c61c3463e8c8d035e0c7c78487390f8e1b7c11e8f89190908f63868c7d191a06bc15d8c3300c6075c06c831f0f8e1b7c11e8c8f056600dc01e8399990607740eb80c9018e031415d8c33001a08a42cb8035252a0e9c6498ee919210ace3868c7d191a06bc15d8c3300c6075c06c831f0f8e1b7c159423d857630cc01f823c863f075c063800d0112022c001800b190e324c18f8c8303be41a4647823d0dbe3b9410c9375190908f60eb80d9057630cc00685b500ee429c11e431f858a1c3463e8c8d035e075c06c82bb186607bc18f8c81214e0e64642876b04ae1054647439983ae323418f8c81214e322c11d8c990c62220a18fc2bb1866000c3868c7d02ae4002159c2bb1866088621581d783ae324418f8221090e4c5c64b4221863e0e6464a81d7192201c423d8c8504420aec61982b318fa06bc0d481b10346323463f8c971902424c0478e6f190e326c3148e850aaa3e3218fc399192a0c7c110847b190a0a7c15d8c3327821bdc647876b807e16d475386df00161d0e77282188def1d0c6438091063e075c6488071044211ec642829f057630cc9e080630dee3c240458c930902035c15e8c9b0ed6165c7f3476b83ae324423d8c85080621ec2cd8c988e870c7c110847b190a0a7c15d8c332782018c0448f090def0aec6198399192a3c342da8c8f03ae4f5a2dac03f271913d60d18c808733075c9dd431f83ae32449cf82bb186602fc0eb8c91044211ec642846519260e6492a42b383ae3244006814e83af00340eb80bf0565075e0eb8c95057630cc11093c108f6321414f831f10310e160068145271d0ace0a682b2863f16749e242b383ae3254110847b190a0a7c15d8c33278231f464582b30b2e0c7c64d88191dd211cc6498c970236075c64a85591cd6169427a838503390c7e15d8c33044211ec642829f278246b2159c22108f6321414f93c10566326c2d0847510f63bba159c1d7192a088423d8c85053e0aec61993c50b3a3ba464985e9190e3bac77286df2026103c64741d787d2088423d8c85053e0aec61993c127020acc2338c9b1032165c0eb8c8701220af406b806d18fa16d418f80631e123a9c39c876a8b6b06bc37b8c8c83af11ec64282bb1866088414f8467278220642cb9381193600342da8c8d03ae4e3c37bc1b10fe1075e23d8c8503ae022423382bb1866088414f93c100c61bda2dac47b190a075c0448467057630cc110829f2782018c2da86f79e121ce410c45b5835e442a296d373192111ee23d82b9190e0b0464d822127824dc464c862726ea1d0c641447b80de14b464a8ef5192611ec2da8c9088f714b464a806f08f6035c43b8409193116d62968c9500de16d464b847d01ae21dc9e24611888210a22dac52d192a01bc9e28221057630cc43b80d708fe326c2cc82a3262e3ba2296c06f04420b149b88c9910ee035c37b82bb1866326411093c1001a184464885b3090e120464d8c97192608940a6852d0b69184611086110c32326a296c1b118f90ac601f8f008443322411082b0847b3d7c6404221a292088443b859b0b3a326c64882b71f0d088611e8879191608f4110807100de170c8cb85bb192201b463e80d1001a4e941bc8c9706c20d9c23983f3274606c434c878505ca) (ReplayFast.packedGroup 6 0x44561b091d906d132c6042808b1961442e27c84830769185623582a30c52185232dc65f0cb543a672284ce9b37366c29b46218d7a18826d9c64f1b6312f425d80349b3714fc35e86b29aef11ac314849698f736cc6d885a11b3531b61ab8485205d31ae6358c6d0c5231ea635c6250c4e31aa690cd21034206a46954d219aee348286bc57f04d217ba85ece410bdd42de1a1826b052942a61a690e89e9702448d34ee3810e3d2a59bc0871dc52856072914b2025281650a852714092c1e5838b36a14f435c3384fc98caa3f22851c33f0669427670d8fab1ba5274e4e985f713b53d4e06f8f52969b11ac8e84b49969a2d3c2e28b48a0db0d8c90f906c93b327644ed85c513a5425e2368e0ea0f70d8c6fe50558076038c0ac8076a08f022414e8f08a08b3f0c01f8acc999302240428cc8a0871afc89e4f519ea242c281bd03715aa18044e950378bfe4da2811c48522313a5e13481ec91d3058c4744c819d2e13c2555c39f19012aa655485f715551cbe53085f714c919fe3e0876f037a19fc75241f58d921cbc0fa467f8cfe151a474c8e906e1406e242843ea02b0b0c1b2500383f2081c01a4ec39d8643424efc35513bd40062fb89fa9ff315c47fbc5df237d3f9e49f85f712813f762f5864e9fb7390411482c1187d3f560f78ef6946328c45434fc1823205327dec46b2249135e32f84b30a3a19c493384d68cb7196c5384b3395be2cca39cc1a10e71325e0d08c9687e711cc1f94faf8cc647ca219c50b08653e861a5920c9f3f022497e41658356059262ec46d18b93e4622193a8991701ac6454f8f88ce3f0a7c6c1011fa93e2e28a92709f1315dc982457b8af64b8a7c3c571241d3e0e98993189eff00e49754f7d88f23fe2010c02d00413dd628590429ecb021496a4f638bbe3f7210ac34504293b7e0328ede9ebf0d749244f5581ca40627a0c01b1efd008600c8020885f14342174f3d8bda17cc24491a495272a4c12d4ead80b23ab239cc0dd038505260d48148801f1c2439c800f1ffd3cb613c92e69e470d141a8929886ff0cc40648ec923c604449b6437586ea0dfc34b4f1b827604d48c14f1995c63c6c75744ed8a8a13b4246842526c915d61f083d30b1a19242ba92f707c6411a78ac34b05c6071c1cd4c938d7e324a350c66306aa3c848a386a0928717844a14f138a223df2788c12324c53c2e16b90f09e030f5c77ec5e123813bc65928298916f144481e47a58f4a22da777d14d22d93bb69a98c6e9dd714d430e91d89dd3185c8074ed98be617b4768c2bd0c453a1e07e81ce9d0b09c40f64e7f9b2635240ab8c609ccb0afc1144e618d021a5a649cc930d69394e1ad8c93242138e635f833f261537de23384949beb01141e092cd0131368e18f864911791b4e03486d29a630d5478b4c9b85c60e6a64cc2c30d5e326464d86af0586122c29f816f06d11f7e23387de9a5f068c0e14c9b83364b846984c998a1e144c8c94c9782b2368a64ac5e11cc1324e35f839507264adc3594c9181c200e480d8f4c991f0c248504c8d88e613541fa4c8b81ee424a644cf8f0d69321e2c2807b22a60f12642c479087d320e23790a299034e34233914e98ff066c029819898fb016402a819c947f40546d04a2b945628fa619c51f20f513be28f90bd09dd2dd62f98297090a446a59fcadf167d2c860198273057a45e2369d36308ea1b4a580c04501ba425c0b34abf84d60d0c14b4943a57e480482283df2469206634684608ff70d440cc47f18bee2cc23f4c0930906035a3f0c51d24b91ef62508e688f23358468b815518e51d0e3a18e390c4e37d23b5cac50bfa2c9a3a1c6250c5237da39fc51d16351cf655f8b1a8e472c042908b208e1b2c8c5818b308def17dc58945b192ee17e44a145ad8d8a0d2c82a45ab854a3c62296cec3099113de32b92bc89eb0d3c81b447b887a17b2215c27107be3f42209c40f25ed0e66828923125150e1659b85f716790d5e13585f2863f10dc2f942e18412441215dc0e908250ab61a58396855311a4070844509d6059c391871f0f221bc4213800901310a260758fda847b015c94a41d78c4612142f9411b811a0d1408d414b81c64b0a08dc0a7042900de22990c0801b00340a58c85006e323415093b6806f052c64293b30296321415d8c33023600340eb8c8902060a8c14e80371936321c64893c51c820aa42e185b1225a324a0cbc33121063b24287936c8297322c00682ab191a0ab464d81d7018e3d5464a829f19121c3463e82bb1866046c640815701b2052c6418f3d0dd21e741268c99274a4f2c64b414b801a0a7c11f8c88823700340eb80fd19120a84646829d190e0a8c64d829f190a03043868c7d006e324408d86df274213542d58c968237075c07e8c89001a0a7c6429393273900de006829d190e0a8c64d829f1ca63212006c1d7018e003401b8ed9214d00de15d811b03ae040c00680372775046e00680bf0e1a31f40eb80d901920aec619810101fa4f4c64a8c81193611a408d8157192e321464593a50e7a323208dc03719220aec619846b193616cc2d640378e1a31f40eb82bb08ce11d42398c95214e326c08d8c96801b065c642814b0e1a31f40eb80d901920aec6198063001a055c6458c81045a0dec85380fd19064a1c1b08c89006e08f464b82b306360a2411d91ef192232649c984d50c62))) (q (q (ReplayFast.packedGroup 6 0x1c4037806d0182353408581bd10de034423984671aa215446a740d180de01b403580c118861b2c42c810b0372008c0de886f09be056467c8c8f1a8200f403c86e90f3a1b7c3bf886b01a2197433a87ed0f4204c47f78d4e8263137c038806f00da353420d840f1aa6352c2e48fc31d7a2312085c86b01a2197433a87f30e2a01bc036806b0182310c0388d4d018e34ac0ad81cf1dfe00ec2a08d331a9d034634e887881832164435869d0216057406081bd10de137c46b88c31c8e197c25687eb0f52136c23984d88183057405a80c101a2042c09887f30e2a056c01d80790dbe3b9410f41318d3a04c4435415d81a2042c43586cb018e01c4036815d02be073c69a8f471a5a08fc69481d303e6391c78241f39e6221620afc10b01a2057434e885910d6137c46b88c31c8e197c3f587a909b63d1c8ef415d90b221ac34e81b9036e4074155829f11ae1b6472340d182162164435869d00e201b40358c4d02be06f443784df11ae230c723865f095a1fd43f587170f52057426c812308e603420afc86b0d3a057c38b87f50263391c46b40d180da01ac0388c4d0216216406880c7004a06d40de81b9036e21bc91485ab05560a7c6228c4b188e0ca43f7900c82172164435869d0d96034c068807100da01ac32e86750fe61c5408581b5037a21bc0988c4d02ba16842ce812318a6314420d824d1872188c1b686bd18963edc87f413190b2042c0de886f09be06dc0dc81b50d9621ac32e86750fda1f2c038806d0046056409884dd03e600f401f81f719fe323c6a141f780da167c2ce846707da13442c382a51066082446a41f390de137c435806d00f21b8437486ed0e621e740fb8fe1043212640f9847307da471446f88cd0a624acc20d8d7483e71b2c038806d0046005c67f8c8f027e350c17b81f2893321bc063807100da005c13a80ad088212842688d6d0bf6126226ec65d0cea1fac3d48ec711760fb429284dc83ef21ac365807100da008c00b85c70b3a33fc09f82f7191e350c0e981f689a30fb42fd88d8843301c40368ca30b3a119c654841b194d04c643784df0d9621ac42c865d0cea1fd43b9866f00e201b401180170262086403c86e10dd21bb4398879d09a21b5437d800d194604fc2ce82f7195246d420d85fb092e329a37dc0850e663a9c155836e8dab01c40368d43193a167404b82a50bf6125a268c6cb09be086403c86e10dda21640368023191e003411f8085012e33ec1638ea684331b2c0368023007a00e40068c8f193904c643784df10d6216432e86750fea1dcc3f687a10f9604c42cf859d0432000c01e803f0b0e1344435866f0d9601b403086fb06364b1c45f84ad098d086603c86df1dca1b54753800b04311b5643588590cba19d43fa877309a30aac14f836e854b351420d8d4682631b2c06880c700e201b40118cff191e05f46a18d25007a021c753829f054a355c3f78d54821721ac32e86750fe61c54063807100da056c0af803b021634d40e78eff0aaa15046b68d6f01ce11a4443410b8d9621ac42c865d0cea1fcc38a815b02be00ec3fa8773018e01c4036806b004e005c2d0859f0b3a04c436a81cf1dfe45042a0810b1ae6108c0738467271a449437086e908821bb43ce83e7092e4c0c16580971951042e06386cb10d6197433a87f30e2a057c0ad803b0b4216742cf81310daa073c2aa8eff0fd61fb40368061082a34dc6b88d6b08e60e7c1268d59053e404407286df0efe3b8c7e18d2709a205dc0ec87e3194e042c04286c89a6f031c435865d0cea1fcc38a815f02b600ec2d0859d0b3e04c436a81cf0a8234ce0738467110f4e3489286e90f3a4c7a36ac86b0cde1a7406980d100da009c69f8d3d0836105469c8d3308ce139c2a091250882110c69b8623256610fa098c03b024621ac33a87eb018e01b426084df1912073c17b8d3d0836105469c92f7271a12ac37086d51dae042c098486b910e4544365469d8d961a748a8888690ab081427a469d90ce176c8a6806f00e2176c2dd860310b2391c3f58e490cbe44fc78c88890d3a0d5428d852710aa4144435513f80de01c42ed85bb0c062b9c4445067841a340278cc6490c8a01c403792c49a330d448334d1587ae3e1a058c0b100ed33f635e924691bb20cc2ff88d4909f081412946cb8d96203a41ec5f707851fbe14382e48db7069c0e146cb8fde01c4036806b0046005c36d8f19098204fc61d86cb0aaa20f442788dd025633f468a84d51a3120f631a883c9e33218436d8c8989be06fa36dd19310c2322436d8fb9227e19d43f687a102463af44334c898fde221a36dc7ef110e32240919193227e219c43086db0ce93226063834f039e06d43f78859225e0c342aa85630c8e322444388551e3222228c9c0c72326137c0e75193827a3ee236dc6db1d79457e09e834f25ee193418647ef8bc638d427287eea2a70f6c7c35151862e453e27281bea29b01bc7c4514b9d661924829514987aa45ba884c1c72211451e3268db1228b09c419d433384d6416419c86410c961a5c352902e83d7193c19981ea9ca70cfc1ad92231ca544fe32f886693a327443008ad299274ad4649513d8bda17cc15e81ea9c170f8428a915e941711143eb414b9c2e382c2398e0b1b56384c6b2814b18ed281604780d69407280c5028a0a99a344f466d80ed19a144f606f80e11bdd) (ReplayFast.packedGroup 6 0x380a43cc29d1b8521ce86486e290df3b240ce486b9d924b82433c35d0d0d218609e912e863f0d4418f485fa00a485242cc255272e0962398c2e30e6101862988060802f005c8a3484f802e43a2423c0171e9520ce00b8a04904b005c6494821802e36ca40ac0171b61203e00b8e529017005c7564809802e400a3f7c01720d91fa600b8f3c8fc7005c78d4575802e15d2215c01708551f2e00b87e88f53005c8c1411b802e046a3d2c0171de908f600b823c8f07005c846475d802e41a20a3c017028d1cde00b8f668e67005c9a040cf802e033a398c0171ec11c5e00b92e88e27005c97a46fb802e48ba16cc01705b11b8e00b92b48db3005c95c46d5802e4ada366c0171285085600b82148407005c10146cb802e482a34ec0171399129600b84a48d0f005c74045c1802e47822cfc01724dd161e00b921e8a93005c9124525802e413a1efc01707bd144600b878289eb005c85744dd802e424a26dc0172365136600b902089a3005c81c44c7802e407a25fc0171cf112c600b8fa4893f005c7374499802e3db206bc01701ad104e00b849e806b005c01a43ed802e39121f5c75d22610ed6060902e870741040364373802e02ac83e8e8923d23bcc0ce436f86de097c16290f086bf15dc2e04333869614647d643298a66467218fc0ab052d0be68a185ec85ef00bc25f42618c8a0ed48858fd2843f18748f7421986860cca0fbc26b24060d5a0aec15d066222f20afc48b0a79057621b831f0be215dc7db4129802e36c4872803481a7142429886490c8614042f2806c818f193c060c0170dc501c6106902c80df185c684406d8a62422a035c35f0c3e1aca030d2110c760cfc94e40378c2e440a013ce5b20a50096021827b03aa025c78e82608047005c09c8b04802f030400b83190046005c8a7801702523d8c46e4023802e453c00b802310de1a1c2908017226e2222011c4e5002f005c10c84e6802f01c400b8219004e00dc1f38023004a057c09f40378182005c10c8023004a04fc189806f00d608342f08258804b01c410c815d004e005c01b823f004a34041f34025806e0094060815d0a320e0a01bc0370182057416e8fb9101500de06081cb10de01b40ae8389004a01c4069806b006e0f5c0fb4037818205740388219004e005c1f38519070d0096038815d01820b74037806b002e009432b8653042e00dc1c48712806f057406082dd004a01c4348863d0696031c979819f006e018484185f280c3031c0ae80c105ba01c4348834b033e00dc0358061043e04c4405421fa6762e22038c15d043e093411f859510e50186038806f00da01ac0308bb1173e2e1c5d78b551756022c23680e3007605640d28ecd05562e8a10fc21909ce087c06082a58a26416a10fcfeb002e0864011813f02ba030416e806f00d6009412c8217101e3ee41c781cb05f1086610c821f22be322210fc0c10626322210cc5170caa03040ae838307aa32240ae80c105ba005c06380ad01a601b4035813d254621bc0fbd0bb101e217c3c841d9873e0f020dfc39f1041057e060851120b505760ae806f00d63fac12b820910e5057641285fb1101051609e84f50c9a4bda0a1cd911b7a150c6dd413182ae054c5a94129818201bc03582dd109d042e285905e81a307bc68040c1901e219c08584df10c221ac34e81310fda1e8406080d102a63af2068c10b09be21840608867028621ac32f86cb0d3a042c09887ed0f421fac28980d100e201ac03084ad1d7a055409481450cae0d3c43c815d03b2461c39b88090d9a0fac62c91410d2d057634e885910d640ec09841458d9621ac337831a826319d4723865d11ad042e0a2885910de06f406381cf018221ac33780d309ce042c209886702ba12d4098414590b221bc0de80c7039e0304435866f0216219c72387f30f8a057426a81450a910576038806b202e31620a2c86b10de21640de81bf0cde042c4338e470fea1dcc0608145069e139c28b9215018e073c06880d300d6119c26a88150a6e13ec1b984cf18b610549778c5f1a15056e23383ee826314dc26a881481a30304435866f10b2031c037806b01a221bc0e781bd18aa0554681810b89ce04f40df40d1818221ac34e807100de034420d8eff0aa2042c0ab8d9502ba3662085c07100de01ac6318c6918ce135496888d681a3030406884df0a8221ac34e885900e201bc035810b02a606dc0ab8c630262135446b88bb11b21e940ad413180d601bc060810b02ae137c0a98c371c76457428981f718cd042e06080d10a26137c037813102ba057c0aa810b1a0636645e08e3b03ef154c34b410b8a82034c03780270aaa37846888175030e35fc66281a9021a00e47bf91250dbe110422287190216377a0f9c4e9087d057e037806b18aa1554633415d8182034428984df0a8221ac34e86cb00de01ac0d884d511ae22ec32e86750fda1e840ad8155025631545ae884722823aea0add0d10a521ee47838fc307de12c426341318a82034c038806f00d6009c6ed8c631b2a05542aa8d0f1bba05d40c381b11afa330408680391efe0aa489286df1bb2110438c810b9f3a10fa068c07100de01ac068810b08ce11a46318ddd02ae15546ca410b80e201bc0358c651bb6055c2398d970aaa3782068c07100de3bfc2a880d102ae36542398d9881a301c4037806b18ce11cc63140c190b2)) (q (ReplayFast.packedGroup 6 0xee616f88ba819b178c0a58b4b1fd20c340fd820b026603341dc864520e21ea42de8c659db203546a847a99caa17ca066c643019a1a249ab87a88773195c1dc864f1ee631fa5a5c14b0c9a191c325868907722d269ab8c7e967f03240658622819b03042f380cc899328c451e84c90f4e1dcc2fb8a3515223c845234b399672081404985e9090a0a5c148809f05ae035a515ca2b14e12ce659c89471fd12ce604983c512c92c5e58b8b3895f716ec7c6825a95732ae42fe85ff1355087666a8c6f1b6e37e46fd804304390fde1dc83f715ef0fe476c4add950242c45414ad595ee2bea51eca69122f28f41aa8a288da309743688258916314e42c28aff1c3917d604880cd819a17d2417c8b1105d244e2f98d470bd924463638c648abb158c2ae84f6921f2b744888912921b3d040a6490b967e2d22401c9171216243c401890c946f17144bb4949929217e42fb8ad48d8b28c46518a368d3b24a42fb89268b5b3f9c2fc85fd12d90d1e2fe85f714b10ca6175869d16422d2a189cd9d1b5e18a46d6414b82960d1c18990eb18ee1b142d6835d0dc6104c1944c77829644dc2738d53040a0d1c0a586bf041a31967e489649697192c1f0869c96870fe42ed88fe967f2d2c2e485cb16852cb67938b2895ff2bfc3864b1f917616ea575c3e112c927466268d50854b06c46c3414b854a0c4c0a58347061a191c86e89b18796139a2fac57d1a8639cc31143e1886a17ca18ac57d0be9052e189813d02960d1c32b84e70d860c541f0839292eb105c20a825a92c72bac2814953a1ea25924a4cadb0bfa2d124a3c20d12c912c620e841708c1052e8758d5304160b6c1718133096226c4060814d01ae354c1fb84391912090c1208123041a0c4c32b84e70d86481c876864507320ee4738840f0296438483f835312ce2bfc6f28963129217144a3494992ea254c40189488297354c12182410626195c870814a93630c4c6a98c8909ce082c0fd82db02660a149038d44935f31dc6d581571ac925964b285fb0bf217dc4d7496593a217f42ff89b0928f25c44a88803128d258e4b185c512c92bfe58f8b170b8a2bfc6324b178e462cb428e8b16963f2ce42e28b1e96731c8c59c49678e1a37944aa89791296200c4b34b33828e1e942f64b1d93a617ec2ff8b4495bf2b7c59f8b330a3a2c726a9cc890626438c32390dd09cd354613981d698d311fc85d4add8bf617fc4b64ac78182075a1f0c18b1a75084663481ff04220f824bdcedb23f5257e5608add0a4e2b1a4abc95712be149c4bd4d4f8a2a117a6a6d1771d4e036c66d4d4b9a96166c2ce8e0c9a97372c2cc8dd4844f22ec113900f0872035a0ebc1d70bdd351e15e82729a8b350c73181d70afa39ca6a1c5ef0be2024c0604315868e0c54361839a876316bc1d848218cae4184175882091ab096c73283928d8b1b1446a473f89aa3832386c73f0e192c0e32583b88e1b2c2c59e85270e191cfe581873f0e19350606a83689a7f38346ea859d1c3534f63348317241134e61ea810a8fdf08543f7803489db147427649a9935217ec557493f8bf224fa3f7c16b0fdd34de09a88089a6b17ec4c94d33950617ec4cc49bf937e17ec58a43c58bc20f12644d361191134b61a491089a5703b46bb4d1181b63cb2625c0eb1a211f7e07187de87974d841e541f7868607da2b9c573189532c60438cb09a5312dc7c54b7596ea17ba643c03d190d349e245934a969b0a8c5a64733811a1cca51fc03f147d10ae048842a992311146484d2581d24e52144c1a705111d3e074874e855306b41544d11834e4bfa687c483248515d69ac85748df7488c37d4203840631a2685c34323f9028e05191b69a07016c1f34b0589a2066202fc0a700bd23be1a788ee90ab082c02d831087bb176c9a88422828b072c28992a302224b8209bc855028a04dc17683dd160933fe347829096972d1c2e38b4a87bf067488f8832878b192c17682ef07be4912146c28d2101005600a877d078933ee5418cf98b8e2a2266bc47d08fe4452660c65f14d932a61ed8efc994f0a7c8e44ca38b8e263264ecaff163d326e8cc826f01ad324e32e8a80951b1f4c2e6498d931a2a32584c40707711c8e391851f1611322618983cb827a0d3c8af830d07ba0f2c34e4c7f98d2082c0fd83e098d30d3c7f4831102721a721f0c34f00461a7418643d387c20f4a633c60112253196594851d1625318e29980d698bf30fc7dd861d087d316e02a8059033d31662e18fd087a7145c2e18e0b0b2a04d41e949fb8c0227ea62ac5fb1215314e28986c51d1d314610781fd006916468508b0d0b21313606480d509512e2685d8e9909510f4e2e183d30ca621dc2c686490c862e22625c3d10b1914962ca83d10a49311e28e8b38885f10bc29e4ab99372180455c4c45803602b258fcb07163d310e63f80ad25c130e61dd8ad8986f1404348864e975744342114b9f9ac2055c6394b899016133a582c3cb00692816297843b0a01273609a884e939317ec4ea49438bf626e246fcb350bf6272246ecf891caa4c3246cc343252d235e32683e291ab073464d48cd82464bda1b9c51906e5005e63f8016918b0d44461c0ab0a32066a45fc6c503960ab245dc6190c36035a444c619223a1204807488785ae0b7c06b48819102221c222844319ad221e700844d19b1220666d8e0f0892) (ReplayFast.packedGroup 6 0xbbc1768647040a15dc2ed85b9168608cc01a80a50771017e1a780cd062e052c02f84df1221017e4b280cd062e195c02f81fb060207b41a78fc509ce144c2a0823f048a0acc2bb85db029611041d5891309421a5c2cf8425086e158c2a9900d03323944050845302c6193c45d86590bde097c5198363044e0c1c1818313151d0c0e33a87ed0ec21ec4192830b0606269c2ff8aa0861724c4813892e80bf0acc0f6857712ca0d3c18782ef05da14641d5921d061600d403f805e8567195c0a580cd062e07b41a7906104170acc0fd820b12ca445c3f784c90d8d0ec62bb85ef1caa16e2189c7430606255a183ce2118f238b4714804926510c0e189815918d5089e61e8d1d1a3e346c01f8fbc83db0334184830303da3f141d98023060e08cc1dc809f044d0c1e0668317060604e418481ed076604f427385131f8a04cc27b85530252008c1fc83b10bb616ec30d86190d0d07b64b280cd060e0c0c18485770bb60c5c0a586570a321a5c7e286c709421324011822503da3a1413683b307960f142068b1e879714640508e9308ba10dc8f143c58aee08940f6826d24b50ee61a6829886170bbc176864b069e4874489843706150ece2bb82251d2d0ec68308577040a45d41dc902e86532a1c2fb8a9086170d3c185805710dd0c5600e86d08623237c2ff85f713950c3620b86d0841b15fc10640cd869e033210eca2706aa28ea106c5f50181033610e8e75041a0334175907120c20c5210ec0cd21360c34838821d019a0c4463f90d9105d0c463368fe9041a41c432b8f4f22220f2c4b2430d8c964d1463f801f061a08141948946861b033484d864b268a0f1410e864b268a31fc00f82ef05da033428983b1019a0874325934518fe0c3426488ef02960c4409182ef12ca252400f93450766180c2f68d4308723904133885887670ecc3628ae712150c3610e864b268a31fc00f82ef05da0334289830d076304a421e852f1db10c36210864b043a4d1463f83b1019a13242e188ef0622048c177814b1292053400f934506c61504916830d0766180c2f68d4308723904133825309a20a1c26243b3a45a4a041868ae70fda1cf43d08ebd14d10ec6066864b268a0c561728c7e86170bbc1948ec9246d0b962648964843b08740a580cd05d644bc73a85db05ca0ec418592890b7608bc770854124da0c521d8c2e50bb60874175906118fe44bc066814b0cae0ec477086190c36134493683b3010222ea264c3c9086a12849b243b38a820c5619b817d09890c2e185900e85cb0874175906118fe4d7c83883b3043a41841758353066e0cd413780cd082644bc0be935f20e217a47368964843b052c066935f0bb6087463f90d910ee0d8c6ff885d146217f4448421d87f215e42ed821d20e23fa49af81fb05ca08bc2dd861b04e62baa186c67113a21fb2172c02d0bb6087483880cd05ca07242b08b1f1176108c72a83a906290b9610e830d027a15e42ed935f024641c47f4890d02960b9472a8aea898b31bc6cf8d5b25b23352182c9770bf62452172c3630b2e096c2dd8afb058a0adc2118fcb07760ea4264891f18de37e46fe8dfb1922335210ec21d1f8a31fa10ec3f9043a0c442ed80cd0296465c1158311232e08bc47f82c1005a0bbc0a683630b2e144c30c84d1160a30ec48f8ec9087a31bc6898df91bda37ec01d8f54843b0fe406685db11fe465c182821d046a40b426284170c7217a499f8964843b0c142ed825d02960bbc8cb813d019a23fc160802d0c3213440918597043a0b7c113421d858a40b40a6836305ca3e34079842307760ea4264891f043913261b184c91dd9131600f802d0cae0ca421a855b15c112ee0b7850f097610f4283418181aa0d9a066c0cd1cea083483082eb18fe41c40c083b3a2f225920c0c0cd20c20bac838912f1cea08340a5865707662cfc7c08337193606040be847f12a50ece1d985e30c0603348308c7f05d641c42be912f1dc2048c73a820b041a07ec43086570c3234f433483f90d1a20847a7864f222216f4255822f0846259422f84a3030e326c1a9853912ce13142fd89c11bca200a262c53912ce15ac262879f1c921a7c3318d348ad7256c6f28c5512950ece066912f05d6052c32b86c71f0206060c08336819b052c0668c7f2432146442a40cd819a45e4066856b06160ecc2f646398c9a2c0a2b5c0cd0afa17b4066857d0f522a5455389b1087a14e41d48c9522be007c018814b06c6053420e896520e2081485482e70246350c7208255050e15ac3758aff1c4a38b46e08dd70c4a22c491d456b946228f44c68a2b0ad612b433286391d791bae29c8e2f1c46389c70f8ce51c5635a40348475010a03847d98b170e1a06c437586070f8d26c61d4803308461b4410289b0954f178c3d44a958bb2474a4e8c7a1146228f42fe90d1154e2a541aa8ac8936315f401989d08f530ea48af84e6819b052c066830b0f52146490c8c7f074e0f2a3d4c7a918fe2156862882e8f5303341d9830b09122bda185c093075e31fa066c30b019a14640a586570d2e0f2c1e48b488797146495891e918fe0eb62be83ab96420f82185c0cd012610d463f40cd93623d8c59c83cb019a21541f3803307560eb4185820518ca081432b866922790c2e4d885e31ec60f2c59c80cd10aa0f9c1d683ab005a00cc32b830b0c8e105c368825d227a))))) (q (q (q (ReplayFast.packedGroup 6 0x10d485188d70df507b63d4834707aa43241a3805b039622c433b87ed0f62071c3d4851906960d642678d390956192425c886f1042116421283b103d90d66864834700b6072c45886770fda071c3d486550a320d2c09a813b030e1a5c06082ef1a9e43e423084250f4a07b42bd837f095610ba02dc7a900b61954629405b86960d1c3d484c726b622c41ac83ad00b6186c25b83cf086a0fda263c13b24c910be3d883b18bfe1c321d6c3470f520f541a58347075a22443d443ad8f5213341d6435f86be10241d843ad868e0eb43d4935b027604d401a860d0af622c421785191d92170499e84c68c1b0d1c1d687a926b604ec09a8035018219541a585190d2e22c4265837f8cde19b489e90bf086e350c0f686031c9617fc42a43598f524d6c45883470a320d4c1ac87030c1a15dc10a8e9106fe17bc3018e4f03d91c0e1ac835311621ea49ad83470a320d2c6a08ecb11b21f8c41486770fda1d5c3b081ed0ffa280c2ff8703137a268a46cc3d511210d663d4935b11620d1c28c834b0cde19b446c835911be49940cc902502d62b1a46fc655026a04ec06081d704e20cb41f680c691b319bc458866d0f524d6c32a83470a320d2c6a08fa911b2409495484cb0331236632a85ef0c92192c1f180c7026a4522448c51911220662458c4d30f510c5e3e58316912331248b7487f890e122435b42a590fe0a94691487f835206b46b1486b82222c323d4c34704161ea41a5851924fa21860e382dd21e2099c06b843109362b8242ec2dd21e11ea61a3820b015614643d4459f8b3e42da22fc41508363a2220fd1790bde09c401a421591760eaa08dc5190be609c43898e4126ca461412982550832107a02dc34b0c964a842bf857d0236085422f805b22e5107e20f845888bf15fc2be864b0a32428c08d85eb08bd216621b928a90ab26f44cb43ab8bde17b413783aa905f3acc0af9306905310dc75988bb1db120867be85f3122617b4136847f1176188a401d005021e493a3d4c34b164a472a381ce831e220c8a00bc16f0a1e005c828461b8e060852297cee1200a0662286c50d0a5e3b22306c4df085d02a61a1826b0152186c1f082f3101102a61a1826b22ea2afc1f080a90df60604306474383de1b1239ecabf0d8a02a42c3473384d647f2386c99721e62652381c2710df507de2fb85ff130d057621b835703ee19240ae442f886e0f542178f748c3709ac684861b23f91bae1748a348d8b40ac75f917480df13a42ab405f80de017a351c5fb130118e62e58cfa8af315e450c85f913f10b6e17182db1052035a1f5c12b07d50dce1a8837287c315f41f042ab81d61c0a094c505025105760ae9306801f0aac007461983422c02306c0f30e65182e32291a88beb434c2898a0501ad167e0fb88d9090a0b622bcc5fd200115ae161839685eb0bd48884505811e024c28245638bf22ad22aecafd0bf22af2297cc45028914360e585130696310a0a2c1cb0a26051443544c98bf625f2192c4c9064913de2fc8a5c898b13144fd8986899317ec2fc898e898b17e42fd897e894317e44fb447b86b60cfc35f8571242e45a41cb4439868609ac5ba43f9958a18044e243df8b8640b21e5cc3f20ae09cc06a911886830d044d085f9134d0f1604f91da8773430c14643b388fe11f435b43ab8862035a1a7cc7d246d0a3630f861d01ad015602a828c869b0d3455d860113750d362fd85f913550d0630085fb152d0c964cd860114b10c1e2418ee8840b10dc28688bd0a0a19243518eb2829729342fc8a64826f2bbc2fc8ab6819b04e44d985f913b5028e7af90ac80e31284642405f8c2e4c3c67e826706c1008e011913700bd008e02f8071069e04dc32b8f13019a052c28c834f243208140518022819b419c58e407180e2033409b9067060d0c5e24286b0862717cc2f6861f21590c1e89b894880e301c41028307062e04dc816894880e30c5c09b903700e20c1e18b81371292315c183430f84e63a3406a861f1b361ae2185c5ef0be215f421f4307862e04dc2f09036827318042fd8ada804702ac68c831f05ae09a409c8023086a0f248f441398a320f7c8b941378272017c32b834d253a19bc27381370273419c09c43038c3e1ada180c3010bf2319a180c9410bf6242217cc6a905f10bbe06083ab00690bb66a18091018211ec01a42e5917617ba113c5db0b7107ee54185c9150106e64dc85fb15e506de0db85f70bfe269a0dbc9a50bf62a8209cc20b1a65017e833805e826f08141a690c5026d017e066831700be04ce54785f71509017e194805f245a04e4099814b03f6052c5448a47036e171c54141b7837219cc3fa8773036d06e61aa8a34836f09d4727860b0c1a28d47908ae310fe220c49481b9036e3b3a0fdc1fb0b92181472785f7146107ee2fb8a808273033418b8b1d0266017c0a5813903da27245a34139844e07ec09c82b38b9233ea113d22d0ce61fac7248a3315ba082e2fb85ff133507ee2fb85ff0b8e275a099c0cd062e089c1a090610296195c099820a8273273c2fd8b408267089c175834120c2052c06683170cae0c2409c8133018207ec01182e50d8e445c4b2422785d6052c102826b22ea0b5c68541fb9d0a09c411191fc83db17fc2fb89dc80bf03340f6834f1f8a017c102830f03f6186c32385db11120c5c09b84e70a2615749b680d683f7) (q (ReplayFast.packedGroup 6 0x3ec6e780d9092611142218cbf1b9203cc5108dc4880703ec6e78dd108d227ec65f80ef01e603c46308dc514464e1c50c8dd31b9a100c4868dc8944731840318d9301f6373c23480d90f26000e0018ee31cfe40146bd400380c61e5c3c98f0d0512000c03b4a1981f6373c69593871baa374c2d1925493f703ec6e78dd108d2036404289fb1a9201940d887c7143127ee07d8dcf1ba211a406c80cb019203144fd8d9301ee4eb46308dc5007201e489286e9089a1e746e48a21a70e100c6e94a1b98c200e407d8dcf08d24c6a4fdc08501f6373c6e88469143627ec1444a1b81f6373c06c8a198f2628162498a03889a10046e449fb80c6020463049c180ca3522430c7751f2111c62f48dc281f703d407d8cbf18c227047e684711baa03fc6c980f5197e27e44fd8d0d080e21824fdc6e10dda4bea4fcc1a7034a37449b78dc690c3372c372872b138211c46ea80fb18c2018c07f8d9301ea32fc0808dc501b227e4430936f1eba371a4fcc6df010a34946e3936f1ba200444fbcee11a91273e2f48dcc938303ec07f89c888e303ec63080f5197e00e407f8d9301b211c44e0807688e3101c6e58475139e37440808dc5054603ec630806301ea32fc04280ff1b26036436f84710f8e06846bd49cf939e37240808dc501f6318403180f5197e03fc6c98477034e427c786901293df31844ebcd9313a327047e644718dc21bb436f89cf1b9204046e282a301f6318403180f5197e00e404280ff1b2603642388d250f8e371c0d18d49013211246e684fd02e634441988dc288e311d42388dcb1b9a128c88749cf87fe372c23a81011b8a0a8c07d8c6100c603d465f8039010a03fc6c980d9139e427c7868f37137341544dc8e7e939f03fc6c981a1034627366bd90051a91272e8b08d0c9393364c63089c19cfe26f60ac89b99dc23432474cb990d2d1e0e32886bb222d126605590f90ae610dc75990d70be21924325863d0c86099c45e84990f060a6210cc16f043115ce0b684bd1179117e1a882990522029422f45258ae6314429248c389ba211c6cd44998a322b8424c85008ebf1a341a8809f26464db21b7c8c302463a0c3aa87570ebe1dbc1b78fb491871464055835120fa06740da88e886470d5405588c30ede1d5c3b08e8323ba0c8a461cae31e4206d416288c31a32058c7ea45c18b822b824d8c65318a51cee071873a8e7f386439f8d6693573f1445d49a7858239040eb49a58a423d147d749a389fa450a4d0c3a10892320c9348098824319243258120931b133458641e78446079c8fe44d189a2286a009c66f071a0c6a003c4750b424f3c8938013000e2b341f847878c4a421c2cc93850f0e0e343e985d09313462c64c4987893e023464c49818c4a125202dca8f00b62a0a393c7270e3604340b3897789d214e222ec10108b90fb609d83ec92cf0d2c32986bf1cad258e74e8e828f8706f43e1495b83de40b233fc12b0cfe255e3ab87a105fa18dc8fc46a18a421a8219ec5870679254e034808b08da3c224a3c5c5078525060cf819b02224b2a47fc8ff193a2c4a498c1df0046085a468c35b0b3d216682c864b06ad153e2fc8a5a885f0d1421b8859260e18fc324854f085d200629084ad1f5e49e440088050f421f144688ebc925f07c401189ee922b1134733870a9223037c823490d88ca110c769490b81da3b3c7a4827508824aaa197c32f21210046382877f09aa11cc008916a921300fc03b932101c6365a17bc2f703c50d3e147834e91ff327459648ef967e073a46fc267052d2366743819e91af444421f48b188fe188a427c417109d22462458f6890d700bc00d821690c3372c2398dd090bf412c42ecf25052921561a88ef0905f418c75090d09053194435d8e5e904309242c947fd931217ec51147e387763f423d4c5210a8b151483a91d48f4b04ac579470da5363512277c4af09dd1c0e770885e8cdb15f40b580c11012029455f460d88624d922bdd00512c5142e1ec80a721f1134651185c51441131e28584b512c512de02c82168963350c2f984850e6d117e134837e879310d41e4936480fb3d0c03e43ad81560d4428c907d10d6066a105c519014e471a0f6c20b09be082c1d690d903da008c22f41ed8ac22b8421884d1110e07b222fc0ab06a2146483e819b02222c343de4459842e077c7d143ad8416137c1d6442f9cda17b42f980a1108d0cee0b5833a8417008c10543cf886a00d21d6c0230759082e1c6820b06a23f94337831b0a32205c7f683d50d8e47a4744843507ee117c1e7840710f90fde0fc8207139a20221e7c0ab0a320c7c134845f09621b421d8cf2b1efd0eae10283aa875b16042fb85ff03ee243c31a89ba87572164324882e840b14641a282051d2a2162102c16f04090e36011805a86ff143c73e812886e7128c762405b80b60dcc2e585fd14b10dce02d8877041602ac16e91cb21e2099c1ac83d523d20dcc21a8d3686b302ac8e58519069621845924215886211fc9b2405b868e1ea41ea805a823711fc2f6405b8236071c1a3851900b647a474492b108f21e9416c81ed84ce43c208dc3470f520f543d4834700b641f409a834b098e4d6c8f48435006a09a442e405b80b61ea432a83470a320d2c2c081ed222e34ec1c69343023619242be83e30c35046e32a85191a764d0c1c381c706960eac10a811b0bd2) (ReplayFast.packedGroup 6 0x31406580c909ea371426c8cbf01ee318407d8dcf080611146e683a90fce000c06480c504ea09fc13c8db51b86078402e858704e5100e7e686e10dda00e423841138196032426c8cbf01ee318407d8dcf1fb2032406584d9197e03dc63080c509ea3714001864b0c8e19345f28edd1a9205542aa8d0d2442044c201827504fe09e46da8dc303c2202c25d8272880703ec6e7844d0805162e001864b0c8e19340648be504ea09e42c545a98802372a2c5c1eb1b8514ae79f8c608833343401181131319040e07d844f1b9d000e07d8dcf01b2040c6e58003197e106407c8dc50a56372422680450842374c3188df70f2a1bb4238452b882e10660018cbf01f6373c0818dcb08ce032c06480c518c213e46c984f51b8a14ac20c87bb01f6373c23380d9073e3dfc01c86e10dd21de43ce83c30bee1252295c003197e03ec6e7844d1b92031406580c909f2364c27a897489f332fc63080390a561bbc27c45239af64b7c6e644f981f6373c227847181b202621f9c5fb0929000e07780f118c2364c4e48f3f01f6373c00181031b9603bc0788d9313920ac46e480f31b8a119c06c80cb0dbe1b9c374878b0ea21e741f984970a8210546e987f91b8e14f434c86af1baa352c30a43f38006040c07780f113920ac46e480f31b8a03ec2f38dce856303c46c980f31b8a03bc63080fb1b9e372c233806901b200fc80580770b2e1b7c3748f0d0eea1e7415886291baa3edc6e381a5054e3e444e78dc2856303ec6e780f11b2603cc6e2846700d2036478f84971b9a15042d28d7b010e068415d904708e1040e2058103197e03bc079825a82072f9406580030816374c2008dc901f6373c06c844d0206371407e80f918c20fcc2138dd5056249443548e62884f11ac4c042b19b9203ec6e7844d012a000c06c8be50b520ac46e684650926150430b924a87e7364c3cb87951e1a1bb44dc89ca856313e48858e692441040e00184011b9203ec6e7844d012a2f94065840b1ba60b14318840d18c2040c20c85550a6e0ac42358dcd1baa495427c85a8800703ec6e780cb0192374423480030a86364c07b84d901fa318465f8dc5022e372c1f9840b083303ec6e780d91ba63dfc318909487e7000c08b8dcb0192032c07d8dcf1ba2150c6c984d9140632fa08bc0c9019603ec6e78dd10a86364c26c8cbf01ee318401c80fd1b8a0fcc6e684190922045c6ea82a32392373c2268dc91b8a09d413f82791b6a370c02e858a88330fcc6e680c9019603ec6e785431b26136465f808501ee318403180fd1b8a11a420c82791b8617a46ea82a30c522d3477d85230c261e6a20cc0c9019603ec6e785431b26136465f80f718c2100e1d887d687e703ec6e785431b26032406584d9197e03dc6308469074603ec6e78445085228843c740039ba2100c6e58003197e10646c980f704c6286c6e6426381ee318401c83f301f6373c2349125022f03f46e280f718c2021403480fb1b9e11a406c844d0bd237246e1829d022e3c0c3a386f9222606b44e6411784f20a740348263211207446da875d144224440d681b11af6045c6a44419810a01a407d8dcf08d203640d3842705560a2478487930a56124c630844d01f237246e286310832374a213c3f301f6373c234860718c203e46e282a1053a371c6e186090f2e1e54783878d0bd237341d184451b42320c21384d51af613a46a4833102e5182607d8dcf01b2124c22289ce8c0f03ec6e7846901b214ac3cb844f092514ae03981b51e1a275a1f9c0fb1b9e11a406c83f31b9a0e8c22293c887e737545028dc501f2318407e8d9300d203ec6e789ef07e61ffc3cb8f0d13a10fce5028dc501fa364c0d380f918c203ec6e7846901b2032c3038609122a37241f987970f72124c295844109d244621f9cf071e1a0fcc7e689bd1a9127be6c9808501f6373c14486df13dd2816042806901f6373c23480d9054634ac3c987c71dc610160d889cc8007100c6e580691ba203ec6e780f301e237146c980031b9a022c2028dd5054618a415544059b9a03bc63080fb1b9e374450284051b912816234803f250510166e6808b01e2364c0798dc500d203ec6e784051b860a7415585e78c6210546e9440580ae37340788d9301e637140778c6101f6373c20285e70516162e2c589308bcf31849c88db4880b0e8c045806901f6373c2348be50dbe1dfc6928f4d07de371c2cb84d5167e352435585e71db9000e0788d93034e03cc6e2806901f6373c23480d900064e1c6958dd31baa17a46e19047140a3c1c2024a05873e1eee20a8dc8880b03ec6e780f31b8a34ac6ea846901b2124c22080f11b26069c0778c6101960fbc3ed84d50b2e35242f48b3f1b861a647cf87bb0a5613a421f80310299000e0788d9301de318403480fb1b9e11a406c87931432000a201cdd1080610146e68a05197e28660798a18940b374420184051b9a281463080f914333714151829d08e311c46ea4a05880a373405e80fb1b9e11a406c8a191b8a03f46c98a051a1a05647878fcc943328643cb8a219e1a3dfa502c0fb1b9e11a406c89b90dd21e7450249b980e626e47e6440581f6373c2348a210f2e1e5478686ed080a371407980fd01f232fc6c98c61088a45847e68d0d13733f7c73f440581f6373c4dc8cbf1f6637247bf840518c126e607780f118c2364c4dc93bc9443))) (q (q (ReplayFast.packedGroup 6 0x1b7c370839f0efe1bb484380991baa1104634418f883a31820c6c0431b26061c68681e901f703ec014c0290086364c0c38d0d03d200a40218d93031a063c5f28f950002010c6c981cf0052010c6c9818f03d62f942108387035b374c6c9836b1b96119c0348dc501da18c40d68dd51a9616ec9d887530faa173467c85d0835b37140bb8d7b010e06340c781870b8618c40d683811b8e06ac150890a835b09546e280ed1a1a35ec0848be507260d3c8c584411ba206b408b41eb881a00a40218d9303d2061c68641e998c205540f0c1511a91065e26d825a8137105c6e440298052372404d81511a92010c6c98be5082e31840aa8d0d032e3fec74341978136010c6c9838f02a235245f280291b92105c63081551a1a41fc15a837d21560d9c9428e8682cb0adc2428fce829f008c081c10f131902f607089210131026e01489751b9100a665f844d008a0eec246809b020602f40a780931b9a116c1d083c1004613040148019108a04fc0958d0c829f318422680e10086364c08c85b50dc21ba4376879d07e61f5a05ec09b18c232fc3be80bc8207026c6308dc5197e288422686ef0f1e1e5c3eb8efb04f237546e185e92752373204dc4211ba6040c65f82411b6a113404d877b22fa0e7c158409b889a011407086ef0506026a08cc46b08d2375436a8dd08207374c65f844d077603846e28631023235ec0a781030929053e246846708ca11a46e58dcd1ba20ebc9b389a2823318c443b844d01c2000408192911df612546e68dd508c611a439b8dd11b8e1f2c15e81651b85040e3ca86ed1f65010e0218c6102a235240a98d0d081a105c027841d1b9637246e7839f08ce108401180eb1ba6044c6bd810d029e32fc22680f11f66040c30c81190a861bd429d8dc50f3a4a420a7c1511a92054c686804318c2013c20b8dc9083a373c2068dcb073e008c07581131af60434043842108ce068c0328015022e04660218c61082e372420e8dcf081a372c1cf80eb0842374c23382411b6a45f43bd87970c56125200acdd30002110405682750232090485980151b6a370c1de83bf03aa07d208ccdd31b8a0954318890b051621e200ac241216636d46e1804b0b0a075400a4117810e374c6e282550c62242c24a82a1053a1e546e38dc30e36077c1458f991d19044e088813f02fa130465f8103889a37d207dc41d1b9d03be6e58dd51a96421c31291f4818b008c09f40bd8dd23dfa021c073036a2722001cf0d1e7d000600080ef197d00060628dd10006364c07d8dcf0a8611a406c80850206124c3ca87930f321bb43958c4b013200040218039051236d463082411b8a0b1c04e4003818a374400180cb0192136407e8cbf1b8a044c68681170e3a02f413a82790b16370c6bd81ad03d209cc0848f98817b045c37780c90196136465f80f718c200e405e80fb1b9e03647fe8a0b013637246e684412231045e0898d0d0192032c26c8cbf01ee31840018f0d1f9a055415d4113818a37440ba8d7b035a000c08981e10192032c26c8cbf010a03dc630803901fa371407d8dcf018a37442348f7f1a9a1b8415082a3053a1bb46e38dd51b860cb413985e904ea282c6e641138192032c26c8cbf010a03dc630803901fa371407d8dcf018a37442348db51efe353413f86e105460a743768dd51b86282c4e740bd89d2031400180ef197e065c6c980f718c202f408b8dcb022604646a481eb25ca053c6bd41eb94421c720a7c0fd1b8a03dc630858b02ea1f9c0aa8d0c823304640a74113818a37440d68404817b065c6c980f701de32fc0628dd1022602f44fd8a1b1b96098c6e6411381b203ec6e780c51ba211a40778cbf032e364c07b8c6103d603c46e480030a52044c15d41eb94421ee20cbc0ef197e03ec6e780c51ba211a400180d90a86069c7e08d4901e2372408985290f721c248048418822703146e884d50b5103c6226926b1f6503be0018fc101f6373c0628dd101e2364c2a180ef01b2352473f8d2f0e523c3429540c5832e37240628d9301f6373c0f58d7b022603e40778dc5197e01142268fb31d8a1bd43ce8efb1baa26246e3839106da0a8444f873508ce0ac62068dca822707ac6bd81971b92000c0628d93080603ec06c8c610226242436f86e50e321cac0e18541244213a47e08167021a35220f5c1971b92000c0628d930806192c323864d01f6373c06c80c917ca0b44630811300c624247ec8f0d197e03cc158809f014237140f5910f1b863734232904685a3065c6e48003018a364c201864b0c8e03ec6e780d917ca03e40778dc5197e01142268fb30b161bc437986f50e561d443ce8efb1baa26246e3836d05420714168848f1dba270436b4197832e11c620b8c608807068c15dcfc11a91065e0628d93080635240d180730226018c00180fb1b9e03642008dcb08ce13e40798dc51e7e3c348238dc303d2065c04580871b9a35ec08e823c832f000c03980c51b2610046e584f901e6371403184031a92068c07d8dcf08ce03640898f3f1e1a411c6e181e90c9a11c46e382bb1baa349c08e817d032d11c603980c51b2610046e584f901e6371407d8dcf08ce044c0318d250dbe14aa201cfc10005044e06280030c96191c5f28edd1cfd0316001864b0c8e032c5f280f718c2044c6e480c51dba35240aa87690aaa343426684e7082a38d2062c1131b92) (ReplayFast.packedGroup 6 0x119c101802900ae372400a8c6126421b7c3828f0d01ce018c000916b1ba215542d287cb1af60a6c04381a91e1100560a78cbf00ae37240498001081a10846e58dd300d20e7c233801503ea080c1f88d4b090a1cdc0268dc70e0a05946e280ed02ee35ec0d5811682cb024c014800102ca1b546a4916b1ba101361cf80031a1a01243bb879322fa0f0c6da85c5048237dc0768dc4802b053c65f804d081a372c23380571b920e7c0348421000634340bb8d7b010e042400a81a903c107a620e8040829f000c02b8d0d008210746308dc9009200a40c68441029d04be8b584d50e1e1e247e1405780ae32fc207804080af0ea40018d0d0052114c02b841718c200ec2078dcf01ce01dc3708ed704020f9c26081e9025d080620a800108a64304100823d04c6446c287825884c7098c20a840f1b9e105c2008dcb18c2039c07787d908ce374c24184851ba239f46ea8d4b0b761894391860e84b3105400084532182080411e80290006343420b8c610076103c6e780e700ee1b7c88d8e7d02da084c12c4263882a103c6e784170802372c63080e701de1e5c2338dd300ae000422990c1075215042899301270e40d46e286bd2166175212cc3511af6000c0008be50ff61a5c3e582671b8609946e386a707020d8a110c5590951064624383af012600047df857701ae14dc29f82e509ba1882020c22118c2373c0018d0d008200a40c84221882e373c6e480291fb231840018d0d00820ac47d986ef0ef611340e0839f1079080e0018d0d03d3041c08489cc8383119c22680bc8323113c0c6417fa0460f2a0a7cc61005200046e48fd91b9e11e4062c5610951026e0c780e301361b943958479000212a401485410aa2070c0d38dd08137000c82a8d0c80eb03a47ae4053a6423d0c4864043890e495427e840b1f1214fa001c0430a8200a404d8cbf00a6061c0be8d931af6021c0d080031b9203146e780eb03861ca4786932118c2103403a8dcb08423524034839f08ce043410140c5813632fc0c882588007026c65f819100860884238809b197e061c6c9817d1af6068402185410052373c07581c300061ca204dc0430a8207046e4809b18c207a46c9814f1b9e036c0148fcd018a1b946e8872b0db5053e0a78d7b02fe0966021822197ca156a0a7c1e91b26026c63080430a8200a40a7873883d3026c0ba8d7b13ee076463080290dbe3f320ecc0290e0a3b9a04dc09b0383070407080db031e373a0e0c0430a823b846a481c1083a10346e78dcb08ce03c20e0c541005231847ec8dcf0ac2364c697814f8e5204567868fcc80eb137c0274043805201d408a8dc90086053c2208451197e01140c9c18f031b3f3406d8fd6829f01d40c68043822a3724021814f009e318401f8dcd0052064c65f8fcd01b611247eb4193829e043c02180232499053e6a48dcd022a372403a8029083a101c6308dcb08da411403a84071b9613546e8807508fa101c6e5846d022a372420e8c61007e0e84000814f0dbe1dd430884a8829f3184014807a822b103c03a41138916035a062c0eb005200e47e686e10dca1bb43958099214a1ce4220852280fb03ac014807c809f043c02780c481df31840148f5880eb373c0218029000207646c980eb029e372403a8c61081a013c2108dcb1ba6008c1cf88772596044c08a810f1af634846a481931ba208840e0836b09ce19bc71a80ef0a72127c1cc81e884431c9c71a84e6840703ac0148d2f01e21cb465f879d002a124a0c9c0eb0a8600443928d2e80eb00a40a78dc926421ba43ce86e50e561b7c38c870500e6364c075804302463f6465f819102fa064c6bd80870342070c77084e71a920524972807512963c7c2e9414f9b26080c0a78d48840710046e5841718c21054075804300521f7c26a84e71ba238d47cd853909d2068c014871f0e564b941108d7b06d605bc75c81e9923e371a0eccdcf03b2372420b8401082a374c43b8dcf18c2039c6e58029030e05d465f8d7b00723f3436f86e10e321bb404c90a5088237341d4910d0406263408181051a9206a4008816725ba37420ecc1d918c210342108dcb1ba60e7c2338187197e01142268fb3017a07d4377870b0ef6251a0ecc029030e3f6465f407581d600a45f28c6100c600fc99080750dbe1b941b5872b0386123c3e3829b059237147e58e6104b1010e0218dcf098200a426684cb1b92138c0f4844103b2318420684211b96374c1e981f503d61c2a0fac39f0f023c1c3bc879722fa36d41208dc501da18c46fb41eb83d62be44b741eb8b8e28da0ecc02917ca039c01f93210dc21ba43bc879d03b20f041e38dcb073a0e842058dcd1ba6024c92a84270b0a37546da8ff10b5e202a0f4c0431b9e07a4014892283d313342258dc8808713346e481eb1b9a0e8402184c10052107420d84e318c2374c6438db503d23f446e98dcd1f122b4412d844900aa32fa0f4c1e91fea3dd20f5c043031b00040c641e9805214e44a68dd0831b11e425440fb88fa12a2021c4410086364c260841d099a31846e480e3007e00a420380771b961b843bc81d88087145422084c100520f546e492b11dc2352420e841b080e31846e98dcb007e07643bb877d0efe004437493631ba24ef46ea86d51b8900a60218d930052373c2b0818d197e03ec630803901b6103c6e4841b080e3dfc6e9825b1b96)) (q (ReplayFast.packedGroup 6 0x17dc54f4061969e0d54559405789ca01b403092b31072015c160841280af0184959841b0046015c18d806d00c24acc0698839028e03c468280d681e3187c03640d38a62142423c847f070501b6298805701a61af403686b70c8a47ac84285ee80c70384078406180c2072429886bd0d6e20e414640618392015c41c853100c21cdc161848523560d82030c06d0c8a47ac0bc86bd119601b202bc8390a621af403080570db2073418180d680af4acc29886bd00c622fc8c886b7056e040402b406380c24acc08c84a710e5018608c853100c21af406a80cb03964acc24e83b308fe018a08cc5311072467408c835d0825046635e88bf07660b6208bc28d076904562f08574816302c44ce40d181a2429a084c5f9124503be0778109123103be997891b088203ba084c5f9123903ee87c84b5021605f445e40ef9a2a2462075cd4b2139031636590a281671a5c3208334816324bc542409b86fa313a03ec8bb1a1101de2a58ea12261018e88a850d00af19142fa405380a617dc01189e880a717dc493863514c1007e019801f042d011e50b84d08087029414a404195da04dc0208f01136d01062fd8aee8053143c10c400380063eac69f401581920adc7ab40018006318400080151b9a00a420384011b9e01f46e44003881a00060a880151b9a372c1d1846d0086364c0008d490082000c26a8dd10aaa073c023808d083a10846e78dd3035a1e1c36a8dd4808f07a465f400380a600546e68dcb074611b402b80151b9a372c6a4805300c60e8c23683f50082000c686810700d2010c6c9808b005200045f2916b02924c946e88d7b1b8e023c24f8d4b1ba609246da804708521e3c36781d103aa370c842908306fa0ddc1c08f2f0531018e00a8dcd074611b48ab40419a92372c00a8dcd000634340148c61007601040318da080af0e2c3834041813631840298d491b9613546e880031a1a00ec00a8dcd1b960e8c236802900ae373c073804100ed015e6e580431b2600546e680291cd6015c274845718ba32fc08a878e8137000c6868c610076014c6a48107002a37346e5846d0086364c0148dc9025e374404d8dcf1cd613a462e8fc70f1d026e00a8dcd005201f699088610dbd015e0218d930aaa000407d4053800634346a48107002a37346e5846d0086364c01480010882014c6e780571b9204bc6e8847d0441018e3c287891cee1ba405891fa80af3524029840f1b9d014e00a8dcd0086364c2228443197e37240bb8d7b00a6039c238405380063434014841718c200ec03b81d90dbd010e02180571b9e150c00a8dcd0052018c6e5807d1b92014c2068c6080c7018c03e8dc880c700546e683a30086015c6e7854301d611bc22184930f2e018c783815a80fb015c0218dcf0a8603ac0d38029082e03bc39481c280af010c0d380151b9a000c6868029081e37240248057083a101c6308dcb01c601dc786895280af015c0c74063808613540f040578166000c686840f1b92012400a8dcd008611bc01480770dbe101c6e5900b0022352420d80571ba6371443b81471a95015e00082a1053a0a8c6e38dc31baa02447bd404380863742026c7f91a4a1d22021c043002a37340268dcb074611b403480031a1a00a4000840f082e10546e78c611ba603ac01d807710ee03bc36f877f07e2352c24f8dc7034a0a9c4238dc2808700546e6804d1b9611b4034808b005200046e4804308fa107420d8c611ba6038c8058f3510ee352c36f89f9022e1f1a021cdc9002a37340268dcb074611b40148dcf0886015c210804280af37246e58dd3084600546e68dcf0886000c686804908da018c02b8db50b0a448a031c44300920e8c3cb877b0b060f0a02bc0151b9a4a441208dc4809b00546e68029080237241d084071b9e1194221840d008731849908041a2e21b7a00ac043197e00546c980031a1a010402b8dc9009200a404d84410325010e02684511b9e00546c980431ba2150c23480631b9603ac2208493081a01f4630404380c6372c00a8d9300063434021840d1af6318464b84e90321018e0018d0d002a364c0628d7b0342021c031804d08a2373c22080571b92024c0008109022f0a6c06b410988ce0e7c03480eb00921f1c7a4877710790316062804d08aa2f940c186970aa61692062c04d08a2373c00a80c51b25018e02684511b9e00546c980eb0052018a026c0151b2600a40268dcf01d60424031c48300c5042608b80151b26000c68681091b96155c88784e9081a35ec64b8c608213045c5f2810918c24aac1a881190aa6153434b4119821231849558117002a000c2d287fb0a1e14da084c04d1b9e119c02b8dc9073e01a408b851b002a364c07580031a1a012421280292642402c36f877f0e323e3c33281190a8216946bd80870212068409681671ef21b2471e84b305d215b43f24119805201346e7846700d2045c00a8d930126000406b829b023235ec27e89a30a7e00c400f83b7051a3b2481780ac8233021c0d0873a822f00546c9804d1b9e0316075802900c737440d385430386015c6e480290e523c349908c6105621c940148dd100220782026c0150136364a00ac001029e32fc00a847908a2031200ac0290126373c00a804d1b96120420581511a92015c6e48c6126423c346e78c6101ce018c00081971b8e06bc12d81190a220a9c6e1404d83c2) (ReplayFast.packedGroup 6 0x131c1f1816d006a07ec16288d9024604f4094812f112e17dc44a412f8506034c42086a1109104a644e828310a502ee01180af03d60d44041808b010a022421b90f9093243546658713075902be1a88651015e1aec89d40af83d6021c0428089017602bc656904b195e04a42fc82ba825324041aa889681770a6c45240af82da04bc28781eb010604a492580af0c9215f48d485eb016d02be094924b0196143c0b6812f03d6020c05791a9087a02dc13480bb02ea0b7c10c40bb887a020c28786511cba20243af40b786a20a5c14a81d911b102be1a881eb10be143c045808509fe338467885ed1db2057c3818597015e02ec05b80b90116021465284d519d216cc2068cc3203a30d20afc8a311c20d54449412983d6020c0458085011204a432484fb09fe332c67887e90bda099c67489ab116233bc80281cf194a32e426a8f38825305b4097850f03d60d442bd81cf033e065c10890a118b607fc094815f05d90846041808b010a237c06b8ff90876329465c8c3502ae16b20ecd0a106120842097c50f03d60d4404184b5050e131c0b68289235210f421d812f039e495c0ec412f896a0a248d486510a1e39741a884c702da032409792f711b21d7c0fd875c825f12d48d4843d0a1e0d44328813b025204bc134829703ae19a440541d986a2073c06b819f02760764097929a85130d44263816d0a1e492c29e848b039e435c0cf813b05d90a1e328916483d70d4432882870d7644ec0f582870d76008c05582891fda0ac415385fd11550a9e043808b054e409a158c5fd114d0a9e15385fd10850a9e3db8767064e17f4447428983d60a1c35d8023010e022c7fc889511c6212c19387651fda1ed481388c08443088482c428781560a1c44182a703d60ac4043808b011217e415988a083d70d440f5809f014a0a22158c5f911590a26041905904d6192c17984b106710a1e0f582890a1e0ac41438901114a021c0448029112e41743b388071a62236a143c0ab010e0224014829b050e0af46c0904b1b110af60438089092222e4447905d0ece201c69888a8850f02ac1438491057722e41aa888e850f0d443288087011602246c58d81050e17a489d8d831b1e189c6c286831b190ac67be929e853717e4450428981560ac20f5c2890d7607ac14d816d013e029409785ed0be609a4423837e85370a2435d80ab010e022c044829b05620aec2fc88a111720ace44782b311550aee043808b01122294480889711ca0ace640905c856322b42fc88ec853707ac14486bb014a05ac097835683d70a2435d81eb0516175414d42a7920217e445c429b815621d40fac5fd0bee22ca0f5c2890d7602ac041829b00fa07ac565407d813e0294055802902d609ac8ba807d03ea04bc38641eb81060a2414d86bb22f63df40bb80a50156022415882a719fe07ac1bf8557087e078406a84850aee178c43d82291bc62bfc63d85431bd50ac6018843d1d9107ae04f80ab03d6435c21d89ab1cc50a9e0bb8185014a0d443288269050e17ac01a8e51023a193c33c86690cfa423a14dc68120590a260c286511cb90926960824884e7331467b85a119d50926011824884cb20dc2fd88f28493138484d834510c60994124882284cb09940958283105617ec44b4265901a17ec40e426384ca139413289b104c509961328289103e21c4132828911ce020c043808b010a0224011885104e6232414d81b509a6240c278851f0f6e1ed43b38805064e226447e85f90bf6475445a883b10f602ac684826b0b3e3264666429b84ca0a24473802310a209cc464887104ca0a24473829b09a6240a14dc087011613c43d887c120c50a26011886d0512138c4314289907e022c04390270f6e1d9c3d987a30d86194491e83271022445c40985f910390a0e3b1832684e704ac82642658ee2096612c826391ea17dc47e425991fa096478085f91169096641d85fb11f909262fd884c847b07b41a3422185e6045a10cc3510a1e117c62d837e841b07b44b24203972e2e3c3148b9a8403181440041d9827604d40be81d903f73ccc14c41f5806607ae2bf826903c107a604983ce83c317bc80d85f283b33f9401a41d58d7e0b8c7d041cd97221a5a0e1c6cb066d07062fc85fd1505049e2fc8a4e80d3049454580690b8a2a12034c1ad0246008c023812b00d204940e18b1903822cec093810b165e1f84212894923d22c720e0c1c11291049e1ea8948824b18e40fd4069835a008c023812b0386049c092812302a607340da8151004606b40ec82b302a2145c0d6887710f6075461d8d5d00fe103420e884f1abe35840e88069073e119c7c941d5804607520ecc1b5082e30ec0eac01303f507360da8b1d20fa25220e1cad5262a2bd20e0c4df15aa2bd40f685c915e106b60f5897312d6172c54541a98bee29ea0d3c999071a26720cbc0231281064e0b583e1222e030437d86a50bdd0646011831a831f063c49981911e02241c2fd8934832324b42fc8934831f17dc49a418d8072063203ac1a500e903169aa80c480870d4402140e181c242920c1c351078905960d492e482b710bc1d5414f8c860be209bc0d519ad04be2bb820c825b01140e041198cce43f2080c3430e65034e509810109423c0406941018bee2842069c0d3130503c61dd8eee81a717ec509406d80da2a742b88d01241e08241eb834080db)))) (q (q (q (ReplayFast.packedGroup 6 0xa6e0058f368527002c155428980163a9a143c00b1f610a1600590b88507002c85a427b80163d22139c00b0e01030e00580c284cb002c37f426380163b3a12cc48b1f0909261a8851300ae4a748e782150c7a1ac42f785331185088e8188e9a83fb060429e4185830a03460fe80d1165e139433390fd16461aec3338023141a2ac42718ae90cfe257210dc039194d03460688ac50ed61804680820913890346124821b0046283454d8eb107ae2cac62c865d01a1086e111821b1e02086c124c1ed164d088e10f8d150437086c1fc421f938a17fc593421b84261daa0fec1fd18ae084210ac0c901961a1a108c5f714e507f62fd899482ff07f42f085711f0e0c4c837817e83ff3b0451641f58bf6270a0ecc7e312b646f20cfc5f914a106160c287f118ae2ca20c2cb310bf6271a0b9c12b12ad05b60b6847708d238ca0b6ce3108d638da0afc15f04f609fc5f8415f97a609e45ea415d8d161a4c1cb8f9682b7323c1848fa6825f1b0c839812f02ba0b740ad90db0525056e87686431fee0b74361902902a205740ad90ef1c6a1944117841d09ca10340008cd11cf64be4287817b191614e457f8463054a37c49778e0882bb1b0c0ae415b825e051c87786c306d6105c702902905ba057466e804502b505763288f2e82b737cc13a8cdd02b639940f2822f0525056e000829f1df1051e3619072825f43bc361834905ba2a4c46a822304b504a656085f91631042e3ad82fe8177385c2ce8e08815f11f406b408b86b61adc0a39042810f0d6c1a586bf02bd020e998896f0b623c0418240298bf627b2005c0290fda067c00540298046021c0b68083001604a41b580290cea1ec43198184810f021c41385fb0bfe23ca043c0830eae002c68081ef0046209c2fd8e431099020e011883f025e02bc3d88757010e022c0ad815d03b2020c0f782ff05f6048c31b810b0176180427988aa8177021c0458172810707640ae815b015e1ec43ab8d010a2e3ad404181f50175020e1a28083021605bc25d813b026a161c8a2803483b305740ad81d9015d07d62ff85fd105907660fa83db03b107d62ff882683b320dc30088ae82bb02bc1ea80af0eae05740f782ff024634a417d8637010614540ad84cf021612e462881d883d710c410a85ec83b31ec4043808b017617fc0b9c4f310690576680800b03da21d20adc1290fea1dcc3ab808304d6056c1f0873d025207bc17f82fb02460b9c815835306e206d483e415b82520dac0148129015e1fd43b9875702b607bc362864d05ce192c17e84391199056e3ab82130f620bec31b81f50177021c04584f311c502be0f580bb015e229c0ad8f011181056e05781eb02ba229a057c1eb017602bc04580870f62409c3b0812906d6056c4558029111e0c9c011884282b7022c04387b1204e056c471815d83da002a0adc7610016057401181ed02e502be05d87611e02008c2c08843064e02ba05dc15b1a02076405d85fb116607f4107808b010e1ec481385710106239421b88152516244a0ecc8310bf6231a0adc26503b209942ff80bb905a02ec04580870f62409c41a8761064e056c41541eb8bfa07ac300882683d71d84011883f064e21d4109885683b317fc4184129801604a40cfc6750016197c4344185810e022c279886c825304a44414173a35e212a094c12910b505b6097883e82bf23441359309030a02ca094c00b071a21d4094802302be3c042fc884282bf04a43f68213025f1d841938856825317ec41340bb8046208a057c88f042622ba005c25904c6092400580af104d02e60958040815f17ec4414089a4aa03aa042c45120c9002e328808b010a02240f580af017604a40b68ccb1962002c8dc91ef1d920cbc08f92128017067c0f5816d010a022c0448ccb0176002c6708e4d09b9002e045816d010a07ac0058cf5015e02ec094812f19e1002e0f58085011605b405d8cb1202a33840cf80af02e632940948cf102be1354674840119ce02e4005856f11fd02e6042808b01123b44665400b810a022c0448ccb001602e42cb85b30b46330c6798585043632f477282850dbe334c809840d1869067e05780bb03d605b4094808301aa087c2e08085011603546588173194a33c41b28ce1033e12241418ce8833f022c0428cf119ea415c34d88fb0bfa22e20b6c129017602bc0f58651010a076406a8a0f090a12041b2821103fe05cc848917f0bd6193c334816d10f639040cf827283b304a405d80af03d619440ec8f6504220a1c333882923720cbc46b4287810a02240419015198e0a1c44390f0850f02240428f6502e6327c666855719920a0e26a815e842307ac09480bb06a247bc42e808503d60224667812923de333405d80af025e331a0ecc129017602bc0f580850bd247bc108866906c621ec92a8e4103fe09cc0b981d8842304a405d80af0bd247bc328904b03fe42448bf8fdc83ff04a48f781eb010e02146598cb5195e1a6c44541d982da067e0af8085025e33b426a8caa82db02146718cdf1942135446988e10a3e233a097c69b02be23c428e88ea825302bc05d81eb0252120c29b41299ce2194465890910e42193c29b80850116122c243857719ea33a443d90070b32330c679823b19b102ee0f580bb010609ac636866d1ec902ee0418887216d02be014850f03d60d4404180af10523c0405d8433096a) (ReplayFast.packedGroup 6 0x456a02bc02d2186021c2b986cc805b00b4028cc57047a0222016c02d047a34ca016c5710ca6008c016801f00a2170c1ef8c59215a4b3c8378c5e80a319dc3f687570f4217847e8902d0776015c8b6805080af008c0f781ff0d4627b2016c01f0046187c02b805f005a022c61f402d8046187c02b805f003e00b4045c26d061d00b611e80230c3e015c02f930d0bde15a40168125047a324c33981f7036e1fac96484af0091017e06a90d704ce43dc18590f11d120c7c02e918e80af187c0138c4d00ae099c7854057891a007c1af81fb004e0c4411e8c930046007c33a8e8b0fda146c0fb81b70eae1d8435c8ec105d20d4c4cc827d0641012602489bb0bfe2bca024c5f71285009e011804906a2015c02f86bd0a26397401385410cde06440a88c131752022c5e28415181210845b1803f0abd022e35e85131cba18f40e4828d205e092202fc6bd0a26009c02f90350249015e289927c8093022c02b80a30092299406180d102fe441c07881da81a3083454140c38b862374092805702fe0f7a024c04900a617e42fd85710186170c837898e8187014c2b886530186008c0518057003e19c43f687a122da0eec0ed831305ee0bd4187923303c1030e32f8d348147028c058c0b1004607dc31a890e816306e40f68ab88147194c942408b80ae0342016c1f5043d007e00f817b005a007c0f6808980a62a0a00fc01f0d7a18ec01b8324810f34041048324805b021c6808667005a021c10480cc810f199c099405194ca01262fd8990806f144c72e401f806e08f400f8a61003e05ec0a5401f806e08f40248051003e17e452a40498cb200dc02886750fda1ec43d0801f047a021c8b690d10776012462c81270bf2294c71f84d708da448a043c03700a2007c04385f90046190c4fa919f0bf60eec8e1897e810f007c01b8d0103de014406886590cea1fb43ab85f90d5a0b1a028c06b00a212b4537406b804627b2028c051006e08f45414051806e08f400f80510cb219d43f687a109860eec6808c5903de034485386ad1469014632c802300a234044f681ef0cea1fb43ab8ec1146a084c1924051895e196433a87ed0f421ec42618b3516222b4c2238e3e803f00dc11e865900a2007c257817b0cea1fb43f987a10f621f1426183bb166a13b4588401f803e29d2028c03702f6014a01bc037003e199c4a480510cce190c0668415237d014633386432386033201bc667005a04a401686671492299c53e8a7714b6147401b84c30f421f048d18a8e806f0eec1de8f87150900b60168667151d00b62fb86670c8648cc542401f8c86191475986a920a500662f091be8007000c33586bf0c2e1acc1bd8377038e19ac35f8617224200dc18388248007000c18c80270a9e2a3a001c019003e178c001401f804e252200cc5e1000738d40018571237e40b400c82411c7205fc8a9805709cd006671a8027000648047ed8a8b04b60b8c1dc808920ad000e0138e3515161afc00c834905ba431c814835d152603dc371828d21ae08a40019255011500660138e3500460dac01680191c7237cc00f806b04b64aac0288cdd042e24c406f81d11bd2439c3a0406b83ba39548d890e713a5007e6f9825d04aa36fc9558e5519ba3d4c6f44019805a38d40138019016236fa00cc023003e08ac035802b0032085a035c37d05c6009c71a8a8b0d7e030c14680ea805b38d40168027150900b671a80270bfe2762006d1b1096e0032013c08718ae021c2b89233005a021c32980270d7e008c680806b0ae20c4c13082f503c60c3c62f406b810e00b435f835b26864844359806b08f6071c089402d810e028c01680310d99028e051808704323404013822318be021c10c8d01004e1afc85681df1a8e0d7409b42238d7e0cfc1ad922a8147072c051421992ce021a10ac5fb120907ee0bf8d0083ab20847e8417b8c8648ca051c17b010e259c680834b0c86009c35f83130146317c61f91010d56090c8e6417b810e1afc329834b0d2e191c56b817b08f5053e66081fb0ce904de0a786b6810f021c33786bf074a139a045c48727a9021e1a580270d7e434c0e580870116467429982d92086219c1cb408b810e072c86980270d7e1544045821503aa1ad409b871683ab1afc28981458696473a043c9650396009c35f8087028a1adc2998218828b434c1ae835b094a05148ce80a118c5021e35f81cb0696021c86984a5233a14cc35781d501ad07ee3f691e703ed021e15b856a804f143c1a580270a6a021c0fd86bf111a473c14686e30d6507ee01381fb0592259210cc2db0559021e01386bf038e008c17182ad0d5e143c1a5808700ae0e9447c863d0bda17bc2d28d2d24be3a320fdc50f069614d402b86bf044610dc34b861f04b2258406b8fa101421172013c6bf004e0b2416882e512ca071c86f834b05b2027c0fd821885cb0b4486f86bf0dc60a3435b42d18876182c77541c183822952043c087067e0b2435f82d104462592168c35b26ba1afc30e87311f420a32043c35b26ba021a164d15300ae205a163cec1144d0af688f8fce857726fc15d8c57161d0aee2fb8b1484cb03b4234826485670d1430d42b1955215c42f08c5720de0d32061c87f07f901d60d282a100ea1cac06142ab8082034c036812b0a5907de0fb8029130901362fc89f48017002c02642a78016242a152c00b0da5)) (q (ReplayFast.packedGroup 6 0x5412b405f8c7a4d1423e851b000e005402f80170836306c5b88c0517be305c07282a1011e03fc2ac84a9088201e436f86e11e1a1dfc3ba86ed22b22e147be8c29080e30844a98a3f1a0e31740d781ab0cca1eaa047c015083630145b8800717be039402f8017179e01e4373875104ae00b600a8c05182e0db4150912b005a2fd45c282b901ea02ba038c1a5002a301415080e5184201e414486e708ea11b43a88c31185244ac2f48bf4802f005c5b3804b16b5017e1ff8411000e00545b88c0517be305c61080e5007a017c25f8559189a01e422084570dc22e14376915880bf2dc401e8015180a0a845e781a500be11b46148f6b1e762e1202fcb71002a301407280d10535001e207800680232fa4993400780be001c20385c303de18f431d865100222da411685bd00e22d72008c0111832170c0f7863d0c76194411685bd17ce01c6038859d151500462e181ef0d22194c32886550cae3e5c047822d00d2011c0388a8b0116323c0ad811104ea060c008408b972a16745c640718cae194c328804700d21954013922d0b7d00461b58877002a1904349865115162fa423f81c300222ff42ce8be28023194c32880e520261b9c3a882d5059a1714150829d12c62a8a003c40700be005434886930d1601c40458c051836308401f839f002223a40038bb5045a024437090108123005460280e5184218f431d85bd17da4dfc618809117ea3ddc8b1409188fe194432a8ed10e26009c5e781590105004600a8c0501ca194c32a822d02b62fb464782752022041437091630dda2fd404b828b1709001e610808f000e08b45f6400782aa005460280e525261b7c0088c2f0e0a041c0038fff18623edc60b408f8c7a18ec91f408b848e017a038c05f048e2dc202fc05f081e302202fc05f002a2fdc5b18c1500e2304c80986df0efe4d8c2038c0a80e32d8c02f82310002102400a8bf701ca30549bf8c0a80bf005402f841b04b5017e23f82c100be0234031c0f501ad017e16081dd0462101c00a805f0bd22fdc5b18c1316fe2fcc13c829d0c5a285202fc2290b2e00545fb8b631816303401f8f54802f00fc01e8bd8802b017c00b80fd002a093c031824d046e090c5b1800117ae01c40e7405380a6020a038c03d0816106c20a8555011e302c6078c0918221354073839f17523ddc14340638ca2195406f4017802a170c328824d0bb608dc1278243178a00045b18bd701c6074c01e8ff30dbe3b9400b808b0105005e5b18bc5058a1a44349868b0caa009c9168063039a031c00b4063978a0b14348869302460664802801797524b6c8c391fe802b030c00a824b0122028c11986910d16194432a8657002e2d64078900516aa04c4088817d09ce26345a887bd0a8201c45b3842316da159c031910f08ca2daa078c015049608cc00b8b5d0186024405186910c7a18ec349868b0ca2195432b92f30336479407984e700e2159c07885b911220adc06b40f18ca6194432b8fbf16d216745458013150101c65ae86530c7a18ec328840701e22da200bc0c3002a092c04880a3047e08cc329863d0c76194400b8bbf178201c40738bcd080e2f2c078c5bd0b3a0494545407183a619447f986df1dca461c5e383790321005e061801501221a44349815702b2005c0cc9005170d005e06180150122055c071824b014608fc34986510caa195c8f280c71742139c01e8ff30a821b8437286ed0e5603c4088817d131a04fc5bb8bad003a025c2c28fb322aa09d49b58bb317622e942a88071002e4a62078c0e30ca22e740d081c501970dac0c840c78d221a4c32a86571005028e34886930d16195432b8bcf16e2028c0ac8bb5100623a2048c6531f2e0b7448740158ca2304c06180150196022c07c8235000203c454580c7012103c660980150ca60492065c6530ca206b200ac0c30ca618ec00a808b1112221c4874015802a18f431d823507f64e5a045cbc50d221a4c3458b630116056477081cc818f16742cd8c0b09123052048c09101ad030e31e929b0ca2195c0788c1301fa1a44329863b0d261a2c32a80d71112031c06580c300d2304460781cd030e05d477091e516fe2eec5d4810d024a0aa46068431062e257c681844d181103c632883890321037e0e584e681a31a44349868b0cae2dc45e7815902ae23a40818bb48197032c06a863d1665031e31e9334818718f431d86410c7e10ec61b40a58ca6194456f823d11fd022e0458ba88147055c1258b7081431a44349868b02b2055c0e68ee11751005631e863b01aa0052048c63d2535023e20d84150816302c6078aab1811022e5b18157178902267eb807880bf18f49a2404986a20c8a016c0df04fe0b32013c0270d3208f4016805700be08140c280490c2e403c2128089198219d418880530fda2bcc58887b10a3a3f8a044c0490aee48cc02f404980be3454092823d00be34546498023005a015c1028699030a19cc0fb87ed0f42012491e890e810f0bc48a2405f810e00b44b2805784d60d1402f8297216e0b7c103805710b2024c110405784d60d1402f8297040e42dc16f808f00ad017e046809f014a088402bc16b022d00b60168057047a0702016c02d003e10dc2b9808900be022c2f685f10c92192c31e80910a16031a045c5350c3e035c423808f1b45017e21b805e811310dc287850522960a3402fc0a10946) (ReplayFast.packedGroup 6 0x9ec300826281232d8c02e801d0ca618f431d86510c06089c04840638caa017c328865713da287c013808f16c6017400e865300c61b74048c06916e2102c1238090811f25e40958afc80c7195402f8a1f004e007400a86530c7a18ec32b85db0b72096c30186dd00262d1a02fc02d000e18bc5b6405d800e2db4016805d0c62023c5b8405d805a017c02e806316a2024c00e8b5d053e001c5b680ed0ca61954167874b0dda02640fc809d088211147b7875d16d50276349801500c6001c5b6802d01da017c5a8805d012600745ae829f059e1d2c37687530f3a026414a8e591df611945b985e916d5026632b86530caa4684220809c8127194c13a827912622d7a031c05f265a018c0038b6d1ed62dac232805f005a00745ae829f01da194c32a86311cb20b3c220874d232a3c1c1d38b690b3a341a047d32b00bd018e7b5805f00ba194c32b827508b1017e00e801524e500b6003801518022d8499b802d0dc21bb436f801d17c6017c0318123011e2f5412b803d002a195432b841508162fec5fe8fb3073e2df414281052499023e32a86510106009c32b80ef03de196c2df4063800e00546008b61003a2f8c99b805f00c600545be802d0dc21bb478686910ca61a4c32a819d0fce3f640c680e104ea2fec2208bff07523aa468791951806057c234828321062fe2031c015000e30045b0801d17c64cdc031407181562c72031c05f002a2e3c01686e50e561b7c38c870502a22e9c8b38bf900c605248048bb902ee2f0a031c0150caa1944041802717ee197c27385411a5e2f0c8ef817706f6155449d8bb91806149c0b2405f805a1b84376801500be2e3c0aa8151174d017e00a86530caa195c8f2805f16fa00e47d9809917f61104681405f8caa195c00a924d030e043c5e18157174d00b600a86530caa195c2da8bfb1fe63dfc03c8bd516fa00ec5c78bf702b647940558d02803b007401682750ca6194400b8b1c805b007472080630476005400e869300be0a440388c0517ea00b43a28bde80e3194c328801713b1018e02f8015005a00747208bf717ae1d145f9405f803a18f472091bb0bdd00b6016822d16c500b600e805f16e2005c3288653002a2d840038b6d0c622d1432b869316b6031c93d401d803a01c42ed8015000e023c016801d0b2e1a4c61580a5186216cc6108423182608b4031408f805a0074003808f0126169c2d98c2b186202960528bdf045a304a052c03d0c520a8c14091c88127001c0478225005a00742cb86530cae176c61091f7084646145ef803d20221b7c3bf8d07185217a43a28bf4811f0074038406385322f7c7b5803d202230a47ad8f4c805b007400a85db180900760168015003a08b45fb402d805a005400e8b61000e30042e1859717aa4e44373825d0fa6024a016c015003a001c3158c00803b165c003801d005a189c3188c2d0b66001c2e18c1d0846005499b8063007a3fcc80c86e1184a1bb47b58f71170500b600e8597000e00b4151808f045a024c00a93370b2e1f343ea877f0dd201e47f9800900c62f843ed85b317b5023e01682a30b2e00740038c0f014a30543e687d50b661dfc3748c0b271a00243ed402d8b2e007400382250cae27b400a93370b86194c0168063011e097405287d10faa1d3437482cf271a3dfc13a803b001902962cb80978b9a08f42e8408f802a4cdc328808f012717442e686570025023e3e8874d01960b4a031cbdd045a303a016c03d2022472437381f1151900760038b6d0c62165c329801d15060e347cb8b62803b001c5b68631002a194c34986510cae17445a287cd0efe2d8c1168b5b003a49ec200829916d23dac6838b6a802f18f432a8027134e42f2003c02d10ee001c00a8693011e030c23f82c1002e018c14c40858b0a2efa00ecb5b0b0a2d9a00bc407011e02bc061801d0b2e001c2078017005a170c31e863b0c8218fc042912d10fa30dc04980a5011e030c160802d10ee104a049c01516de307c6018f55184d021604780c3058211fc301802d10ee001c049809700c6021204bc02d0d22194c349868b012e035c57380d106a602ca06bc9d50b962772068c6530ca22b9c0d3898a812f19444ce4085802a057c5be8b7904ee2dea00ec2c1005a001c00a86530c7a1a4c32886551162009c7208229052217cc00e89d9010a057c5be809716f1031e7208290818700b4203808f0b8618ec31e85b7217902be2a880a38ca2195427340938ca2195432980271639023e01685c3000e023a016c41b16e2001c2078017002a301480886df0efe00b43288655012615442734093880e106c610840f18360e7c34886930d16194432a8c2f08e60fc41f784d5176a3b84474809305864c4420984e68127165c31d86410d16004435882bf200a39048c0402d805a106c5b8407196e2017e11d8b62805b017c2cb80150c7a18ec0388407081e106c2de8c2123ee306c60282c1073e03947f986df0dce1dfc3a883f11a0e11cc6148c2f012612fc0168bce80e3001c20d8bde80bf001c02f841b16e22f7c01e8c170ac22f3c203807080bf1a2c31d805f0d6a001c0518c4d1162106c00a8b71180a2f7c60b8c2f1862039401e82a1036611dc14440a38c7a1a2c31d805f0d6a126c76c8f7d0882001c00a841b16e230145ef8b850762456204bcb510e8a2dea048cb6716d22d6c0df8b5c811f))) (q (q (ReplayFast.packedGroup 6 0x1444ed409180a22d3a047c05115490236198904a811739f40094085896a004a028c23d00a202146548015038102160288015064901460288084810f267c2fd8a90810b02c468a832480eb03a403a404781aa011a041c51d153100ae1a585190055017e02f801280e3140400940699036004a019c033033a159440c91e507b2161c82c40678cda0d5a031c0ab04d62afc85b83e1040e0b5c2c38100806f00dc62b89a8806f2ab42fb8aae800f001c01b405f800e23e202ec0072199016e003929c80b3001c1ba4053800e397a027c007251900f600391168067001c81e402d800e0a3a015c0070d2d009e003864e802b138c26f81150a2a0f5401584cf0956009c0098015047a330433a87ed0fe61ec43e28a7909da29b200ac51507aa00ac26784b9002a009c0168351163900b6038886e805700b4015803307aa145401e826907ee0c7a01ec03d002a04f4091823d022a053a01ec115163900b609d813507aa00f40558015027604d404682ee802b137c016800707aa0dcc28a92b1222e133c69486490972013c00a82b3083e1b2c352404f8a2a0f54267864d06e60d1410580a724ca126c0ce8833039e011e13780c4805b14541ea92b1026a04ec01683ed006a10d41e480c1161100f60f48d4e805b001c09d83d506e614549588345006600541598271010e1b2c0c9402787aa03ea00fc00718a5007609581d8802f178c0974013802617ec53a401380262654780819f14e9005624d860c8027084453a4011800e22da005c01f101d001e0168013000e002c12280108017002c003840d23ee1a4432986930d16194432a8c1300d2013c0e64011800e103420b800b0022005c61840118016001c20691f7082e107400a86530ca219540348239009e00441018b8b0dfa2e4a00bc0071842306c5ef8239037e2fb2009c0130016001c00b802d23ee107420b80a30a821554023803d00a6189c00e80271791014e00a86530ca22ff409285991515007601e8007003a2ea45d78bb304721fdc5d1401d8ca2194c092801d1516166460c4047801600546188bb5180a30ac6108bcf00ca068c1518d2b01da119c3ce8272807b002c0038015180e30b45db8c1517a2308c0768467034608e49778bee804f001c5e68bcb178a119c1cf8599048a02149c2401d80ca189c15180070d221a4c32a80e903460a9460e846b054e065a00bc40d000d004e00e8007002610840058015000e105c2068c1918422ff46118baf183e30740b68627054601940d880ed04f611341538b808027194432a84e7000e105c016868b0d22159c00983e9001647dc31d868b0d62001c328823900222a2c15d922d0cea1fcc38a8059176a135461740138016005460a8ba91822303c6098c0917ee0a8c0d880ed0549002e0038017048a001c2108015083a009c3298651002e18f420b863b081a0f740348c050026002c50f4027805a005c0138657000e19549658111009e08e400a841d081a105c01e8c1b180a2f7c6158bed176a2ef4610804b01da0a7c0e9839f08ce3b7a01ec6550ca2139c31e8013002e18ec003841d082e10341ee86570ca619440238f83010600f402c81730e2100f6345805321fd009e00380170472004c348863d0c761a4c345865111d21074206841707ba022c5454013802e00f432a80270ca6195c0098a86807b005c30186dd15ce00f40d98007048a00541288239180a2f7c5f6841d0542019c61582651daa462201ec0171d5e1fcc38a803d00b3001c20b8007036a01cc329863d0c76194420e840d07ba01a40b081ac807b00f4029c017000e00544c4815c807b028c00386910d1610742b340178ca2195400b84e6805b10840034017800e005c2108c12802f00545fb801d181e03b42a080070ca61944318840d082e302c60484670fee125c0008797045e3c1c5eb870b0b0a165c00b8b44803b1074003400b8c5e30aa003c059000e002c01686530ca2195402e801d0c5e2f340ac8052803b017402d8059000e002c016801d0caa195c01e824700be2fac5e68b972142043c3ee8bb280bf1a44349868b0caa195c3188bcf11d22fb4850810f0fba2ed201ec05d00b60164003800b005a18bc34886930ca22f345ee803d03220dac29792db1765017602d86510caa139c32881cb0321016e003802d00b218bc60740598016016402d8bc5014224a202dc6510cae194c02d8f9680b3194c328865700b63e5c00a800b005a007412980010cae27b434886530d261a2c32a8059039a00ec65385ff0f4a25b202cc6530caa195c02c813f10d6061c13a821b16fd002e0318b5300be01745b3802d003a2d7414f8067000e2db407686550cae47940478b6f00162dcc23580910882110c2268b6b16a2450c4d1924d030e13a45ab8105021e310459b400b8126001c5b6801d16ba019c016829f00ba2d9c02f806316a6023c5b78b630c7a18ec5b483dd08ce04b47db8b5116ca061c0058b588127001c5b6801d16ba019c016829f00ba2d9c02f806316a6195432b808f16de2d8c00a86910ca61944205825709ce056c2a0855504ea215404f8b590e9e261c5b2409196c6017c016801d16ba0a7c0038b6d01da12543cd875105a60dac7cb408f88d20a4c5ac818716a2113402280bc80c7195c02f89ed005a00745ae829f00ce001c5b680ed0caa287c013808f00c611a40488ae70366) (ReplayFast.packedGroup 6 0x43c27192ca8067001c2728003254d00ae0398159173e3b8468b401789ca001a001c0070632000a005cfd112c9000e003800b002e0ccc0014017800e00ac00b86c3001600f401a81b500ba010c023803314ba24ac03b8a688067001c01580470086005c00586c3007a00cc01a834b00ba2b945618959025612442fe8d171626062c81f40478086002c0e58a7e808700ac00b80430bf2001c00581cb0d8600f45294043800e481c02b802b002e1b0c00581cb007a00cc0e3834b0086146c02340578cc2198c15d4043800e005c005920700561b0c0e5803d0066071c1a58057008e3844330804280af001c01580170d8600f42908126808f06d42a390770f7e0d4c72491d5003e3844021c49114ad007e00f897701a2035c19b864d01c900ae01a8a650016072c0da802b12aa2c2c0218b1a8057001c035812f000e005c903806b21da191c361800b039600f41a5804700b62a4c1be8337066a05ac02b842b0f661e8c015405b800e002c00b806b21da191c36181cb007a105c03f80cb00561e7c3d780570136001c00b90ed0c8e011c1a586c30726460449890da80af058c06b8f291d3e149c59e402b895a017401a91f9231a2b6200bc0170bf200ac02d800b039606d400386c300be01b402b893c80bf017c021892280bf00d45264043800e0174361812b105e017a00bc05d0dd6016c01a800b0396005c180804300c20102021c0070016010c301802b036a1b0c03590ed0cb230cc02f4017802e001a030d1f11615015e02b805e8057001c041805d00fa00d4361802b00c2433c2ae4083800e25e42fc8333128901f61748a3880d7178c0034043800e178c02140558bbe001a021c00721da190c87790bd000e1b0c000805f000e43bc019800b039625dc021802f00aa01b428f808280ab017401a82e900aa015c28f90cf15c9015e02e8023006a0144761804080ab00d402e851d21960102021ce171c223864312859b151100ce003841b21da190c01985190696002c0e586c3171211e408d4033800e106c019400b800e016c1a586c30736481c03585e300164aac02a83150159002e003800b032a13942f18e3500d6016c1a586c31e2a43ec068897702a20e6c1ca836b0086015c03e802f2409015e00382b5240e015c114800109ca178c71a897721fa190c011808d0122006c04986d1135e12dc2ce858d080231c2049c48d082e090465d81431b7211345294091a40a3792046c0071c6a25dc046809101d6006c6f2841d1c21024620684072269023645892af011d010e00386c306960e541cd82b5240e002c0ca80570452000427285e31c6a01ac02d8f1521f603444bb90fd0c86054402e8023006a07bc368858f081a107420b92cb020a010c7088e071c26167400d4043800e000471a8977011a4abc07582bb00361cfc70b8625008502360038e3512ee220452b80bb011a150c58381f11359023665b8d7905523692035c147000d002e00386c306960e540358331006a002c903839b056a001c0eb864321f901f64bb802f18ea36a46b180e3113501ae00386c306960e541cd82b5000e178c71a836880c3001c361805e80bb008c02e805b13c501760038119000e017401184e501a600d40308a0113fe12443d4926113f9018600384e50046017406986c300c217747e883bb00be14747518067892227b2030c007004601ac030926113d50186003802309ca034c248805d0f52287202ec0070046281c93082bb000e008c27280d300b627d424886c30bc60c6471a8a090a8a147c02f405b8666001a02bc023006a4962028c0b901a5010e2cd9129269e025a01ac4e3000d00ce36181450d1100be017928f12d100be293851f129d00862ec8006803f3adc3e5401592ee3842003c00722a603c2003c015000e008c68a80a301660d62003cd15014600840038061003e0242010c0c3014e17dc68a8050803f139c00a86bd00a6015a00dc2bb0a4e311a00ac0a518ae029a003c007003e0052003c0330042001c0579349006a00bc00d8031018d00d62b883450a4a00d42eb843507a2010a02cc48503e500d62b88c510b260f9401a8587019209c490d404383d63b62003c0070086027402bcd150145010e00385f9012500ce1a2805b002b00542734021800e028a00ac007002a029a003c05700b20174019816b00ce0234003802124fe1a94021406780b2137c81580590066035c0b1805d004201f43d98067084a409c04c407d8eb2016417580b105ce00cc02e91ed004201f455f403380b2137c02c805d0042144c1a2809f015623140118032813f084c052405984260164052404380860ed202cc26b0156146401e90f10d8e0164062408f81e6383a030c699011e0184011809f06de27b2056cf15015903d66b081531b4d03ce70884eb1b0903c600a80a481db0d1c0e040e78d2a0cac07240138a06004a072c5070025038621d801281bf05c400940d782de004a06ac4bd0025034628780128093146402440cda1320af2064c1e503cd011e0648046819715c40ea40c1868a0302063c3450fdd011602289a0818b4d0c2cf40b1816227b4061c5f718ae0142060c2f3067502f68cd801280a30144542406180a20182059c05111ed02c602887fc815f014409c40a780a20332052c0511291028e0288b1c814301442e7409f80a22aca04ec051136502660288a668127)) (q (ReplayFast.packedGroup 6 0x60a88023000a0154010805703de082401a80010d1a00643219233004e0d341f584c4804f001402a80010d1a00643218057041248cc1804001800a01547e88017000a015c01a8589079a0084104805f082e103c00083d7077607bc02a80470046009c091804f007e473c1a2818900620c0477682ab00ba016c0858066804f08241078055004e00fc95691cf02f230ec18040278032009c347923680bf01540118c510b22017a02bc005220a0154900830d0b2900f63e0802ba47218bc824402194de00142fc8d15149d001634e80350042005c011800514c2007c53c8a6d0f8627a2002c0170352005c0028021006a00ac01e85f714dd00f6011803d13d6279410089ec805700dc00d802b002a0804019403d8f861cba010c02300d6011c4f8806b008e4ccc035804700e2008401a806b008e2a1c53483eb219647c40b981ef03e228e4173876f0d8a267a010c01300d6011a002c0050042011c19440058d3a03b401a807700f200140398a6e800b06f4011852120f2151c3e087c90f421dcc00289ed22622992002c1bd0042011c165800500ae21940378990800b1484011803d0042006434680470f8612b489c800500de25f203cc01b0bee007a03bc017035229e203aca7114be279c492803b008a19fa016c5f7005901ce2fb8a6c80e31bdc58d4027823e04740134063800a27c202ec05d14b9000e001806280df000c0544007a4ea001a034c003016d01963c1800680c320a4003405f800644ca02ec0030439016e0018a3c80b34b0400340578006245a025d1b9000d011e71a8006808b1aec00340438d82001a01fc67b000d00f633480068077199c0034039800628ea01bc003006d00ce00182b08063000c1b1402f800624da016c003127100ae0018a44804b000c4f0401f8006290a00dc003148d00663448006802b000c52040138006292a007c685000d00360018a24801717dc2fc85fb14c200265268f011321001600189df13c1000600380030046178c2728e350012002c03f80810002447c84c88330a7a022c0688069027e489c0074001800e002c27285e31c6a0024011800501de384c43b80011c2200340b18013031e105c2068e031c0e022c3668015200a13546b040158006254401b89590b0a3bda009c007001a13942f18e350012035a007c0070006178c71a8005123e41ea006c007000213942f18e350012008c034808b01a2493c009868f0c8a1a22000c0071b4e000427285e31c6a14f2000c003000e13942f18e35001200140c08dfd123e000406b8d848003000c00385e31c6a00140c08dfd123e0c740068d1702a235840838065034a118c00584e5001205a438e8075001e37bc11a8000801b001c001800b00fe13942f18e350012384c43b8005004606046fe891f002a04fc06880d7010a003405e40158062037c06a8549067a0384073400d89060392005c007000613942f18e35000a002c0fe8dfd123e492c1a2801e8017001c2f1800b0846381c2728e35001231cc00280231c22022c4c6814d1a2e358401d81b109aa25ec03d400b800e13942f18e350012002c34486450cd2495400680d100e1003600385e31c6a1394243853c8017001c27285e31c6a1a34005924b090e3adc067400b800e178c0028c730802380c01f807b0dce1f4c709800b24aa165c04b85f70141002e0038e11000a31cc27285e31c6a00242008e03007e01ec36f87751c1e0e84237842c801300140178014800b000c0038023001631cc2f184e51c6a384c43b8005001a447c29e80091c2205446b08791036205d40c38d8519b6138c200810d0072479470192eb07fa011436f86691c1e1c643448167103201ba006c00b18e600ac6d34005800e178c011800b18e6108c0028da702b22e7c0818d16800b000c0038e070bc6384c00285991c2a165c2728e3511dd0026001800b18e6036406d80e319b6369c06681870f210016003800309ca002c2f18e070846384c43b8c73001a16041eb80a10f9a1f543bf86e9000a0fc400492eb00f2336c06c80e32182369c3668019019a061c0bb8120800b001c2f18e1309ca002c006858101421f5437487cf0e36108c1eb8e071c6a31cc05f80b508e611b403c8e111c1e00144bb92df02ce3612006c00d02a23582006c0070016178c271802318e605040ab87911b4e061c8f28bab19b6110406d80390111002e00380230066369c01e8d6101ea068c68b85e309ca105c271840d1c6a384c70192cb23ca4964703839f020a04446c2801b0016336c0128def01d2011c11780010b3a0a7c02182a50b023854006802d051619ec6f3804f0b56179484b4047800e36141cf85e31c2638d42728dbb04aa161402185970b323854160862320d61214047808a808702843e787cd0e361dfc0b28c8d00290096003839f0bc6384c12082351b7600042c2804b0b3a0a143e680a08017001c00180230bc61394019803d01ea345c27191e5081a381c96581110036361492c8e351b4e025406e894100160d14791824106c6379c6dd80251bf9006e0038e131c6a1a3406885190d1225dc3348e11011e006c02c85991c29002e00380330046138c2f1841708c22154005403d800e000c011803d1a2e05040198da7200a36140d080350bc6139420b840d1c6a384c0288e031c0e06f40dd82b1006e04ac4f987ad134a0abc152403d800e) (ReplayFast.packedGroup 5 0x6b000224a4000821518ae0004002802d006a001c0018519000a008c00080ef001a00241a880ab24fa17dc4b88049031e09ac06083e100d10026000890e800f000402c890e800b000449440038b5a000601180350002000c095800d14d200d400180010256299401a8005000600040958033002e01442fd8ea5037a1db47a885f71c923c5c00782bb05c226d2002c03500060004095800d00b629940038035025600cc00480508007002c006801101a60d4c031800313da0d144f8802513ce06f429080050a8e0ce43e4826b0ee60b2c4be40118016003400380628017003400580d313e200940de907913cd002e02c802912f9000e01a89e48003000c011800b18ae15e4000800a801f00d4530400b8046000c264802313da000e01a800b0066003c001801d003d002e007800b0022004c53d8a6b2196000c2fd806d14f2084c4cb401380b2004c008800f0bf6264c1f5800303de40b44cc4013802229bc00390cb1469004601a800b001e010401a800d14ca297c3318007006a016c51489631d06097c3aa8e490d3e42c4301930f14c5002e005800f02e61f0c3b7801114dd002e01a8a65001300d4004876f02e6002a004c035037a17e4165801100121cba008c1730079003e01a800d14d20034548800f001a004c00a84f70086432c0438011147100560068a7080272a440b987c10ede17e401583851a2a2b3a007c013001b00340078015003617e42fb80391a2a007a00ac035002e00540208a7b14d605cc8f885fb07d61dbc1738a2f0e86265a00ac035008a00ec33f800b0031003e01a800f001a005c01180d3004a279c4f281bd1d7a1e9c3d087730f823aac28d90330095003e007802313da17e44f185f71a2a27a2007c035001a04ac0058a64801b0054006804501a20c0481a85ac801b0034007801580c23454487400d801e005c010800d002a00d40de80230d3201d492987c90ee60b2c01380611321009e0118045007619fc029897c802b17dc68a8a78801b00dc01a80330046009486580650019003e00780150043006c00b8a7b003300d40118045007627b433f8a64802b16b462b8300801f003c00a85f9005d005601b8023004a00d42598033002e47e43d087c10072490400a400f802e003c2fc8a52801f003c0848035004606f400c92530f821f243d08773059600844be89e518723bf2010c035037a494c3e487730596011401d867f0bf2002200cc0350046011401d804d0cfe158a007c5f7002e2b2c01189e9003e00d45308045007619fc49f40018002003c029400582c613bc06b40038bee17fc2c08699004603b44cd888513da006c02480031469))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28423 : (runProg 6 (evenMask 217) (s28423,get4 s28423 0) p28423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h64 h76 h78 h79 h84 h91 h100 h107 h108 h117 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,Z5381,Z897,Z897⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6514,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7742 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R (R Z4358 u27 27) u91 91) u120 120),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u54 Z1089 54),(R (R Z5494 u27 27) u91 91),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2016 71),Z6886,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u71 Z370 71),(R Z4727 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1316,(R Z5791 u107 107),Z1316,Z1316⟩,⟨(R Z2342 u125 125),Z7050,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3390⟩,⟨⟨(R u78 Z685 78),Z5200,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1642,Z6074,Z1642,Z1642⟩,⟨Z2560,Z7338,Z2560,Z2560⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4046 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u27 27),Z5410,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6646,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2869,Z7775,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z288 78),Z4427,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1137 7),(R Z5574 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2067 100),Z6908,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z436,(R (R (R Z4800 u27 27) u76 76) u91 91),Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),Z5818,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2407,Z7175,Z2407,Z2407⟩,Z3447⟩,⟨⟨(R u7 Z707 7),Z5224,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z6178,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z7445 u28 28),Z2632,Z2632⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4263,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R (R Z5436 u27 27) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z6749,Z1924,Z1924⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z316 7),Z4567,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z5723 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6964,Z2136,Z2136⟩,(R u126 Z3302 126)⟩,⟨⟨Z493,(R (R Z4856 u76 76) u120 120),Z493,Z493⟩,⟨(R u126 Z1533 126),(R Z5854 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2454,Z7202,Z2454,Z2454⟩,Z3517⟩,⟨⟨(R Z779 u14 14),(R Z5284 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1734 u36 36),Z6298,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2665,Z7536,Z2665,Z2665⟩,Z3759⟩⟩,⟨⟨⟨Z88,(R (R Z4330 u27 27) u91 91),Z88,Z88⟩,⟨Z1044,(R (R Z5467 u27 27) u91 91),Z1044,Z1044⟩,⟨(R Z1976 u118 118),(R Z6808 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z338 7),(R Z4619 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5754 u107 107),Z1222,Z1222⟩,⟨(R u108 Z2280 108),Z7003,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3352⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4882 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1600 u79 79) u91 91),Z5986,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u108 Z2498 108),(R Z7252 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3591⟩,⟨⟨(R u65 Z845 65),(R (R Z5314 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z6398,Z1755,Z1755⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7624,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3915 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R Z5389 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1850 100),(R Z6538 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2834,(R Z7751 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4366 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R (R Z5500 u27 27) u91 91) u120 120),Z1107,Z1107⟩,⟨(R u71 Z2022 71),Z6890,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3119⟩,⟨⟨(R u1 Z392 1),(R Z4773 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R Z5797 u107 107),Z1328,Z1328⟩,⟨(R u126 Z2377 126),Z7079,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3425⟩,⟨⟨(R u78 Z690 78),Z5206,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1649,Z6110,Z1649,Z1649⟩,⟨Z2596,Z7365,Z2596,Z2596⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4196 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R Z5421 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1894 u53 53),Z6666,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2888,Z7790,Z2888,Z2888⟩⟩,⟨⟨Z292,(R Z4519 u107 107),Z292,Z292⟩,⟨(R u7 Z1145 7),Z5611,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),Z6915,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3254⟩,⟨⟨Z455,(R (R (R (R Z4810 u27 27) u76 76) u91 91) u120 120),Z455,Z455⟩,⟨Z1475,Z5827,Z1475,Z1475⟩,⟨Z2423,Z7188,Z2423,Z2423⟩,Z3471⟩,⟨⟨(R u7 Z716 7),(R Z5238 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z6194 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,(R Z7450 u28 28),Z2651,Z2651⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4279 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1012 84),(R (R Z5441 u27 27) u91 91),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1931,(R Z6754 u28 28),Z1931,Z1931⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),Z4583,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,Z5731,Z1191,Z1191⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6975,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3317⟩,⟨⟨Z515,(R Z4863 u76 76),Z515,Z515⟩,⟨(R u126 Z1541 126),Z5862,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7217 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3545⟩,⟨⟨(R u78 Z799 78),Z5292,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1739 100),Z6318,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2671,(R Z7589 u28 28),Z2671,Z2671⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4335 u27 27) u91 91) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5472 u27 27) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z6816,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z342 7),Z4646,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5765 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z7016,Z2295,Z2295⟩,Z3359⟩,⟨⟨Z625,(R Z4888 u76 76),Z625,Z625⟩,⟨(R (R Z1605 u79 79) u91 91),Z6002,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2507,Z7263,Z2507,Z2507⟩,Z3611⟩,⟨⟨(R u65 Z854 65),(R (R Z5321 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,⟨(R u117 Z2761 117),(R Z7650 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3995 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z5397,Z907,Z907⟩,⟨(R u100 Z1856 100),(R Z6558 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2848 u53 53),(R Z7760 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4380,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5507 u27 27) u91 91) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2044,Z6894,Z2044,Z2044⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z418 65),(R Z4778 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R (R Z5804 u107 107) u120 120),Z1340,Z1340⟩,⟨(R u126 Z2388 126),Z7104,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3433⟩,⟨⟨(R u78 Z695 78),(R (R Z5212 u27 27) u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1653,(R Z6130 u28 28),Z1653,Z1653⟩,⟨Z2610,(R Z7401 u28 28),Z2610,Z2610⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1000 84),(R (R Z5425 u27 27) u91 91),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u117 Z1900 117),Z6710,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2897,Z7824,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z304 7),Z4532,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5629 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z6926,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z465 u14 14),(R Z4818 u76 76),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1487,(R Z5836 u120 120),Z1487,Z1487⟩,⟨Z2430,Z7193,Z2430,Z2430⟩,Z3489⟩,⟨⟨(R u7 Z723 7),(R Z5265 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6210,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z7472,Z2657,Z2657⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4307,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),(R (R Z5456 u27 27) u91 91),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1954,Z6762,Z1954,Z1954⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z328 71),(R Z4594 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1206,Z5738,Z1206,Z1206⟩,⟨Z2200,(R Z6982 u28 28),Z2200,Z2200⟩,Z3322⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R Z4870 u76 76) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5954,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u108 Z2485 108),Z7224,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3550⟩,⟨⟨Z811,(R Z5300 u120 120),Z811,Z811⟩,⟨Z1744,Z6346,Z1744,Z1744⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7594 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4343 u27 27) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),(R (R (R Z5480 u27 27) u91 91) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1993 7),(R Z6841 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4671,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5774,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7024,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3376⟩,⟨⟨Z644,(R Z4893 u76 76),Z644,Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6022,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7284,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3616⟩,⟨⟨Z882,(R (R Z5326 u27 27) u91 91),Z882,Z882⟩,⟨(R Z1788 u36 36),Z6450,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7694 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5405 u120 120),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u100 Z1860 100),Z6602,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u117 Z2863 117),(R Z7767 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z269 u14 14),Z4415,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1128 u118 118),(R Z5558 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2056 u36 36),Z6899,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3211⟩,⟨⟨(R u65 Z427 65),(R Z4788 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1438 84),(R (R Z5814 u107 107) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7134 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3441⟩,⟨⟨(R u78 Z701 78),(R (R Z5216 u27 27) u91 91),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1657,Z6162,Z1657,Z1657⟩,⟨Z2619,Z7420,Z2619,Z2619⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4232,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R (R Z5430 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1909 117),Z6737,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7846,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4551,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z5711,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6940,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u78 Z483 78),(R Z4832 u76 76),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1497 u125 125),Z5846,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2450 u79 79) u107 107),Z7197,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3501⟩,⟨⟨Z775,Z5271,Z775,Z775⟩,⟨Z1706,Z6250,Z1706,Z1706⟩,⟨Z2661,(R Z7523 u28 28),Z2661,Z2661⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4318 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1020 84),(R (R (R Z5461 u27 27) u91 91) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1971 u118 118),Z6786,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3018⟩,⟨⟨Z334,(R (R Z4610 u107 107) u120 120),Z334,Z334⟩,⟨Z1210,Z5745,Z1210,Z1210⟩,⟨(R Z2212 u44 44),(R Z6995 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3333⟩,⟨⟨Z557,(R (R Z4875 u76 76) u107 107),Z557,Z557⟩,⟨Z1581,Z5970,Z1581,Z1581⟩,⟨Z2489,Z7243,Z2489,Z2489⟩,Z3566⟩,⟨⟨(R u1 Z825 1),Z5305,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1751 100),Z6370,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u84 Z2701 84),Z7612,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4350 u27 27) u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,(R (R Z5488 u27 27) u91 91),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3102⟩,⟨⟨(R u71 Z366 71),Z4690,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1296,Z5781,Z1296,Z1296⟩,⟨Z2332,Z7040,Z2332,Z2332⟩,Z3384⟩,⟨⟨(R u78 Z681 78),(R (R Z4902 u76 76) u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1637,Z6046,Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z7297 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨(R u84 Z891 84),Z5367,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1794 100),Z6498,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7734 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,(R Z5382 u107 107),Z899,Z899⟩,⟨(R u100 Z1847 100),Z6522,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2825,(R Z7743 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z194,(R (R (R Z4359 u27 27) u91 91) u120 120),Z194,Z194⟩,⟨(R u54 Z1095 54),(R (R (R Z5496 u27 27) u91 91) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2018 71),Z6887,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3115⟩,⟨⟨Z386,Z4731,Z386,Z386⟩,⟨Z1317,(R (R Z5793 u107 107) u120 120),Z1317,Z1317⟩,⟨(R Z2344 u125 125),Z7069,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3413⟩,⟨⟨(R u78 Z686 78),Z5201,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1643,Z6082,Z1643,Z1643⟩,⟨(R u54 Z2572 54),Z7348,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4191,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z944 84),(R Z5415 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1867 100),Z6650,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2876 u120 120),Z7780,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z289,(R Z4435 u107 107),Z289,Z289⟩,⟨(R u7 Z1139 7),Z5575,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2069 100),Z6910,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3245⟩,⟨⟨Z440,(R (R (R Z4802 u27 27) u76 76) u91 91),Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5820 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2411,(R Z7178 u28 28),Z2411,Z2411⟩,Z3449⟩,⟨⟨(R u7 Z710 7),Z5228,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z6182,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z7446 u28 28),Z2645,Z2645⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4271,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1009 84),(R (R Z5437 u27 27) u91 91),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1925,Z6751,Z1925,Z1925⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z317 7),Z4570,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5724 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6965,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨Z497,(R Z4857 u76 76),Z497,Z497⟩,⟨(R u126 Z1535 126),Z5856,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2463,Z7208,Z2463,Z2463⟩,Z3519⟩,⟨⟨(R Z780 u14 14),Z5286,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1735 u36 36),Z6306,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2666,(R Z7568 u28 28),Z2666,Z2666⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4331 u27 27) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5468 u27 27) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,Z6811,Z1977,Z1977⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z339 7),Z4627,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),(R Z5759 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7006,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3353⟩,⟨⟨Z599,(R Z4883 u76 76),Z599,Z599⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5990 u28 28),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u108 Z2499 108),(R Z7254 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3593⟩,⟨⟨(R u65 Z847 65),(R (R Z5316 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z6406,Z1756,Z1756⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7630,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3982 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z5390,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6542 u28 28),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2842,(R Z7752 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4367 u27 27) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5501 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6891 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z395 1),(R Z4774 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1336,(R (R Z5799 u107 107) u120 120),Z1336,Z1336⟩,⟨(R u126 Z2380 126),Z7080,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3427⟩,⟨⟨(R u78 Z691 78),(R (R Z5208 u27 27) u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1650,Z6114,Z1650,Z1650⟩,⟨Z2602,Z7383,Z2602,Z2602⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4199,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1895 u53 53),Z6682,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u54 Z2890 54),Z7794,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u78 Z293 78),Z4523,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1146 7),(R Z5614 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6916,Z2083,Z2083⟩,Z3255⟩,⟨⟨Z456,(R (R (R Z4812 u27 27) u76 76) u91 91),Z456,Z456⟩,⟨Z1481,(R Z5829 u120 120),Z1481,Z1481⟩,⟨Z2425,Z7189,Z2425,Z2425⟩,Z3472⟩,⟨⟨(R u7 Z719 7),Z5258,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6198,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z7451 u28 28),Z2652,Z2652⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4291,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),(R (R Z5442 u27 27) u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u54 Z1936 54),Z6755,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),Z4586,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z5732,Z1197,Z1197⟩,⟨(R u108 Z2166 108),Z6976,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3318⟩,⟨⟨(R Z519 u27 27),(R (R Z4865 u76 76) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5867 u120 120),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7219,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R u78 Z800 78),(R Z5295 u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u100 Z1740 100),Z6322,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2677,(R Z7590 u28 28),Z2677,Z2677⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4338 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1058 117),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1987 7),Z6834,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z343 7),Z4647,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),Z5766,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,Z7019,Z2310,Z2310⟩,Z3372⟩,⟨⟨(R u78 Z631 78),(R Z4889 u76 76),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z7267,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨(R u65 Z856 65),(R (R Z5322 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,Z6430,Z1779,Z1779⟩,⟨(R u117 Z2764 117),Z7680,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4007 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5400 u120 120),Z909,Z909⟩,⟨(R u100 Z1857 100),(R Z6562 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2849 u53 53),(R Z7761 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5508 u27 27) u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2052 u36 36),Z6895,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4781 u76 76) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1431 84),(R Z5806 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7128 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3434⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1654,Z6138,Z1654,Z1654⟩,⟨(R Z2611 u118 118),(R Z7413 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4218 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R (R Z5426 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1902,Z6713,Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z7826,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4543 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5650 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6929,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u78 Z472 78),(R Z4820 u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1490,Z5837,Z1490,Z1490⟩,⟨Z2435,Z7194,Z2435,Z2435⟩,Z3491⟩,⟨⟨(R u7 Z725 7),Z5266,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6214,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z7488,Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4311,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R (R Z5457 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,Z6763,Z1957,Z1957⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z329 71),(R Z4595 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),(R Z5740 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2206,Z6986,Z2206,Z2206⟩,Z3326⟩,⟨⟨Z547,(R (R Z4871 u76 76) u107 107),Z547,Z547⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R u108 Z2486 108),Z7225,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3551⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z6354,Z1746,Z1746⟩,⟨Z2694,(R Z7595 u28 28),Z2694,Z2694⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R (R Z4346 u27 27) u91 91),Z141,Z141⟩,⟨Z1070,(R (R Z5482 u27 27) u91 91),Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z6843 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4683 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5776 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7025,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3378⟩,⟨⟨(R Z651 u79 79),(R (R Z4895 u76 76) u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6026,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7285,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨(R Z885 u20 20),Z5351,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1790 u36 36),(R Z6454 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7695 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4038 u76 76) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z5406,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6622,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u117 Z2864 117),(R Z7768 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z270,Z4418,Z270,Z270⟩,⟨Z1129,(R Z5563 u120 120),Z1129,Z1129⟩,⟨(R u100 Z2057 100),Z6900,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3231⟩,⟨⟨(R u65 Z428 65),(R Z4793 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5815 u107 107) u120 120),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2401,Z7137,Z2401,Z2401⟩,Z3443⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5219 u27 27) u91 91) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1658,Z6166,Z1658,Z1658⟩,⟨Z2620,Z7421,Z2620,Z2620⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4247,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1005 84),(R (R Z5432 u27 27) u91 91),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u117 Z1911 117),(R Z6738 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2949 121),Z7852,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4554 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),(R Z5714 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z6949 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u78 Z484 78),(R Z4837 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1498 u125 125),(R Z5850 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2451 u79 79),Z7199,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3503⟩,⟨⟨Z776,(R Z5274 u120 120),Z776,Z776⟩,⟨Z1712,(R Z6254 u28 28),Z1712,Z1712⟩,⟨Z2662,(R Z7526 u28 28),Z2662,Z2662⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4319 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1021 84),(R (R Z5462 u27 27) u91 91),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1973 u118 118),Z6788,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4611 u107 107) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),(R Z5750 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2213 u44 44),(R Z6996 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3337⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4876 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1583,Z5974,Z1583,Z1583⟩,⟨(R u108 Z2491 108),(R Z7248 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3569⟩,⟨⟨(R u1 Z827 1),(R Z5310 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1752 100),Z6374,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7613,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4351 u27 27) u91 91),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1082,(R (R (R Z5491 u27 27) u91 91) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6876,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u108 Z3103 108)⟩,⟨⟨(R u71 Z367 71),Z4691,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5786 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z7042,Z2334,Z2334⟩,Z3385⟩,⟨⟨(R u78 Z682 78),(R Z4903 u76 76),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1638,Z6054,Z1638,Z1638⟩,⟨(R u121 Z2548 121),(R Z7322 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨(R u84 Z892 84),(R Z5370 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1797 100),Z6502,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7735 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z901 84),(R Z5383 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1848 100),Z6526,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2830,(R Z7746 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4360 u27 27) u91 91) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z5497 u27 27) u91 91),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u108 Z3116 108)⟩,⟨⟨Z387,(R (R (R Z4769 u27 27) u76 76) u91 91),Z387,Z387⟩,⟨Z1322,(R Z5794 u107 107),Z1322,Z1322⟩,⟨(R Z2345 u125 125),(R Z7072 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3422⟩,⟨⟨(R u78 Z687 78),Z5202,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1644,Z6094,Z1644,Z1644⟩,⟨Z2576,(R Z7357 u28 28),Z2576,Z2576⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4194 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),(R (R Z5418 u27 27) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z6654,Z1871,Z1871⟩,⟨Z2884,Z7788,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z290 78),(R Z4459 u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1141 7),(R Z5584 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z6911,Z2071,Z2071⟩,Z3246⟩,⟨⟨Z443,(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107),Z443,Z443⟩,⟨(R (R Z1471 u30 30) u61 61),Z5821,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2412,Z7181,Z2412,Z2412⟩,Z3469⟩,⟨⟨(R u7 Z713 7),Z5229,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),Z6186,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2646,(R Z7447 u28 28),Z2646,Z2646⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4272,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R (R Z5438 u27 27) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z6752,Z1928,Z1928⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z318 71),(R Z4578 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5729 u120 120),Z1182,Z1182⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6968,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3306 126)⟩,⟨⟨Z500,(R Z4858 u76 76),Z500,Z500⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5860 u120 120),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7210,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3521⟩,⟨⟨(R Z782 u14 14),(R Z5289 u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1736 u36 36),(R Z6310 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2667,(R Z7578 u28 28),Z2667,Z2667⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4332 u27 27) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5470 u27 27) u91 91) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z6813,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z340 7),(R Z4639 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),(R Z5760 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7007,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3355⟩,⟨⟨(R Z620 u14 14),(R Z4884 u76 76),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1603 u79 79),Z5994,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2500,(R Z7255 u28 28),Z2500,Z2500⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R (R Z5317 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R Z6410 u28 28),Z1757,Z1757⟩,⟨(R u117 Z2757 117),Z7631,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3983 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z5394 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6546 u28 28),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2843,(R Z7753 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4368 u27 27) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z5502 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4775 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,(R Z5800 u107 107),Z1337,Z1337⟩,⟨(R u126 Z2382 126),(R Z7097 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3428⟩,⟨⟨(R u78 Z692 78),(R (R Z5209 u27 27) u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1651,Z6118,Z1651,Z1651⟩,⟨(R Z2607 u118 118),Z7390,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4211,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z998 84),(R (R Z5423 u27 27) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1897 u53 53),Z6686,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u54 Z2891 54),Z7795,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z296,Z4527,Z296,Z296⟩,⟨(R u7 Z1148 7),(R Z5619 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6920,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3256⟩,⟨⟨(R Z461 u14 14),(R Z4815 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1484,Z5831,Z1484,Z1484⟩,⟨Z2426,Z7191,Z2426,Z2426⟩,Z3475⟩,⟨⟨(R u7 Z720 7),Z5261,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6202,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z7456,Z2655,Z2655⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4303 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1014 84),(R (R Z5454 u27 27) u91 91),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1937,Z6757,Z1937,Z1937⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z325 71),(R Z4590 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R Z5735 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2177 108),Z6979,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3319⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z4868 u76 76) u107 107),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u126 Z1544 126),Z5868,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2481 108),Z7220,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3547⟩,⟨⟨Z804,Z5297,Z804,Z804⟩,⟨(R u100 Z1741 100),Z6330,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7591 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3793⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4339 u27 27) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1062 117),(R (R (R Z5475 u27 27) u91 91) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1990 7),Z6837,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨(R u7 Z344 7),(R Z4663 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z5768,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7021,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u78 Z632 78),(R (R Z4891 u76 76) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1614,Z6010,Z1614,Z1614⟩,⟨(R u57 Z2522 57),Z7273,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3614⟩,⟨⟨Z859,(R (R (R Z5324 u27 27) u91 91) u120 120),Z859,Z859⟩,⟨Z1782,Z6442,Z1782,Z1782⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7688 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4014 u76 76) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z5402,Z910,Z910⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6566 u28 28),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2850,(R Z7762 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z247,Z4399,Z247,Z247⟩,⟨(R Z1126 u118 118),Z5534,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2053 u36 36),Z6896,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z422 65),(R Z4782 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1433,(R (R Z5808 u107 107) u120 120),Z1433,Z1433⟩,⟨(R u126 Z2391 126),(R Z7130 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3437⟩,⟨⟨(R u78 Z699 78),(R (R Z5214 u27 27) u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1655,Z6142,Z1655,Z1655⟩,⟨(R Z2612 u118 118),Z7416,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4223,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5428 u27 27) u91 91) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1903 117),Z6725,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2941 57),Z7830,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4547,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z5708 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z6931,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u78 Z473 78),(R (R Z4823 u76 76) u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1495 u125 125),(R Z5840 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2441,Z7195,Z2441,Z2441⟩,Z3498⟩,⟨⟨Z758,(R Z5268 u107 107),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6226,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z7491 u28 28),Z2659,Z2659⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4314 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),(R (R Z5458 u27 27) u91 91),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1959,Z6780,Z1959,Z1959⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z332 71),(R Z4598 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1208 u20 20),Z5741,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2207,(R Z6992 u28 28),Z2207,Z2207⟩,Z3327⟩,⟨⟨Z548,(R (R (R Z4873 u76 76) u107 107) u120 120),Z548,Z548⟩,⟨Z1557,Z5962,Z1557,Z1557⟩,⟨(R u108 Z2487 108),Z7231,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3563⟩,⟨⟨(R u1 Z817 1),Z5302,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1749 100),Z6358,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u100 Z2695 100),(R Z7596 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3800⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4347 u27 27) u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R (R (R Z5485 u27 27) u91 91) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z6845 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4687,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1282 u91 91),Z5777,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2323,Z7026,Z2323,Z2323⟩,Z3380⟩,⟨⟨(R u78 Z679 78),(R Z4897 u76 76),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1634,Z6030,Z1634,Z1634⟩,⟨(R u121 Z2542 121),Z7290,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R Z887 u20 20),(R Z5364 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,Z6486,Z1791,Z1791⟩,⟨(R (R u117 Z2771 117) u125 125),Z7724,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4039 u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5407,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6634,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u117 Z2865 117),Z7773,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z271 u14 14),Z4419,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1132 7),Z5566,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6903,Z2058,Z2058⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4796 u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5816 u107 107),Z1447,Z1447⟩,⟨Z2402,Z7140,Z2402,Z2402⟩,Z3445⟩,⟨⟨(R u78 Z703 78),(R (R Z5220 u27 27) u91 91),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1659,Z6170,Z1659,Z1659⟩,⟨Z2623,Z7435,Z2623,Z2623⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4254 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1006 84),(R (R Z5433 u27 27) u91 91),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u117 Z1914 117),Z6739,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z314 7),Z4558,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),Z5716,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6953,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u78 Z485 78),(R Z4852 u76 76),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1499 u125 125),(R Z5851 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u79 79) u107 107),Z7200,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,Z3505⟩,⟨⟨Z777,(R Z5277 u107 107),Z777,Z777⟩,⟨Z1729,Z6286,Z1729,Z1729⟩,⟨Z2663,(R Z7528 u28 28),Z2663,Z2663⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4320 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1022 84),(R (R Z5463 u27 27) u91 91),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1974 u118 118),Z6790,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5752,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2214 u44 44),(R Z6999 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3341⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4880 u76 76) u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1588,Z5978,Z1588,Z1588⟩,⟨(R u108 Z2493 108),(R Z7249 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3570⟩,⟨⟨(R u65 Z840 65),(R Z5311 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z6382,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2706 100),Z7615,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4352 u27 27) u91 91),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u54 Z1083 54),(R (R Z5492 u27 27) u91 91),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2012 71),Z6884,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3104⟩,⟨⟨(R u71 Z368 71),(R Z4723 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5787 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z7043 u28 28),Z2336,Z2336⟩,Z3386⟩,⟨⟨(R u78 Z683 78),(R (R Z5193 u27 27) u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1640,Z6058,Z1640,Z1640⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7325,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3641⟩,⟨⟨(R u84 Z894 84),Z5377,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),Z6506,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7736 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R (R Z5387 u107 107) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6530,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2832,(R Z7749 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4362 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5498 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6889,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u1 Z389 1),(R Z4770 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R Z5796 u107 107),Z1326,Z1326⟩,⟨(R Z2346 u125 125),Z7075,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3424⟩,⟨⟨(R u78 Z689 78),(R Z5205 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1646,Z6102,Z1646,Z1646⟩,⟨(R Z2584 u58 58),(R Z7359 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4195 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),(R (R Z5420 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,Z6662,Z1893,Z1893⟩,⟨Z2885,Z7789,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z291 78),Z4515,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1143 7),Z5600,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2074 100),Z6912,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3247⟩,⟨⟨Z454,(R (R (R Z4807 u27 27) u76 76) u91 91),Z454,Z454⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5825 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,Z7183,Z2413,Z2413⟩,Z3470⟩,⟨⟨(R u7 Z714 7),(R Z5232 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6190,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z7448 u28 28),Z2649,Z2649⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4278 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1011 84),(R (R (R Z5440 u27 27) u91 91) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u54 Z1930 54),Z6753,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z319 71),(R Z4579 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,Z5730,Z1184,Z1184⟩,⟨(R (R Z2160 u44 44) u58 58),Z6973,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z514 u27 27),(R Z4862 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1539 126),(R Z5861 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7213,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R u78 Z798 78),Z5291,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1738 u36 36),Z6314,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2668,(R Z7588 u28 28),Z2668,Z2668⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4334 u27 27) u91 91) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5471 u27 27) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),Z6815,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z341 7),Z4643,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z5761,Z1235,Z1235⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7010,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3357⟩,⟨⟨(R Z621 u14 14),(R (R Z4886 u76 76) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1604 u79 79) u91 91),Z5998,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2504,(R Z7256 u28 28),Z2504,Z2504⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5318 u27 27) u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z6418,Z1763,Z1763⟩,⟨(R u117 Z2758 117),(R Z7647 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3990 u27 27) u76 76) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z5396,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6550 u28 28),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R Z2846 u53 53),(R Z7754 u28 28),(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4379,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,(R (R (R Z5506 u27 27) u91 91) u120 120),Z1119,Z1119⟩,⟨Z2038,Z6893,Z2038,Z2038⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z415 65),(R Z4777 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z5802 u107 107),Z1339,Z1339⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7100,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3430⟩,⟨⟨(R u78 Z693 78),(R (R Z5211 u27 27) u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1652,Z6126,Z1652,Z1652⟩,⟨(R Z2608 u118 118),Z7391,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R (R Z5424 u27 27) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1899,Z6702,Z1899,Z1899⟩,⟨(R u54 Z2894 54),Z7796,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u7 Z302 7),Z4531,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R (R Z5622 u107 107) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3257⟩,⟨⟨(R Z462 u14 14),(R Z4816 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1485,(R Z5835 u120 120),Z1485,Z1485⟩,⟨Z2429,(R Z7192 u28 28),Z2429,Z2429⟩,Z3488⟩,⟨⟨(R u7 Z722 7),Z5262,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6206,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z7460,Z2656,Z2656⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4306,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1015 84),(R (R (R Z5455 u27 27) u91 91) u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1940 54),Z6761,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z326 71),(R Z4591 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),Z5737,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2187,Z6981,Z2187,Z2187⟩,Z3321⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4869 u76 76) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5872 u120 120),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2482,Z7222,Z2482,Z2482⟩,Z3548⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5298,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1743,Z6342,Z1743,Z1743⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7592 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3794⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4342 u27 27) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5478 u27 27) u91 91) u107 107) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1992 7),(R Z6839 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071⟩,⟨⟨(R u71 Z361 71),Z4670,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R Z5771 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7022,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u78 Z635 78),(R Z4892 u76 76),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6018,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z7275,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨Z864,(R (R Z5325 u27 27) u91 91),Z864,Z864⟩,⟨(R Z1787 u36 36),Z6446,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7692 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4018 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,Z5403,Z915,Z915⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6594,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u117 Z2862 117),(R Z7766 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4411 u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1127 u118 118),(R Z5539 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2055 u36 36),Z6898,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u65 Z424 65),(R Z4783 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1435 84),(R Z5810 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7132 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3439⟩,⟨⟨(R u78 Z700 78),(R (R Z5215 u27 27) u91 91),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1656,Z6150,Z1656,Z1656⟩,⟨Z2613,Z7418,Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨(R u84 Z1003 84),(R (R Z5429 u27 27) u91 91),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u117 Z1905 117),Z6735,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2947 57),Z7831,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4550,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),Z5710,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z6936 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3261 u125 125)⟩,⟨⟨Z476,(R Z4827 u76 76),Z476,Z476⟩,⟨(R Z1496 u125 125),Z5842,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2449 u79 79) u107 107),Z7196,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3500⟩,⟨⟨Z764,Z5270,Z764,Z764⟩,⟨(R u65 Z1704 65),Z6230,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,(R Z7522 u28 28),Z2660,Z2660⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4315 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),(R (R Z5459 u27 27) u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1963,(R Z6783 u28 28),Z1963,Z1963⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4602 u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1209 84),(R Z5744 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u44 44),(R Z6993 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3328⟩,⟨⟨Z551,(R (R Z4874 u76 76) u107 107),Z551,Z551⟩,⟨(R Z1578 u27 27),Z5966,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2488,Z7241,Z2488,Z2488⟩,Z3564⟩,⟨⟨(R u1 Z823 1),(R Z5304 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1750 100),(R Z6362 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u84 Z2696 84),Z7602,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3818⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4348 u27 27) u91 91),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1077,(R (R Z5486 u27 27) u91 91),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z6846 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4688,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,(R Z5780 u120 120),Z1288,Z1288⟩,⟨Z2330,Z7035,Z2330,Z2330⟩,Z3382⟩,⟨⟨(R u78 Z680 78),(R (R Z4901 u76 76) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1635,Z6034,Z1635,Z1635⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7294,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3632⟩,⟨⟨(R Z888 u20 20),Z5366,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1792 100),(R Z6494 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7730,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4043 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5409 u120 120),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u100 Z1863 100),Z6642,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u117 Z2866 117),Z7774,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z287 78),Z4425,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1135 7),(R Z5569 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2061 100),Z6905,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4799 u27 27) u76 76) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z5817,Z1461,Z1461⟩,⟨Z2404,Z7144,Z2404,Z2404⟩,Z3446⟩,⟨⟨(R u78 Z704 78),(R (R Z5221 u27 27) u91 91),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u1 Z1663 1),Z6174,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,(R Z7444 u28 28),Z2629,Z2629⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4255 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,Z6745,Z1919,Z1919⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z315 7),Z4566,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5719 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),(R Z6961 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z490 u76 76),(R Z4853 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1530 126),Z5852,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2453 u79 79) u107 107),Z7201,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,Z3506⟩,⟨⟨Z778,(R Z5280 u107 107),Z778,Z778⟩,⟨Z1730,Z6294,Z1730,Z1730⟩,⟨Z2664,(R Z7529 u28 28),Z2664,Z2664⟩,Z3758⟩⟩,⟨⟨⟨Z87,(R (R Z4326 u27 27) u91 91),Z87,Z87⟩,⟨Z1023,(R (R (R Z5464 u27 27) u91 91) u107 107),Z1023,Z1023⟩,⟨(R Z1975 u118 118),Z6791,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z337 7),(R Z4618 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),(R Z5753 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7002,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3351⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4881 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1594,Z5982,Z1594,Z1594⟩,⟨(R u108 Z2497 108),(R Z7250 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3589⟩,⟨⟨(R u65 Z843 65),(R (R Z5313 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),Z6394,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u84 Z2707 84),Z7620,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3825⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z4357 u27 27) u91 91) u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1088,(R (R Z5493 u27 27) u91 91),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6885,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z369 71),(R Z4724 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5790 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z7046,Z2339,Z2339⟩,Z3388⟩,⟨⟨(R u78 Z684 78),Z5197,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1641,(R Z6062 u28 28),Z1641,Z1641⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7329,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3642⟩,⟨⟨Z895,(R Z5379 u120 120),Z895,Z895⟩,⟨(R u100 Z1845 100),Z6510,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7739 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28423 ok28423)
