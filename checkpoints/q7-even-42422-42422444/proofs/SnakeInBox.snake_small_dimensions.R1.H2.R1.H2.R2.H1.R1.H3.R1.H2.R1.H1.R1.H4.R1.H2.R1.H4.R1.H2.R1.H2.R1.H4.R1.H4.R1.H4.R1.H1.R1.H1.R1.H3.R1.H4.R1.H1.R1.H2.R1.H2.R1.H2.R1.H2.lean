import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s27374 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128649974185995) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 136354475507832) (lf 11611185285) (lf 11611185285)) (node (lf 1026930679425286276) (lf 1103475377931894816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194319) (lf 7305793448880598712356) (lf 16175194319) (lf 16175194319))) (node (node (lf 1663115) (lf 1116991672963498036) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 1117015864970772532) (lf 130303739125901) (lf 130303739125901)) (node (lf 15839346828) (lf 82468740972552) (lf 15839346828) (lf 15839346828)) (lf 2105589)) (node (node (lf 1677893651) (lf 15034171527) (lf 1677893651) (lf 1677893651)) (node (lf 819754100241744018) (lf 8855337980866691924032) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622509769) (lf 6051198665889813790732) (lf 123709622509769) (lf 123709622509769)) (lf 3195173)) (node (node (lf 2214846487) (lf 123158724673560) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1080990369036763238) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 972858889278717972) (lf 61029808136231) (lf 61029808136231)) (lf 3359063))) (node (node (node (lf 1138823) (lf 109961632899144) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1008916279237083180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 1103512761730449446) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507124990128) (lf 7453340380972290916390) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 8486466144289054965814) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 765702099425329160) (lf 62127843434569) (lf 62127843434569)) (lf 2105569)) (node (node (lf 84022336846697872777953286) (lf 136354475368568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680295) (lf 8855473088855513284672) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101255887) (lf 6493947545257412608012) (lf 15101255887) (lf 15101255887)) (lf 3178801)) (node (node (lf 35736342749209) (lf 131956428636184) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028272) (lf 9150621013826612281444) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040457) (lf 747680006884605974) (lf 6913040457) (lf 6913040457)) (lf 3162479))) (node (node (node (lf 1409392645) (lf 819749699241558060) (lf 1409392645) (lf 1409392645)) (node (lf 12349391012) (lf 9150611975841031946284) (lf 12349391012) (lf 12349391012)) (node (lf 4899528713) (lf 1103500669249847366) (lf 4899528713) (lf 4899528713)) (node (lf 1859795) (lf 7453340386469849055280) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 131950724382778) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 9150611981338590085174) (lf 1450033) (lf 1450033)) (node (lf 729157) (lf 882798990016725000) (lf 729157) (lf 729157)) (lf 3383707)) (node (node (lf 48930482233367) (lf 1117021359777448042) (lf 48930482233367) (lf 48930482233367)) (node (lf 100617327796375) (lf 1080987069293920328) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181475939) (lf 891789697402585100) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 8265006124671624773776) (lf 1080962877085319220) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695649) (lf 134703462531080) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407411962059) (lf 6493992588950267789338) (lf 131407411962059) (lf 131407411962059)) (lf 3506553))) (node (node (node (lf 1368199) (lf 900818890849321012) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438154) (lf 981894682009731124) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14497161412) (lf 747678904554258440) (lf 14497161412) (lf 14497161412)) (lf 16712130775)) (node (node (lf 96767761850508) (lf 1035937874786959432) (lf 96767761850508) (lf 96767761850508)) (node (lf 132503030833297) (lf 136354072559674) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134423) (lf 891817184522125320) (lf 14430134423) (lf 14430134423)) (lf 3293455)) (node (node (lf 981871590588432522) (lf 1080962874132037656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 1035951073959657558) (lf 16711622837) (lf 16711622837)) (node (lf 6778560549) (lf 7969687075554907602964) (lf 6778560549) (lf 6778560549)) (lf 3260743)) (node (node (lf 12013887651) (lf 123158725361736) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 134702523645972) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 7305766425083811184672) (lf 1941733) (lf 1941733)) (lf 100064618266648)))) (node (node (node (node (lf 155659) (lf 136348502523928) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 1080990364876013670) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 134700912476192) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411994799) (lf 828755801064947750) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9887652990688889487364) (lf 900819990360948790) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 8855473082258443518004) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 765696601867108360) (lf 5436465227) (lf 5436465227)) (lf 2007229)) (node (node (lf 10182836929063844724740) (lf 126458467762187) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1387137825643986964) (lf 123159933616192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867454570696) (lf 828743704692031500) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227943)) (node (node (lf 4228112407) (lf 123159664312344) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 1035953273654001764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805726941383) (lf 6493974572352735019030) (lf 135805726941383) (lf 135805726941383)) (lf 3514795))) (node (node (node (lf 1204363) (lf 14631010443) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 123159933452332) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093574) (lf 1103500667370799146) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 974899) (lf 7453277332776530870314) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 109960223064122) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 1026940574022533174) (lf 7449468967) (lf 7449468967)) (node (lf 1513271052884049936) (lf 1071946878649925640) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 17249018049)) (node (node (lf 84023517546408279781031942) (lf 1080989262411497483) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 8486466154184659615816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794263) (lf 7969732107153134878732) (lf 1794263) (lf 1794263)) (lf 3326257)) (node (node (lf 1297071879269629968) (lf 1117018059967332376) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691421881) (lf 9150666050922397696102) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121098341) (lf 855785094336987158) (lf 8121098341) (lf 8121098341)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 864785695783780396) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 7379517383576880857140) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973286981) (lf 738667307118723080) (lf 5973286981) (lf 5973286981)) (node (lf 2040053) (lf 107764488208452) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 119859653435456) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 963880277192015930) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531272257321074708) (lf 1071950177184858120) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3260681)) (node (node (lf 48930482233353) (lf 109961632350232) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925142) (lf 9150611991234194735176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 6493929535256949604372) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 2617548835) (lf 123157517402166) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545760) (lf 134706147213320) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1071986469458690250) (lf 7010510430214329516058) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 123157383012404) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 9150485879449511854132) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 855765297221763080) (lf 15772278987) (lf 15772278987)) (lf 2023607)) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 131956428636218) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16577650839) (lf 909834881834975240) (lf 16577650839) (lf 16577650839)) (lf 3227927)) (node (node (lf 103914386186381) (lf 1035927976698888216) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576115739) (lf 8855464093750886432854) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099008066820260004) (lf 828750302298767380) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195211)) (node (node (lf 55528894275619) (lf 119861130002518) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 1103466581167652886) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 6272640672762163413028) (lf 62129856929895) (lf 62129856929895)) (lf 105557411430411)))) (node (node (node (node (lf 548883) (lf 94568470110252) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 981883686356418604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 134702523777060) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911023) (lf 855785095410728998) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 123157517262902) (lf 10537246853) (lf 10537246853)) (node (lf 8707709976289488486540) (lf 123157516599350) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 909811792090447880) (lf 7449731147) (lf 7449731147)) (lf 17248936127)) (node (node (lf 85771907383428) (lf 136354072559627) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916265447573) (lf 1117012567241195584) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354476007624) (lf 7453151215494289850380) (lf 136354476007624) (lf 136354476007624)) (lf 3162411)) (node (node (lf 1319071) (lf 15034171416) (lf 1319071) (lf 1319071)) (node (lf 12953575607) (lf 1053968771675144294) (lf 12953575607) (lf 12953575607)) (node (lf 1108016365720846534) (lf 7969714098252183502870) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178857))) (node (node (node (lf 1597587) (lf 126454307315814) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1080983768879988780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 134703463465030) (lf 48933166964805) (lf 48933166964805)) (node (lf 1666396739890462770) (lf 7305766430581369323562) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302667) (lf 15033491514) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 1117012566570106934) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 882796790993436680) (lf 5839151123) (lf 5839151123)) (lf 3187075)) (node (node (lf 963857191810515078) (lf 1117018061242564708) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107957927) (lf 1026940575230492744) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761439) (lf 6494019602851450667020) (lf 1761439) (lf 1761439)) (lf 3424565)) (node (node (lf 123708011454623) (lf 1117024657037197336) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 134700912082952) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621357445350457416) (lf 972878684648833046) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3424627))) (node (node (node (lf 13221798021) (lf 1035922481624170540) (lf 13221798021) (lf 13221798021)) (node (lf 58827831861283) (lf 900818886352912436) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852041) (lf 855760899175186440) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147495) (lf 1071965575314260038) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1116998270033264704) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 1080973869248479290) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419557713788998) (lf 96762392346632) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3195149)) (node (node (lf 10404224882845061103626) (lf 126454307012632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288719541) (lf 8855491107652069310536) (lf 106115288719541) (lf 106115288719541)) (node (lf 15772475619) (lf 675621313334919188) (lf 15772475619) (lf 15772475619)) (lf 3408193)) (node (node (lf 6644097059) (lf 109961632350266) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 1103478675124649996) (lf 1597507) (lf 1597507)) (node (lf 1071985919098699946) (lf 972878684917268506) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 136348502523915))) (node (node (node (lf 1138699) (lf 1026919680415924276) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 1035947773143072820) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 693636807732150280) (lf 129207314768067) (lf 129207314768067)) (lf 2039929)) (node (node (lf 14161191059) (lf 1026938371845161046) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1117018059967332410) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 909835981346619400) (lf 8120901719) (lf 8120901719)) (lf 3195163)) (node (node (lf 103914386137229) (lf 15032860696) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414162721943142426) (lf 126458871365734) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 828753600833699860) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 10773348927598900822020) (lf 125358956576868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940559313576148996) (lf 1103475377260806166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110620845065368920025317422) (lf 7010528450110397169700) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 15033491480)))) (node (node (node (node (lf 1138821) (lf 100066028249142) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1008906383632285740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486189767) (lf 1103512761596231716) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856716849) (lf 101166210482214) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 1035927979182309430) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 1008916279908171830) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 891800691847462920) (lf 16040714443) (lf 16040714443)) (lf 1958079)) (node (node (lf 47830433718291) (lf 126458870415371) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 1080987068757049408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410617757850) (lf 6272568601973985820684) (lf 120410617757850) (lf 120410617757850)) (lf 3375405)) (node (node (lf 12819095703) (lf 136354072559640) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 1117021365481701482) (lf 12819292319) (lf 12819292319)) (node (lf 1108016365720617126) (lf 7305649325995941199894) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359083))) (node (node (node (lf 872488965) (lf 136349911810059) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 1053965469650599980) (lf 12416589989) (lf 12416589989)) (node (lf 5436416071) (lf 134702925742142) (lf 5436416071) (lf 5436416071)) (node (lf 2007219) (lf 8781541985277836836906) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 125353654517818) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 1080987068085960758) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1071947978161569800) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 18143619768341) (lf 1117019160485757030) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 1117012567778066504) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345441441) (lf 7969759128750899150860) (lf 141302345441441) (lf 141302345441441)) (lf 3408183)) (node (node (lf 123708011454609) (lf 119858848301108) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 134701985955848) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098570) (lf 891795194960723990) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))) (node (node (node (lf 188423) (lf 819754097288069172) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 7379562419573154644020) (lf 129204227498147) (lf 129204227498147)) (node (lf 118760746303684) (lf 1071933684510195720) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986798647) (lf 891820483728162884) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 123158725189704) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 15034171450) (lf 11879686289) (lf 11879686289)) (node (lf 14564384967) (lf 111063023042568) (lf 14564384967) (lf 14564384967)) (lf 3162383)) (node (node (lf 120407060603027) (lf 123156845395992) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 1035947775424774230) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442787) (lf 6272586620770541846548) (lf 15772442787) (lf 15772442787)) (lf 3195205)) (node (node (lf 15235063971) (lf 123158188490816) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1103469879568367636) (lf 13356277955) (lf 13356277955)) (node (lf 15906726061) (lf 747685504442744864) (lf 15906726061) (lf 15906726061)) (lf 94567060045848))) (node (node (node (lf 614411) (lf 1080962874132037643) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 1026943872423198772) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906463885) (lf 101165136265224) (lf 15906463885) (lf 15906463885)) (lf 1153058410315284696)) (node (node (lf 12013756563) (lf 1080981567373705302) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 981894682815037504) (lf 12148170915) (lf 12148170915)) (node (lf 8120901705) (lf 118753162035208) (lf 8120901705) (lf 8120901705)) (lf 3326235)) (node (node (lf 846763051944411276) (lf 123158187737112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 1035953273251348580) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 972878684514615316) (lf 7449927719) (lf 7449927719)) (lf 3375445)) (node (node (lf 99517413499043) (lf 125359359230052) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 1103490770423824406) (lf 15369576645) (lf 15369576645)) (node (lf 16175194347) (lf 8781415881189735350308) (lf 16175194347) (lf 16175194347)) (lf 125353654517784))))) (node (node (node (node (node (lf 155653) (lf 131950455947288) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 1035953269090599012) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 1103478676466827296) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 882795692287361060) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 100064886734902) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8486529193584326639668) (lf 97318390243469) (lf 97318390243469)) (node (lf 129755929673868) (lf 972859988789870600) (lf 129755929673868) (lf 129755929673868)) (lf 2105581)) (node (node (lf 1677893637) (lf 15034171531) (lf 1677893637) (lf 1677893637)) (node (lf 1482805) (lf 9150485886046581620800) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 6124985642184786214924) (lf 136904298930391) (lf 136904298930391)) (lf 3227941)) (node (node (lf 4228128799) (lf 1035937872303685656) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 1117019166055792742) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526599) (lf 6051225692985136201750) (lf 131407143526599) (lf 131407143526599)) (lf 3408215))) (node (node (node (lf 1204359) (lf 117658214260822) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 8486403088396713525292) (lf 12282290339) (lf 12282290339)) (node (lf 7896134315035445444742) (lf 1103478677137915946) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153054011731837104) (lf 891803991053746214) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647215) (lf 1116992771199516683) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 8855401025763917086774) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252492816) (lf 792723697592205320) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2105537)) (node (node (lf 84023517438318590189256710) (lf 1035953267681312868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 9150666030031676768320) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843415) (lf 6272631652368769122316) (lf 1843415) (lf 1843415)) (lf 3211569)) (node (node (lf 35736342700049) (lf 136354475212824) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028256) (lf 9150639028225121796196) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121098343) (lf 6494019608349008805910) (lf 8121098343) (lf 8121098343)) (lf 3244399))) (node (node (node (lf 2483134469) (lf 819749699509993516) (lf 2483134469) (lf 2483134469)) (node (lf 12349472934) (lf 8855473077860397006892) (lf 12349472934) (lf 12349472934)) (node (lf 48933703852101) (lf 1103512763877933126) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859763) (lf 891809488611885104) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 136347495383051) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 8855473083357955145782) (lf 62126769446957) (lf 62126769446957)) (node (lf 729109) (lf 891806189405683720) (lf 729109) (lf 729109)) (lf 3178761)) (node (node (lf 48929945346057) (lf 1117024657037197319) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 1117015866312949832) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 5903633724897170210836) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 1008911880453079184) (lf 1116991674104348724) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197630113) (lf 134703730999304) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407411962027) (lf 828752501724708890) (lf 131407411962027) (lf 131407411962027)) (lf 3539321))) (node (node (node (lf 1630343) (lf 963869285364187188) (lf 1630343) (lf 1630343)) (node (lf 1053936882281627786) (lf 1008916279773954100) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 765693303332175880) (lf 1663051) (lf 1663051)) (lf 16712130743)) (node (node (lf 1204243) (lf 1080973870792310856) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 125359358771258) (lf 12953460881) (lf 12953460881)) (node (lf 118211661586583) (lf 909831583300042760) (lf 118211661586583) (lf 118211661586583)) (lf 3326223)) (node (node (lf 88521223397525) (lf 963870381587218456) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 1080987070233444438) (lf 16711688377) (lf 16711688377)) (node (lf 1603336999258325028) (lf 6125039689778361270292) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293511)) (node (node (lf 15235113123) (lf 1035937875927810120) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 1103486372243030036) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 7305793446681575456800) (lf 15906676909) (lf 15906676909)) (lf 9060171800)))) (node (node (node (node (lf 286731) (lf 136347495104523) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 1117019161895043174) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 1103473179177041956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 7010528451209908797478) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293082253) (lf 963870384875814966) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 9150620987438333214772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 792718200033984520) (lf 5436465223) (lf 5436465223)) (lf 1941693)) (node (node (lf 99516339626131) (lf 128657491320938) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 1026940574693621824) (lf 169328347742228) (lf 169328347742228)) (node (lf 123159866687688) (lf 7010429357724455305228) (lf 123159866687688) (lf 123159866687688)) (lf 3260711)) (node (node (lf 10805829787) (lf 1026938369496236056) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 1053967672163516516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805726941351) (lf 828750302432985110) (lf 135805726941351) (lf 135805726941351)) (lf 3391845))) (node (node (node (lf 1335435) (lf 15033663627) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 1026940573351444524) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 134702523875376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811091) (lf 7969786166841337839658) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 109960491499578) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1035947773277290550) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 765703198936973320) (lf 1728595) (lf 1728595)) (lf 17248952545)) (node (node (lf 100615985488019) (lf 1080989264223535204) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 8855401035659521736776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794255) (lf 6272640659568023879692) (lf 1794255) (lf 1794255)) (lf 3195187)) (node (node (lf 10625612834976808763408) (lf 1080990361923141656) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691421873) (lf 134699569741832) (lf 106115691421873) (lf 106115691421873)) (node (lf 7584129097) (lf 882806692101259286) (lf 7584129097) (lf 7584129097)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 900814492534374444) (lf 13221601413) (lf 13221601413)) (node (lf 32438613270563) (lf 981884786404933684) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166948361) (lf 747674506507681800) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 972885284000301124) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 123158188318784) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333661712) (lf 119860189790266) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1761367) (lf 855780690384781320) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 10330573015638421454868) (lf 14631010328) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 8634112164368642523208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 828744804740546580) (lf 15772459235) (lf 15772459235)) (lf 3309887)) (node (node (lf 2885984291) (lf 1026920781068402742) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595480224) (lf 1103463281961631756) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1071986469458690218) (lf 6494019610548032061466) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 123157382332427) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 8855401024664405458996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 891794094777597960) (lf 14698504387) (lf 14698504387)) (lf 16577781975)) (node (node (lf 10134659219) (lf 119861129830486) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 136354475212858) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 107757508788232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 88521223348365) (lf 1080963973643681816) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 8855473100950141190230) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099004218327990436) (lf 7010483405318030360596) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244363)) (node (node (lf 55528894341157) (lf 123159664885846) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1103469879702585366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929871) (lf 828753601907441700) (lf 62129856929871) (lf 62129856929871)) (lf 109960223064088)))) (node (node (node (node (lf 548899) (lf 98966516588596) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1008905284120641580) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1103486373316771876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855513644349823500462) (lf 882806693175001126) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11610988677) (lf 1026920777309929483) (lf 11610988677) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 981890284097372214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 747685501624123400) (lf 7449731143) (lf 7449731143)) (lf 2105535)) (node (node (lf 98966516703378) (lf 136354072715384) (lf 98966516703378) (lf 98966516703378)) (node (lf 101716973625493) (lf 1026943873228505152) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569931) (lf 666609716033650700) (lf 14698569931) (lf 14698569931)) (lf 3195179)) (node (node (lf 10671579287) (lf 125358956118040) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 1080990369439416422) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846502) (lf 8781370837496880168982) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3228009))) (node (node (node (lf 1597603) (lf 128653330571370) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 1117012565899018284) (lf 11879637157) (lf 11879637157)) (node (lf 4899528773) (lf 134703731900490) (lf 4899528773) (lf 4899528773)) (node (lf 2023669) (lf 7453340383171314171946) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 15033524282) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 1026943872557416502) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 891803990382395400) (lf 14698602707) (lf 14698602707)) (lf 3195139)) (node (node (lf 963870385950048390) (lf 1053968765970890854) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 1035947774485250120) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008926177661403294) (lf 7010528436916257636364) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3473717)) (node (node (lf 106113677893777) (lf 119858311430188) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 134701180551176) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361844068073544) (lf 7305766419586253045782) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3506547))) (node (node (node (lf 882795696851353733) (lf 1080958476085461003) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90067113590792198824411146) (lf 119858847498292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436416009) (lf 891789696731021320) (lf 5436416009) (lf 5436416009)) (node (lf 8121147479) (lf 118759604551760) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 963880280480464968) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 1117002666804314170) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419557713788950) (lf 1071953475719790600) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244301)) (node (node (lf 1270031589404983306) (lf 131951865233432) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416639157) (lf 9150666034429723279432) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 7969669061156398088212) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 11208532131) (lf 14631010362) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1103490769752735756) (lf 4765294659) (lf 4765294659)) (node (lf 16175177963) (lf 6125057710773940551712) (lf 16175177963) (lf 16175177963)) (lf 10470088728))) (node (node (node (lf 106507) (lf 1035926879402246196) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 1053962171652587572) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 747680004065902600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 206716307161176)) (node (node (lf 10403111059) (lf 1026938372113596502) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 1080990361923141690) (lf 3691405347) (lf 3691405347)) (node (lf 5973401625) (lf 108857020432392) (lf 5973401625) (lf 5973401625)) (lf 3244315)) (node (node (lf 720662262378037388) (lf 131948912001048) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559221) (lf 128657894621290) (lf 12953559221) (lf 12953559221)) (node (lf 6913024071) (lf 7969741118750436147220) (lf 6913024071) (lf 6913024071)) (lf 3244369)) (node (node (lf 11611185315) (lf 126458468204646) (lf 11611185315) (lf 11611185315)) (node (lf 13490495683) (lf 1103478675795738646) (lf 13490495683) (lf 13490495683)) (node (lf 13503521126143666798638) (lf 7305676355290286866468) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 15033524248)))) (node (node (node (node (lf 1204357) (lf 10469457931) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 123156845510700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 134702523793446) (lf 127008023060679) (lf 127008023060679)) (node (lf 7583965233) (lf 972878685722574886) (lf 7583965233) (lf 7583965233))) (node (node (lf 647185) (lf 1080963975187660854) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 8486403093894271664182) (lf 3288719399) (lf 3288719399)) (node (lf 1695943) (lf 87966299193352) (lf 1695943) (lf 1695943)) (lf 140753999085758)) (node (node (lf 30238650343447) (lf 128657893974122) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 1117015865776078912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101288663) (lf 828744804203675660) (lf 15101288663) (lf 15101288663)) (lf 3440941)) (node (node (lf 1302679) (lf 125359358771224) (lf 1302679) (lf 1302679)) (node (lf 864796144030826654) (lf 1117024664016584816) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870067985174806694) (lf 828753600967917590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 136349911965816) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 1080987067414872108) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453641) (lf 1103490773510832196) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023651) (lf 8781559999676346351658) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 126453166161978) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 1117015865104990262) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 792726996127137800) (lf 14698569875) (lf 14698569875)) (lf 3449251)) (node (node (lf 13745439023113) (lf 1117019160754192486) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 1026943873765376072) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589619360) (lf 8781415867995595816972) (lf 140752589619360) (lf 140752589619360)) (lf 3424567)) (node (node (lf 864779649745649808) (lf 123157383184436) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557105825) (lf 16443179016) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545429098538) (lf 6051252716781923729434) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408249))) (node (node (node (lf 319495) (lf 819754091852234763) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 981890283963154484) (lf 129204361715875) (lf 129204361715875)) (node (lf 13490503876) (lf 675621309442588680) (lf 13490503876) (lf 13490503876)) (node (lf 7986667575) (lf 7969885260326791331908) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 1026930675263766600) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 125358956118074) (lf 16174686381) (lf 16174686381)) (node (lf 14564384919) (lf 12348686344) (lf 14564384919) (lf 14564384919)) (lf 3211535)) (node (node (lf 711654513434574986) (lf 1080958476085461016) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 16711622839) (lf 1080983771698561110) (lf 16711622839) (lf 16711622839)) (node (lf 8634112179769926238370) (lf 7010456383720266088468) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439)) (node (node (lf 11476983971) (lf 1080969474155085888) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1103472078591655956) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 855785095008075808) (lf 16175177957) (lf 16175177957)) (lf 94560952975371))) (node (node (node (lf 1155211) (lf 1080962875944468532) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 1035951071677956148) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906414733) (lf 855766396733407240) (lf 15906414733) (lf 15906414733)) (lf 1153058410315284664)) (node (node (lf 14161240211) (lf 1080981567642140758) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1008916280579260480) (lf 12148170899) (lf 12148170899)) (node (lf 5973286937) (lf 5534689831825006821388) (lf 5973286937) (lf 5973286937)) (lf 3178785)) (node (node (lf 846764701413179532) (lf 1116998268757737496) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685058205) (lf 1053967671760863332) (lf 12685058205) (lf 12685058205)) (node (lf 7986798663) (lf 7969849205141493235732) (lf 7986798663) (lf 7986798663)) (lf 3391829)) (node (node (lf 125905692565667) (lf 126458870857830) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495621) (lf 1103492969447112726) (lf 13490495621) (lf 13490495621)) (node (lf 132507192090799) (lf 7010555471708161441828) (lf 132507192090799) (lf 132507192090799)) (lf 126452897726488))))) (node (node (node (node (node (lf 286725) (lf 131948911722507) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 1080989265364385892) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 134702523744288) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943847) (lf 891802891542118436) (lf 16040943847) (lf 16040943847))) (node (node (lf 9887652990688889487364) (lf 864791188308672523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 8855464075059188760628) (lf 130304007577741) (lf 130304007577741)) (node (lf 15839297676) (lf 1071939182068416520) (lf 15839297676) (lf 15839297676)) (lf 2105533)) (node (node (lf 3556974613) (lf 125358956118027) (lf 3556974613) (lf 3556974613)) (node (lf 169328347856932) (lf 981902379396546624) (lf 169328347856932) (lf 169328347856932)) (node (lf 136903762043081) (lf 6272559594774731063308) (lf 136903762043081) (lf 136903762043081)) (lf 3162407)) (node (node (lf 2080595991) (lf 1080973869248479256) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244511) (lf 1117021365079048298) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407143526567) (lf 6272586621870053474326) (lf 131407143526567) (lf 131407143526567)) (lf 3490135))) (node (node (node (lf 1335431) (lf 117658214293590) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 8855337969871575646252) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1103490771766001706) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140753663541424) (lf 7010555475006696325162) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9150548930943806783542) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540187664) (lf 855774093314916360) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17249018097)) (node (node (lf 84023517546404981246148614) (lf 1035953267949748324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437260579116744491030) (lf 981902379933417544) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843407) (lf 7010501415318493364236) (lf 1843407) (lf 1843407)) (lf 3244337)) (node (node (lf 10625612834976808763408) (lf 1035953265466703896) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1441187619047604256) (lf 9150666049822886068324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7584145481) (lf 7969759134248457289750) (lf 7584145481) (lf 7584145481)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 94561892663307) (lf 4630618117) (lf 4630618117)) (node (lf 12349472932) (lf 9150620983040286703660) (lf 12349472932) (lf 12349472932)) (node (lf 5436416069) (lf 134706147213392) (lf 5436416069) (lf 5436416069)) (node (lf 1728691) (lf 972881985465417790) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 136348770959418) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 123158187737146) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973254165) (lf 909820588183601160) (lf 5973254165) (lf 5973254165)) (lf 3211529)) (node (node (lf 18143619751945) (lf 1117024658043895920) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 8486529204579442917448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913024067) (lf 6124994653782087483412) (lf 6913024067) (lf 6913024067)) (lf 3473723)) (node (node (lf 1008911880453062800) (lf 900819991501799478) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7121298999747529801888) (lf 16442327048) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407411765419) (lf 6272640667264605274138) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 119858848129076) (lf 40133852209157) (lf 40133852209157)) (node (lf 1053937981793255562) (lf 8486403092794760036404) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1486230763019452426) (lf 792714901499052040) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2023655)) (node (node (lf 1543675923) (lf 1080973871060746312) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 126458870415418) (lf 16174817457) (lf 16174817457)) (node (lf 16577650887) (lf 104458973855752) (lf 16577650887) (lf 16577650887)) (lf 3195157)) (node (node (lf 88521223397517) (lf 119858981683224) (lf 88521223397517) (lf 88521223397517)) (node (lf 1116998273120780468) (lf 1117015867252473942) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 125909316706469) (lf 6272613642368306118676) (lf 125909316706469) (lf 125909316706469)) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 1080973872201597000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 134700107169812) (lf 15235342531) (lf 15235342531)) (node (lf 1941677) (lf 882793493264105504) (lf 1941677) (lf 1941677)) (lf 3892510731)))) (node (node (node (node (lf 548875) (lf 136348770959384) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 1117024659453182064) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1103475378200330276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 8781415882289246978086) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 119858982346806) (lf 10537279629) (lf 10537279629)) (node (lf 8707709976289488486564) (lf 9150666023434607001652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 855768595756695560) (lf 7449747535) (lf 7449747535)) (lf 140753864851644)) (node (node (lf 99516339626117) (lf 131956026204272) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 1035947773948379200) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354476007638) (lf 7231790286609372577804) (lf 136354476007638) (lf 136354476007638)) (lf 3309863)) (node (node (lf 10805829783) (lf 1080981565829988376) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 1080989269927788644) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143297191) (lf 7010483406417541988374) (lf 131407143297191) (lf 131407143297191)) (lf 3457381))) (node (node (node (lf 1597579) (lf 125354795688036) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 1035947772606201900) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 134701986218032) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 8781442906086034505770) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 117656804573242) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1053962171786805302) (lf 11879702699) (lf 11879702699)) (node (lf 712787) (lf 101166210138120) (lf 712787) (lf 712787)) (lf 17248952513)) (node (node (lf 118209782145171) (lf 1117018060974129252) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503480342) (lf 9150548940839411433544) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794207) (lf 828753600296828940) (lf 1794207) (lf 1794207)) (lf 3375413)) (node (node (lf 106113677910173) (lf 1080992560946429976) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421857) (lf 134700106678280) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121000009) (lf 891813891356016662) (lf 8121000009) (lf 8121000009)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 963864887586111532) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 1008906384169156660) (lf 58827831877675) (lf 58827831877675)) (node (lf 4899512329) (lf 765688905285599240) (lf 4899512329) (lf 4899512329)) (node (lf 2007221) (lf 108863999836230) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 1026926274868150283) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 123158724673594) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 891809487940616200) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 10330573015638421438472) (lf 15033663512) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653869361651826838) (lf 8855473093253559795784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 7010438369321756573716) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 2886000675) (lf 1035927980323160118) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933327044768) (lf 1103472078054785036) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071986469458493610) (lf 7010528444612839030810) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 10470088715))) (node (node (node (lf 9740205143286557491204) (lf 123157383045172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 123159933517876) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246211) (lf 81369229328392) (lf 15772246211) (lf 15772246211)) (lf 16577781943)) (node (node (lf 10403094675) (lf 119861129863254) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1035953265466703930) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 972885277557686280) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 103914654638229) (lf 1116992771199516696) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414164371814629418) (lf 9150666042126304673878) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003074083391570215076) (lf 7305631310497920057364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342667)) (node (node (lf 55528894275589) (lf 1080981568782991446) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 1103472078725873686) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 7010510435711887654948) (lf 62129856897071) (lf 62129856897071)) (lf 117656804573208)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966516621364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 8486313016404165951532) (lf 56628540137507) (lf 56628540137507)) (node (lf 113812943986883) (lf 1103490771363348516) (lf 113812943986883) (lf 113812943986883)) (node (lf 7584211025) (lf 891813892429758502) (lf 7584211025) (lf 7584211025))) (node (node (lf 11611119757) (lf 1026920779927552054) (lf 11611119757) (lf 11611119757)) (node (lf 8707709976289488437388) (lf 1008911881861595190) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 792721498568917000) (lf 13893198023) (lf 13893198023)) (lf 2023663)) (node (node (lf 98966046916740) (lf 125359359058020) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 1035951072483262528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569883) (lf 7969660049559096819724) (lf 14698569883) (lf 14698569883)) (lf 3244331)) (node (node (lf 12819095707) (lf 128657491050520) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 1117019166458445926) (lf 12953575583) (lf 12953575583)) (node (lf 1071983720075411622) (lf 6125057705276382412822) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 131951865454704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 1026943871886327852) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 16443179088) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 8781532978078582079530) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 125353386082362) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1035951071812173878) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 909818389160312840) (lf 14430134467) (lf 14430134467)) (lf 3252619)) (node (node (lf 963870386419851398) (lf 1080990363466727526) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091751) (lf 1053962172994764872) (lf 105015777091751) (lf 105015777091751)) (node (lf 17248821465) (lf 7305676342096147333132) (lf 17248821465) (lf 17248821465)) (lf 3522869)) (node (node (lf 123705863938193) (lf 123156846313516) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744817) (lf 134701314785288) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 7305793441184017317910) (lf 1925227) (lf 1925227)) (lf 3539315))) (node (node (node (lf 1105927) (lf 1116987273641295883) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 123157382381620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286921) (lf 909804095508938760) (lf 5973286921) (lf 5973286921)) (node (lf 8121147447) (lf 1071975470918910040) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 119860190306376) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 119861129429050) (lf 16174686383) (lf 16174686383)) (node (lf 14564384979) (lf 107764488110088) (lf 14564384979) (lf 14564384979)) (lf 3260685)) (node (node (lf 10404224882845061103626) (lf 136349911810072) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614297269) (lf 123159933796438) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504007331) (lf 5903651739295679725588) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 11476967587) (lf 15033663546) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 134699570298892) (lf 5033730115) (lf 5033730115)) (node (lf 15906726117) (lf 828753601639006240) (lf 15906726117) (lf 15906726117)) (lf 10469179403))) (node (node (node (lf 221195) (lf 1035926879670681652) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 1080983769416859700) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906463941) (lf 765694402843820040) (lf 15906463941) (lf 15906463941)) (lf 136905775325369)) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 12013723795) (lf 12013723795)) (node (lf 92484965266054652776169490) (lf 1117024657037197370) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106505241) (lf 972886377069330440) (lf 48934106505241) (lf 48934106505241)) (lf 3277083)) (node (node (lf 846764701413228692) (lf 136347495383064) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559213) (lf 131956429504624) (lf 12953559213) (lf 12953559213)) (node (lf 6913024039) (lf 7969759133148945661972) (lf 6913024039) (lf 6913024039)) (lf 3293521)) (node (node (lf 12148056227) (lf 131956026343536) (lf 12148056227) (lf 12148056227)) (node (lf 125907571876035) (lf 134702523662358) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503521126143398363182) (lf 7453250307880231714852) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 125353386082328)))) (node (node (node (node (lf 1335429) (lf 10470121530) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 1008911881190506540) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007486173379) (lf 1103490771497566246) (lf 127007486173379) (lf 127007486173379)) (node (lf 140753663541484) (lf 1071957877524906022) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 253963) (lf 1080963973643681803) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 8855337975369133785142) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 972865486348091400) (lf 16040714439) (lf 16040714439)) (lf 2105593)) (node (node (lf 47830836387863) (lf 131956428824688) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 8486529200181396406336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843419) (lf 6051225687487578062860) (lf 1843419) (lf 1843419)) (lf 3457325)) (node (node (lf 1564831) (lf 126458870415384) (lf 1564831) (lf 1564831)) (node (lf 1581121) (lf 8634112179761805312100) (lf 1581121) (lf 1581121)) (node (lf 7584145509) (lf 7010510428015306260502) (lf 7584145509) (lf 7584145509)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 810742494416699403) (lf 2483101701) (lf 2483101701)) (node (lf 101166882275492) (lf 1117015864433901612) (lf 101166882275492) (lf 101166882275492)) (node (lf 5973286983) (lf 134703328395332) (lf 5973286983) (lf 5973286983)) (node (lf 2023635) (lf 8781623050071129653290) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 131950455947322) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 8486529194683838267446) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 101166478606344) (lf 981902380672499858) (lf 981902380672499858)) (lf 3514795)) (node (node (lf 48929945346069) (lf 1117021359509012586) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841255) (lf 1035951073020133448) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 7010555458514021908492) (lf 1859683) (lf 1859683)) (lf 3522871)) (node (node (lf 1008894837821505680) (lf 1026919681556774964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115288670369) (lf 134702925594632) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630361895557480490) (lf 6272613645666841002010) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424633))) (node (node (node (lf 581639) (lf 864790088797028363) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 1008911881727377460) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 118760746303684) (lf 693635708220506120) (lf 118760746303684) (lf 118760746303684)) (node (lf 2040055) (lf 972885277557784644) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 1026930675532202056) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 128657491050554) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 118759604551688) (lf 119311441649815) (lf 119311441649815)) (lf 3244303)) (node (node (lf 8043492070650799079562) (lf 1116987273641295896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1117012568717590614) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 7305604288900155785236) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 12013854883) (lf 963880281889751112) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 1103473178103300116) (lf 14161584323) (lf 14161584323)) (node (lf 1974509) (lf 882806692772347936) (lf 1974509) (lf 1974509)) (lf 94567328481304))) (node (node (node (lf 1269899) (lf 1116991672695062580) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 1053965470187470900) (lf 103915460059301) (lf 103915460059301)) (node (lf 15839346884) (lf 891795194289242120) (lf 15839346884) (lf 15839346884)) (lf 9445854497302812229816)) (node (node (lf 7748434236364146507923) (lf 1117010364392734806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8412616123096857378880) (lf 12282388643) (lf 12282388643)) (node (lf 8120901657) (lf 5682263784414951669772) (lf 8120901657) (lf 8120901657)) (lf 3244321)) (node (node (lf 1302559) (lf 963880277192015896) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1080989269525135460) (lf 12684992669) (lf 12684992669)) (node (lf 6912794663) (lf 891794095449096212) (lf 6912794663) (lf 6912794663)) (lf 3473749)) (node (node (lf 125906229436579) (lf 128657894113386) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 1103472079396962336) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194343) (lf 7453277329477995986980) (lf 16175194343) (lf 16175194343)) (lf 126453166161944))))) (node (node (node (node (node (lf 548869) (lf 131950724382744) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 1117018062383415396) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 1103486373048336416) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411994831) (lf 6494019617145101828134) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1206973497100812292) (lf 900819990092513334) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915460010125) (lf 9150611980239078457396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 747682203089190920) (lf 1695823) (lf 1695823)) (lf 2007277)) (node (node (lf 3556941829) (lf 125358956437604) (lf 3556941829) (lf 3556941829)) (node (lf 169328347856916) (lf 1008923977160769600) (lf 169328347856916) (lf 169328347856916)) (node (lf 136904298930377) (lf 6493920523659648335884) (lf 136904298930377) (lf 136904298930377)) (lf 3211559)) (node (node (lf 4228112411) (lf 1117002666804314136) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 1117024663613931632) (lf 34638576148527) (lf 34638576148527)) (node (lf 127008828350631) (lf 6125039690877872898070) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 1597575) (lf 14631010315) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 981902378054369324) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 134701583564842) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140753663525040) (lf 7305703380186586021930) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1187979) (lf 105557411708939) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 123159933534262) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540187664) (lf 891802890870751240) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17249018081)) (node (node (lf 84023517546408279848181766) (lf 1080989263955099748) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 1008923977697640520) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843359) (lf 7453223273088327909388) (lf 1843359) (lf 1843359)) (lf 3309873)) (node (node (lf 1297054836638023696) (lf 1080989262411497496) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 175926222913568) (lf 8855491124144743727206) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121016393) (lf 7010555464011580047382) (lf 8121016393) (lf 8121016393)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 94567328596012) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 666609712007053320) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108019663920054450) (lf 891820490707484740) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1140957193) (lf 900825487919087680) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 1080969471201902650) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 565269) (lf 93463857414152) (lf 565269) (lf 565269)) (lf 3227913)) (node (node (lf 48929945329673) (lf 1117024658312331376) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 8855464086054305038408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913024035) (lf 6272568606372032331796) (lf 6913024035) (lf 6913024035)) (lf 3522875)) (node (node (lf 1335331) (lf 119858982518838) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 134704670638088) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 129207851638955) (lf 828753601236353050) (lf 129207851638955) (lf 129207851638955)) (lf 3219847))) (node (node (node (lf 9739988966106397196292) (lf 119858847449099) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 8855337974269622157364) (lf 1417261) (lf 1417261)) (node (lf 12175328513094792527882) (lf 101165002031112) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023639)) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 128657893703738) (lf 16174686353) (lf 16174686353)) (node (lf 14430036119) (lf 891820483057057800) (lf 14430036119) (lf 14430036119)) (lf 3162391)) (node (node (lf 86322065875085) (lf 123157516566552) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576115755) (lf 8486529212276024311894) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820260036) (lf 6493974571253223391252) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162443)) (node (node (lf 1351717) (lf 1117002669220626504) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 1103500665894404116) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 891800692518862880) (lf 1957999) (lf 1957999)) (lf 9328607256)))) (node (node (node (node (lf 286739) (lf 94568469331979) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 7379508371979579588652) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 1103478676735262756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 828759099599880230) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611021453) (lf 123157517230134) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 119858981716022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 891797393312530440) (lf 5302214727) (lf 5302214727)) (lf 2105583)) (node (node (lf 810733704834072708) (lf 136354072682616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 1080983770222166080) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354006221000) (lf 7305577262904345001996) (lf 136354006221000) (lf 136354006221000)) (lf 3326247)) (node (node (lf 12819112095) (lf 1117010363385823256) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 1117018066946818148) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805189808295) (lf 7305631311597431685142) (lf 135805189808295) (lf 135805189808295)) (lf 3539301))) (node (node (node (lf 1335443) (lf 126454307283046) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 1053962171115716652) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 1103512762401538096) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 972878685991010346) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 14630207499) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1080983769551077430) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 855775192826560520) (lf 5839151171) (lf 5839151171)) (lf 17248821441)) (node (node (lf 819742003734659206) (lf 1117018059967332363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091763) (lf 123159933681736) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761487) (lf 7010510422517748121612) (lf 1761487) (lf 1761487)) (lf 3391797)) (node (node (lf 123705863954589) (lf 1117021358502264856) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389105) (lf 134700240912392) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121098313) (lf 101165136740374) (lf 8121098313) (lf 8121098313)) (lf 3391859))) (node (node (node (lf 13221666949) (lf 123156846174252) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 8486322028001467220020) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973352521) (lf 792710503452475400) (lf 5973352521) (lf 5973352521)) (node (lf 2023543) (lf 972886383511928902) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 1035933476740448320) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 1035937872303685690) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 909823886718533640) (lf 47834326425623) (lf 47834326425623)) (lf 3178765)) (node (node (lf 1269787) (lf 125354795368472) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 9150620998433449492552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 7305586274501646270484) (lf 15369789603) (lf 15369789603)) (lf 3375425)) (node (node (lf 3422871587) (lf 1080963976596946998) (lf 3422871587) (lf 3422871587)) (node (lf 9445602263833815416992) (lf 1103475376589717516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1062978719843958954) (lf 7010555466210603302938) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 100064618266635))) (node (node (node (lf 9740205143287027277830) (lf 1026919680147488820) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 1026940573888315444) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772377291) (lf 972858889278226440) (lf 15772377291) (lf 15772377291)) (lf 16577650871)) (node (node (lf 12013707411) (lf 123159664713814) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1080989262411497530) (lf 3959857203) (lf 3959857203)) (node (lf 5973401673) (lf 1071964470836232200) (lf 5973401673) (lf 5973401673)) (lf 3490073)) (node (node (lf 103914654638221) (lf 14630207512) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814629402) (lf 125359359737956) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099008066820014244) (lf 7969714097152671875092) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178833)) (node (node (lf 10773348923200854310916) (lf 15034171548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6778593349) (lf 1103473178237517846) (lf 6778593349) (lf 6778593349)) (node (lf 13503521126143666995246) (lf 6494019616045590200356) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 14630838296)))) (node (node (node (node (lf 1106053) (lf 100066028216374) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 981884785868062764) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007083520195) (lf 134701180911652) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584210993) (lf 909828290939273254) (lf 7584210993) (lf 7584210993))) (node (node (lf 6346382602072256233604) (lf 1035927978913873974) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 981894682143948854) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 101165807435784) (lf 1695947) (lf 1695947)) (lf 2023615)) (node (node (lf 98966516703364) (lf 126458870685798) (lf 98966516703364) (lf 98966516703364)) (node (lf 9002857885867424759956) (lf 1053965470992777280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698504347) (lf 8781316788803793485836) (lf 14698504347) (lf 14698504347)) (lf 3309867)) (node (node (lf 1302683) (lf 131956025983000) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 1080992568462671978) (lf 12819292335) (lf 12819292335)) (node (lf 1108012517094375590) (lf 6272631657866327261206) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342697))) (node (node (node (lf 1089541) (lf 136349911933048) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 1035951071141085228) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852103) (lf 134706147819630) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007251) (lf 891806190077001770) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 125351036928011) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 1053965470321688630) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 91264834125832) (lf 14430134419) (lf 14430134419)) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 1080990363735162982) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 1080983770759037000) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272225) (lf 7453250294686092181516) (lf 15101272225) (lf 15101272225)) (lf 3359031)) (node (node (lf 123708011454621) (lf 900818891990171700) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 134701583253512) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076604459) (lf 882787995705966614) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 1035926877187293236) (lf 129204361732267) (lf 129204361732267)) (node (lf 119310502125765) (lf 76971182751752) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798679) (lf 891817185193279550) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 119860190339144) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 123159664312378) (lf 12953460909) (lf 12953460909)) (node (lf 119311441748119) (lf 108863999754248) (lf 119311441748119) (lf 119311441748119)) (lf 3293453)) (node (node (lf 120407194837147) (lf 119858310512664) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 1026940576170016854) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 6051225691885624573972) (lf 15772442819) (lf 15772442819)) (lf 3547567)) (node (node (lf 12013838499) (lf 119859653607488) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 1103464382010146836) (lf 5033746499) (lf 5033746499)) (node (lf 1941739) (lf 7305658338692754096160) (lf 1941739) (lf 1941739)) (lf 10470121496))) (node (node (node (lf 352267) (lf 1080962875676033076) (lf 352267) (lf 352267)) (node (lf 1351106279510409228) (lf 1117012566435889204) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13624713357) (lf 792716001010696200) (lf 13624713357) (lf 13624713357)) (lf 141303956054201)) (node (node (lf 14161207443) (lf 1035945571368353878) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 7896107289032050409536) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 1071965570347876360) (lf 66526426882073) (lf 66526426882073)) (lf 3293467)) (node (node (lf 846764701413228684) (lf 119859652853784) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559197) (lf 136354476015736) (lf 12953559197) (lf 12953559197)) (node (lf 7449927751) (lf 7969786154746709934100) (lf 7449927751) (lf 7449927751)) (lf 3342673)) (node (node (lf 15369281699) (lf 136354072854648) (lf 15369281699) (lf 15369281699)) (node (lf 15369543875) (lf 1103486372377247766) (lf 15369543875) (lf 15369543875)) (node (lf 13503516619794991923246) (lf 7969759141945038684196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 125351036649483)))) (node (node (node (node (lf 1597573) (lf 109961632866376) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 981894681472860204) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 134701315129382) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153054011731837104) (lf 7305766428382346068006) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385055) (lf 1080963975456096310) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 981902378725457974) (lf 7449485359) (lf 7449485359)) (node (lf 1958095) (lf 747687700647411720) (lf 1958095) (lf 1958095)) (lf 2105585)) (node (node (lf 47832447000599) (lf 136354475335800) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 9150611986836148224064) (lf 1499191) (lf 1499191)) (node (lf 15101288607) (lf 6272586616372495335436) (lf 15101288607) (lf 15101288607)) (lf 3522861)) (node (node (lf 1318945) (lf 128657893703704) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 8855473108646722584676) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121016421) (lf 7305658333195195957270) (lf 8121016421) (lf 8121016421)) (lf 3539307))) (node (node (node (lf 4630585349) (lf 810742500255236140) (lf 4630585349) (lf 4630585349)) (node (lf 11812520100) (lf 8486529189186280128556) (lf 11812520100) (lf 11812520100)) (node (lf 48933166964745) (lf 134703462613062) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023603) (lf 7305766433879904206896) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 131948912001035) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 8855464076158700388406) (lf 16040583343) (lf 16040583343)) (node (lf 679957) (lf 855777391849848840) (lf 679957) (lf 679957)) (lf 3547567)) (node (node (lf 18143619768329) (lf 1117021358502264843) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841239) (lf 1053965471529648200) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913040483) (lf 7969786150348663422988) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 1008911880453079196) (lf 1035926880811532340) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695665) (lf 134703328296968) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407546245323) (lf 6272631660065350516762) (lf 131407546245323) (lf 131407546245323)) (lf 3449251))) (node (node (node (lf 1237127) (lf 900818890580885556) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 8486367063997741006900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14497161414) (lf 738671705165299720) (lf 14497161414) (lf 14497161414)) (node (lf 16712130791) (lf 972886377069412422) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 1035937874518523976) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 131956025983034) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134471) (lf 130854232637448) (lf 14430134471) (lf 14430134471)) (lf 3260687)) (node (node (lf 981871590655615114) (lf 123157382332440) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 136902151184565) (lf 1026943874704900182) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778806309) (lf 7453178241490100633620) (lf 6778806309) (lf 6778806309)) (lf 3227975)) (node (node (lf 15235080355) (lf 119860190478408) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 1103478675661520916) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 972878685319921696) (lf 16175177901) (lf 16175177901)) (lf 98965106622488))) (node (node (node (lf 1400971) (lf 1116991671687872523) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 1080987067951743028) (lf 130303739125925) (lf 130303739125925)) (node (lf 13557596300) (lf 909809593067159560) (lf 13557596300) (lf 13557596300)) (lf 1153058410180837560)) (node (node (lf 1220629) (lf 1117010364661170262) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8486403099391829803072) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 5903624713299868942348) (lf 66526426767385) (lf 66526426767385)) (lf 3277089)) (node (node (lf 2214846491) (lf 119860189790232) (lf 2214846491) (lf 2214846491)) (node (lf 864795044384964764) (lf 1117018066544164964) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 56631493189671) (lf 7969885233938512265236) (lf 56631493189671) (lf 56631493189671)) (lf 3539285)) (node (node (lf 12148121765) (lf 131956428996720) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 1103473178908606496) (lf 15369543813) (lf 15369543813)) (node (lf 132507192058031) (lf 7969786163542802956324) (lf 132507192058031) (lf 132507192058031)) (lf 128651921014808))))))
set_option maxRecDepth 524288 in
private def p27374 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fe324867e84fb01fc13e4e7d8c9239f22b4c64b0ad10c6632683188637193418d4e6f80c239ba118c0610461099603f826484bb01fc12e425f80fe097a130c07f04c139c603f8e7084c701fc131442580c61092097c05f025d04d602f8134826f017c09b409780f6025a099c05f026504c602f81308acf192c2b3456f8c9615ba2b5c64b0ad515b6325856c862f193418b431d8c9a0c7218ac64d062919ee324867a9cd301f4734415d80fa05720adc07d02b5109e03184268853018c214442380c6108a743c3e11d0d39860308e609ecb1a8434646c78d8e1edc37e81a69ec717843464f618292069a7afc0eb02293c4678880669ebb0634769c05f1da5054603a80e702a101be228806e9eb7155c01a4f5984ea3d5e399871d8f561c727aac3c10d1a17841ae82109e2b017c0c6812e8cf3141433086789d8b0a747624ee780be066c0974ec581aa0e7c1624e799cf20dd40dd438b8e1a0e2a3a5c1910a6e06f2215c06308551d26773870d8f0e1d2a384cf150e190f36153818706d63b141c587090f6e1d221e2c3cd0d0a0f123b6c74d0ed93d4e072813902413d46030818d067204ba7a7c18d01853d361ec84009ce701fc73946df8936166a10dc05b0435029636f80a49e97186c2524f4985a6030a794c2d501851b660528f290db13d1e3ad86c29e8b01ec04084809e570f5c7954edf9dbe02927a1c2a11d891da63e387689e7701fc15680c29dcb015c05286d90f8a1b0c03580050f910b8617080c28ebf029477281228dbb029436c86dd0f8a1edc361875f1e76102a239c08108e53d0603082af01853cfe22384a280df3c440374f37830e01d479b4f3d8c32129279dc00700d53ce61918ed09e6f03a41918ef8811300e40444f3581a2123c7924f318912015c1eb8f309e67015c798c43b08191b8e37180a49e5f029436c87c50d8601aa796c057027e048a795c5b708cd3ca63e2876f09493c9e77e87729e4b110435ac0570d693ba609f8ee89d931b6405247c99d92086a3d7c7c90f5e18c278ec0571e393c8e77e87249e43033c78fc05700dd3c7601e80669e3704fc067829b1da13c6602b8ebe9e2f0e7c1644ed180ae3b9c3c3870d0432003c0028ed09dcf015c36586ed1dcd3b7e76f821e9daf00540528ed70d651c5e3c387168ecb1d343b24f158f0e1bda35cc6b901491b6e36d80a49db30dac0528ed902a11b96159861c821300ec02b80cf00d21b940844f139e160e9a788ceff03493c3e77e86d284a70dac1294f0d80ee094a3a0c7c90e813ba602b80cf0302069409086e90df91b5e38b87870dad0a0e03d80dd05063ba2785c7530f7b1efc3de46e18dc202923bdc7c90ef53c2609c83068e7f0bbc18346c187421b0439f4f0784660d1a75bceb706093c1617783049d7b036c75e46e58dca1f1c3624f0380be066419b812e9def0bbc77b47118f8a1c42780c7b70e113bfe37e8efd8f6e1b1a77dc13f03493be602c80a51dca04a2390c72105913bde18281df06dd3bd63e5873e9de70f6c2424ef180e609bc04446d18f8e1b42760cec1058d3ba602480969dc701dc02d81cd1dd2095438387138f8e1c4a76fcee30e111c160db83ce8d9f016c77446b98db21f1436746b18e0a1c3435886b90d861d8c76f4eef8dba029235ac0a50db21b7435886b50d861d7c76fcedf00d53bb63db875e9dd71c343c387629dd3073410d4ee780ce000c09047238da21f1c3914ee19dc20292374c7b70dd13b963748ee38f6e1b72770c6df1d160482393c6b90e4d3b7e003840c9d7b01ec0b58ebc8dcf1f143734edd80b200f4067813f1d7f019c0528ebf0d851bd63d286f49d9b3b343824edb8f8a1c12378c7c70de11d6e3e2875a9db31bc476bc7c70db53b5637d81a682bf01f40af4ed381d604ba375c6eb0f4a1c2a768c12100ce3b3e3738ecd8f8a1b0a736c2ef1cda1ee43e587ac9d8f01fc7634e8581023a12765c6b90e193b2638680a50d721b82763c2b704c13b160e682189d870b14760c0a50e423afe3e286d89d7b011c04b4eb1840e3a520b0c07d02c11cf634f85fd0d351afe35f873c83bf3ac439f41dd83ba077c3234eab9d561cfa75dc2ef1d7319cc1838eb78f761cbe3e4872e9d6719347594eb586f61a32759c2f7062d1d3e32486a50cf11cde0ec80348d831b043a747318f961cda35dc73107461aec3a94eb18f961cb2757c2ed060d3ab608f83288f631ec431846ef8cba1a6a35ec6bd0ddd3aae3e587b89d53192433c47818f961e02753c7bf0e613a9601780310ab53a8e08f84d29d4318d473a4e9f856e097274ec2b504bd3a6e34e867a84fb075413e825c9d33139c26f80fc9d2f020424a83e108e53a56326835d06e60c52749ce9319f210e467a467f8d4e19fa749c44f087a33ca748c2c70e0a1f143904e8f8d463a361ba868c9d171e943754e89816a02ec01a41d983ae07643234e8780c612542114e85892e11ca741c61d0c4e0acc740c49f018539fe0c885329cfb1aa433f41c581d604420dfc1c5015606fa33ec6490cba19f273dc64d040e15ba73cc191037606f4357868c83fb083c0fe80349cef0df434646378c6e39d61bb868c9ce70ae41304e7183b609723c5c7c90f1539be2c68e609cdb15043184e6b8ca613dc3394e6981f60572733c6550ce5399633986290609398e178838306d939860ed82b50461) (q (ReplayFast.packedGroup 6 0x36fc1358dc0a0ef02c4014812ea0d70de483550758bca41b61ba807b00fe41b2839c5df052141c612683710b7641be3ce87449fa7123c7e94f9b810201fc7cd506d85ae0a42835c1ff05251afe32a86bea0d31d0439c46bf865219cc35f87c2a0071934801502d807240b403450678c9a3ad2832c07b00fa05da831c5f90c4541867678120a0bf07840f18646832b01dc14c86e082b706540ad505d81be063c061447588ea1a3282dc0df20b306440615057893a10a213cc2ad04f241560ea825ca0a7063c15883b3073539961d187510ea61cbc3de8e64969b16b42d48b4c968f168c2d3859f168d41460c7904f8a46070a826c5410ac540a67858e669f9719848144f479f96102a314cd15028633ea208c0db1a250cb6245843b1e8e1042192c3250c520cb2824c3b1063e412236bc26b010a1b5c786504b8b1a08c2824c18f0736148c05681c2a08f04540bc50298a0640a2391c0430e45411679384a4a08717842b350418b6e17ca81fc07f056e030a81ec5d70b9540ee07c90398a52058281bc2b1073540d61d8839aa0671acc3625031815a0e6a817cc850b6e31fa816c6c50da202223afc0590ebd40ae0288034a0531a9c75450278cda191a12ac299039609a412a5025892615dc206472384de021439182c6a047064c0798136a0231254808502185ee0dec18b501f832a0adc1cd501d9d4e1d4a80dc09502f540661b18e7ca02f07fc18a41178d521a32089c1170036044a80ac6490d4a3a02809c2b904f940461f084248c5b1a943464309861218b42b1500f8bb6189a806c7350609402e321856ca0130dcc103831ca00f037c0c88e82a00b1aac346500386e61a32800c2f706313ffe1b983169ffb11bc28c4ffb8e863a9c39f4ff98a9617227fbc1b707913fd62a780349fe70fe42424ff18f7619ca7f7c64b1ec52466356868c9213153c2a6803485c3246428e890885a30b4417046038c06030a7f6c6531fd719cc785cf0b07453fa60da81af01853f9e16182728e3f1c7c13a4fe585de0dc27f1c1d504bd16f603c80770b793f8616b83c68b7b15042de4fdf80b61d8c7768ecb1dde002c10d4fdd80f212443c44fdb80f6036c0614fd98d1611f27ebc3d908ae108a779cef308e53f56368875c9fa70f5c2208fd1881a3d1e7a3806a9cd3126c0c584df1cd214540da85329f9f00fc068844d00d53f362a885c89f973d1c0344fc98bca120a734c5151cd13f1e07c815a9f8b0e7c0c18f109f87062419181209f8303b40c5816302b53efe1ec84e71f113e2e2ea8f8a9f7b06341d981c29f7702540bb4fb9807a01aa7adc5591eb516262c185890c8d0f9614283e49f6f139c09843e58bba0ba21f1c3e507c6191a7dac45300d53ece03b82a31db13ec60888faf86f60c527d6cecd04350eee1e183bb0d193eae76682189f530bdc18a4fa7893610aa7d2c039010d0ee61dc868c9f47175c2e74fa1875e0e6a7cfc54b0acd3e762e98f9b8bf217327a7c05f1e9d3e66351869a9f2f06741cd4f958d3e1a32740c5dd0d191c0e0ce8e8083df072c12a870303dd3e4e088811701de0c527c8c3d308153e3e79684009f1b0a6c2bc86170be13e2e2a585ce9f13126c2114f8785de0db27c2cf0503be0db27c1c4010bc212027c0c3050e5e0a263a883a0850f0a24143868c9eff001c2054e91853615e430b8e9104353a0615f8e809dab1e2476a4f7d821607d401a46938d261a327bdc3d908553de618f839a9eef132c2b8842a9eeb3dbc7824f7380d63b347a14f719dfa01aa795c0d108a23caa7b7c6b70e593db61e9840c9ed70afc147c49d01850a2e147868b05153da602480db050e3d9e0b780969ea7175c3464f3f8afa104279bc39d07353cd677e8f1e8c631afc3184f3389b604d2796c3df07ba191a795c619091a129278dc5e10e2b0fe423e47038e061c52764cec902613c5e1898ee3809a045276fc6c50da2021a76ec42d0a153b263378346869b14dc0e14345868a18fc1a647cb843e3bac206438b81ce061c151836b02aa0e2c37b406f80ae01ba3e4c05b0f911f1e02d8ede8f8b01e479a46b180ba1ac23dfc1811db90f3602d83cc84a701dc12947b781a63cfa3dac29d1e2d1ece03c8f2a8f630a9c79b410981ce04223d6c1811ea51eae0c08f2c8f53060478d47a789163cca044c07301111e961508ee280d7015c035406780ae019a036c05700d901a602b80688433016c10c425580ee09520a9c07502a5055603a8154881f0174207440d80ba1032042c0730109102e02e840a88270174209441180ba104210ec05b0439088602d8220843f016c10f412980b204a2091c0590245049602c8124824f0164093412180b20482232c07908c9021e039808688cf01e423346798c9219e23d0c7bf0f611cee3df873a8f271edc3c947038f6e1c0a3c4c7c51d911d9e3e287a08eaf1f143b347558eae1d523a3c7570e8d1cd63ab87348e3f1d5c38f47858f121e123cec7ab0f391e363d5878c8d6f1f2c35b47998f961e623a6c74d0f511e5e3a687968eef1d343bb47878f0e1e9a3cac7870f291bfe3d286fe85eb1f1c17a46b38f8e1aca3acc7c70eb11c063e387008c631ed4318472b8f6618c235bc7ad0c610bd639582f4802b1adc00a46b38d660052788c0cf00ae3c427a1c05b1e8505460bf81509d3b01fc74e4e9f80fe3a7a74dc6491d35) (ReplayFast.packedGroup 6 0x16643c2853d0d321cac1908c7aa1671fc41aa811f11dd0d5605b90a301521fc40e18023002e223c1aa811506b6423a858c7f11a86197474d845311de42b408f90af86b6223a856c06300be10e463e50ab80c610e464c50a98bb6159a853c3f10eb21b12847c05f211d4296361875b08153f567ea8086a1471aa41b18d2aa143198c1ac8814a13f178c346509d9e3a1b0c10b8788a137018c22f43558cc60d5483a4f8185da3e0284ccf23058d13d63f888ef09ea236284ac65d2129425e2eb8612a12b1a74754509399ba050463c508f9ad2423c633805f212304e463c508f80be35a464b508d8046005c088837b022935a66b4813f028a352a6b4cd690276362a375c2210dd604a2439c8731d6a20ba845c0b70152070c1bb81bca10f0d8408a4d439a861fc280dc017004a17842f282109aa30df480d4d439aa2350c806835b0cba0d840318061111e21a4846908b210e245c34c8598a11b018402f8023002e31cc09c811518c1422e0318023002e045408290898afa31aa843c05f0046005c08a810518b60c8c6344d519a8602dc054865d1b8a070c64d4d438fe240341b0865d1b8a0d6c6a88d42a10b1cbc1835083858208fa6a1c023002e045405b80a90386018c0308869020a35b46b1857d122e1664030805f1a86358c34c8d6b0646223a6a8c023002e40341b0811500be35443f850818afa353a6a8c13f028a354283fc06300c217f42cc507da0e610026e6cdcd0fa541ee08f8896a0f31fec3f584050fd9402e8058314a0eb018402f82f7069541ce0318061202715242cb500d8cba3a6a7eec06100be0e441a24fad8d921d8421d840b000e01a27cdc29b0f913e0e358821a9ee30f4c218840a9ec70aa410d4f55894638a67b887729c4f3a242124e07893a109238bc5510ba11bde30385510b211b5e334869a8a2b14540b046d586d609ac36a81550006003c36b46d58dee1bd438b86d504a6001404246d785321b5a6fdc18501d204a26fcc2a104411896157827b03b6097a310c6210d0618926f9c0f709c604da6f8c189025137be29186530a3a2d6a6f4c7990e59253e4de8105129d373608288129b97017c098802901851df6337864686130fbc18484c90c5618bc2b18d1f060d0c263be877f0f1a1cd41844dc586c620526e0c54b1f16404c2e44dbf8a92159a6dec5e90a8616e26ddc37d0bca025414843fd87ea0ff401a4da58cbe20523c7d00d0f1d368e75383049b2f360c3904d8580f601fc2f1820d0525360e03d807f05ae07fc145481183fe0c72390c8110e41355e7d6806a8ef31de4414c78109a520464148811070e1abc33e8507010201ec01680191f0611fa408c829102234de28e89129053204441489208e7b199439e4d3587021a6a698c373062934ae32e867a9237197c33d4829870e197440ac6a90cf520464088387102a20a2415c08100f6246a414c8291055246e2eb84809053147441449038ba63e6a40ac8190fe613f41bb867100f600a400c807d02f2045432689031236175c40a490380fe0934717850d0a52240a692c5db0d1934763518f62909f0b94313483f840e15a2408c8111032213a1c3c3631b820e1c68e907510860d7441f87dd05e21954691c4fd020a3ae2690c5dd1e89347e3c687329a3b0e1c1b18dc100f601fc4238891118216a416b88b91a33080c145489186ea01ec03f82df20e5209603d807d02f10e1e1c3872090330ddc03d807d20f12056351868c8e4320741bb9065036e22ca1c3c3631b8241dc03d807f00fa0d7440a837720ca0ef41d881b7104a224440c835d06ee41941de83b1036e2094059808100f601c403f802b0e4234741c38d1f04de34641918d2a9a3f368c1918e06870f0e1c1184d1d80f601fc712826f1a650e1e2b88187070e347c69b8d191a62313402c87c501a234d42c68d3b0c2e347268fc57104de010c6d18cbb1c5201640638fd31c4e16347168fdd1a3a1b0c2d7806a9a3b1244419c5f50f0e1b82390c35d06ee41941de83b1036e20941ce80b3010201ec03f802b106637c46f48d971a4637d46f78187070e08c402c80cb0ae232843e28df30b1a37e430b8fdd0e4120ce13380190056084432583771eaa4192412c267010201ec00c807f00560934419836b1bf620946924833849a099c040801900fe00ac6908d1d104b08447c5891a902b0d741b18dc120ee355c1de83b11029206668f8d851b963734191826f1b8a08d46df481580f601fc03e8819102a0bc4412883306e2347c6e5874304de35667538f049067099c040801900fe00ac1268d21106634747c58210904b1f5c05880a7037a020403f8523104a13dc08f8d83049a0dac4198f8b1ab1360e053807f0e9636926acc81504ce01ec00c807f0056084441681eb1a4a37c26abc02900320d7408783631b8241dc040807f103220543eb865505e2355c6ac824d06d620cc7c5882d03d63c1439687310652047c41588250a3620a26acc7d700520064087807f208e35946a3813f18c5355e040807f00fa355c7c58833049a36146ac81391b79355e40a8267003200ac03e8211105a07ac6ab8dbb0272360a6fdc26d04d234f2690c07b00fa09b41348d209a4b34941358dfaa0f306dc0bb4de99be2365c1918de8a08f1f5c08288149d5b196c7564dc190760ddc03d8029003201f41ae90469a3b01ec03f807d1a3a))) (q (q (ReplayFast.packedGroup 6 0x13647eb82350ad516f62de81eb0e3e1e7a435c86b1ecf14744334f6387221b5a781c6671f313ad606d8f669d3b190c2cb4e938a9617542b44e57827e42d2726c0d10f09390e322834a9c6f0ec48284e2384d23b123c2c7851f0537e60e68df8969f16a42d18aec969316ac2d285af1741260e4c385a313051ac674984410d612d1e2ce85ab0b522d3a5a2cb49168e2d1228ac0fb0a29381622884a69c07072415382189c03155401a4de787aa11926f2c1db1d39378e0798f029b73175c2ab846d0b91326e0e9823090e7012c04b472b8886033424584f31ee23bb433bc773094519d603a80e9030a3b5a189c4f111dd07462c08f6282df02ec05c85dd212d059602f816502de42b4640416582ca11048658db9085a3ad4395816503a2378c6f3813b0626009c00b84011bca19dc439854920e6432433a850e8cef19dc2888539193521ce03088730afa32da439c10510e5379e3958eb51bce19d42168165004e005c200907320f2140c3f84de7885a3ad428785230a21378e0e881391d6a1cac0b2842d004e005c3f88de30cea140c83e90789bc7074409c87f1085a3ad4291850e9b7310e40b24d418e0e086a1e0c3c121611f6618f901e89eb1a8429d416f888205960b280631c9a05bc701816482df07440b28de702de13d409d87d9076214dc85847d989ea018c03084531c46390c72b829b01a2380227ac06300be43121f2c2c3074d05be1f284f502dd0f961de80b9015217746f1416f80c61ac40b783bd00c602e405b80a900be009485881bb0a721a341be825d0472114c6dc8e051a8238dc09d826d0fb105be1de806307ca13d40b786b087cb02e405483e482df02dc05490b1037614e40b7868c89eb10b4031831309e9379e0b2908b00c6114c6f350c588a636e2845d08b21893c460c08f10a18b05940e8805f00c636e40c080cf00764312845c45302c9391e0b089198a2e12023d6c0b9016e0e6a27ac44d18750ea6030823e82cb018c02f8c7d03a2335c1d4816519320604072813902461ba437e8cf301ae069a250c077039a1aca064c0c9010d059603184f519ea017c63e80e51c8e33cc858806300be31f41d88ce10312018465983bd199a0a6c19187ad01b2128477c87b100e6323c0b28c528943422c0318bc1094224742ee89189f8717742b44e4780c613d429b8cf48f5b02a43a544f580c6113c67943a980c633cc1d4844f19e90ea603184f503a2017c63e83a9027214dc64c43a989ea14dc0318cf309ea132c66b81d11932035c1d48063178210b428786a71c8e432a1d4c06300be31f40c080e500c232cc05c80b700aa069c37e86e90f5a3f0c18f83a919c14336496866520e513d621684cb00c613d42858cf4a197018c85e8ce7088a33ca864c06300c219ac2cb50bd887242f2863c023002e193408a8bac8f530c8c3d450c5827e1b1c0334919a00a2462861c31f0f8d0efe3bd84c887730efc1dc50c1849a398a66dc77f0e6a0c2a395d0c10e56110466d472ba18210ec39550c180c6335c726c4531c9942fe3298672a16f034414d87890ebe1b0c0018066a157113422a8e5a9d6b42fc2208e029bc7179417441d19bc611040e84e49839a1f22723cde50d1907460e88e031bc51b3e15086ce87530ea41cd4e0380c61ac2700c1891e71378e0e890be9b6f430467a4db5873633822ccc37505290c4e01380170c9610020e8c3130b3207446db8db49bbb008c00b864d022936de2168439086633ac6f28535216d36d6189859903a210b40318027002e33cc29a84452156339a189c59903a236d421a844707da018c02f8023002e39246dc8537022a379c18980cf027e060475a8e049b6b16640e88535085a018c01380171b6a42ac7234db583a2166429b85351bc63774067842d00c6017c0118017211a045432683130d1a37946db843b1b6a430c7004db7819e017c6db8e032187060475a4de5804e005c2f084009bc710b40318027002e42ac6f1843b1bc942ae20085e1216d3ad63638f1c9bbb10b40138023002e377420081150222192c2f085351d693776031805f1bba10ec6da8537215537766db8537027e37922cccddd0b3143062198cec8b33166485fc0631d2516662208321123e018c27c85990d6233d26bec7bb0e5e3aba358c45308aa397a0e8c1d100c631ac2298d7c83a3110435841cf83a2073c35b4c6d8d6e1ee2358c6b118d91d863b08eed1d163bbc0048122a17b10cc67550bb8a9215a285cc6410c7613aa85bc023002e04548338110a16b0a9c79c4919a162422c48c50b38e5e0c2a2ccc42d0a2116562cc863b0b2942c605b80a90385377621683210a2136ae6d5813f1bb9391e2208e469c93393421a8e48a15f145c23b8172a15704fc6f1507f88de17227e8c5e5012a121274dc3230745364e332907e9b1b0f5c2324d43816e02a40e1908e8643428c84a8d430fe20c8428288d9016e02a40e18023002e114c85590ad02721ac408a83610e57018c21c8cd68d63018c21c8c6a86ab0d6c8064321a1660c8485880b7214602a43f881c3212a13b46a1806306aa1ac446c814508b60fb4477865b095a1de426446b181a6018c030805f1b1e361c245857d0d621e14395821a8f0b004c0028fd08e570aa41538d930d323632190d09509da42cc32e88ef1d3612b4857805f00c631f40308c730afa196c48b84d30b2e) (ReplayFast.packedGroup 6 0x437a6ffc17b02ee03b4771420f809e04520fec20f03f934fe1bd817b02ee042c69f4271849a09c26fecd69192e42446334df784d20e826fac66b21c134fe03e80349a731a140bd4d279a4e37f41358df4993b020464e4d298d0a187a3bec77d1c5634fc1368dfe8efb1df4134826f1a711df6694826b1bed12ce8e584b30ef9263e4c79158a3e30ab415985caa3df0ab412e51ed849a0db28f5c193026147a602885669b2307541314d53832603cc0974c9d87b600d2641c4f9159931be6418d6f18de04fc6a940e581ca048a641cc9d190605146c84c9d827204ec64e51e7856e09928f2c34b068e478e0cc81308d771aec18241fd86f607f28f0c2f70ef94776235847c9d933b241a241fd83fa47348ee51df8cda472c32351dd82160c5a3ccc7990b75476e1ec91cca3b30d2c8ebc0f70c8d475633790e0a3a715a43218314a3a315a4321854d0a9e0c6c8e7c10b0069473617c82fb0069472e17e82ff006942de02d90b6a39319bc25b82ff0c8d471e04a8480a38b2c6c27c8afaa387055c28c51c181de03c432351bf815e02fc0e151bd85fe0d1a8ddcee302f1432e2a585d921952cb61018292930f261c27d84f3165946e64d884f316d9466e8cd8480a36f00a441251b589f213c4592498f8cd6164a4c3c98709de263a8d9c3fb08fd46c677384eaa35f167c2d48a889097059442551ad83ce08ea8d5c53b0a4a3fa28d4c3d9084d29a654685ab14d1469e2a085b8975316845d451a5895a2d6a8d1c11f1b6146868c78314a33f12b47514825803204544124309820a0c228ceca4703d62a328cdc4971de5466632f91978d4e141c75451958a0e42528c9c66b0c8e38062a98e00a2db15548b6430b83d60c2a427c5dd109d347e3568d1e8f1f1e3c8264f6f83d60bb47b7516585da45928c8c6530caa2a7a8c7c1f5040a00d2894c66d0456154c20b8596a2331a7c2fe861c8987059c23f44c18caa44a2185d1190982130c185518d85ce18828c5c4fd09e226228a0c2ed0a8212b47b74307860e45042694b91a30e2e427b7c65b1ede44428c4c2ed020a0c1a8c3c3631b494616231847e8e9f1984282874ea2cb07ac8b250e38a8216ea13ac1eb21c609d28c1c4970a650a3e031828ea30304140f58308a2ff0d84806517d87c610aa8bdc17502ee45e602381148e3f152438f51778cca1a6a8bac2070ad545ce086820f063519f633d867d0cc2142a8b8c6010c3945be20d845ea2db08942cb516b8836442200ac6f50029409e3258549204d45a6104856ea2c345844d1516789f213f44c051659eb20c128b1c3f90acd43562f0809121a9458627d8b42a2bf13e454c515d80c2090a8adc5811f351fae0b287eaa2af455c27884f9164d45662118594a2af2d0c2778b64a2ab150c2f485baa2a70f2411c83ca94cb16bc532515194c616bc53f5065814e02c40e19064a29f05d40bc80db03854536104856aa2971a0c34d4f958c96176c7ca5149846a19ea8a3c66d045615242c951458b2e164c8a1c49d084543962f090e4a1c7438c38d51418e5e1e0a89fc2c303d63e0289ec5e70c3d44ee33685550c8d44e602380dd012d44d6320863d226944de1768eb8a26b08b42cd51338a9e07dc2b4430b86164132898c2250aaa0792427c6ad109d44561609114a25f12b45ae512d8f0e1d8a895c051080144a617687af1fe1449e06d8096a24b13b422f51238c6618d42c8512185ce189a7fac56f0ad20ffc7fa4d1f85ca0f1a185cd1f06151b963728626a23f19b41a5510d8a9219b4886511d820a252288dc1eb220344047334eb785da3adc33951198ce61eec3c5872f209a131c18551178d4a198a88ac19f074d3ca61738f288cc7198c1ad867aa22707ac888c2ed0609443e2788b5e85bf0b7c313510d8456165a883c2db220d442e24c8622a21319ac2c8510784060a32882c4ad16ad440e0b288d8a2030bb475b50dd86ea4372859d0b30ce543fe2d485ad14cd43f62d485ad13c943ee1ab8344a1f30dd408b50f7870640a287ac16511cd3f963a0814f1fc943ce018801f022943c61158346a1df1924353868ca1db12d401a4f139e2619ca1f4c3e908e543ae332859aa1d3078c0ea8568a1cf13e459f50e587f236fa864c2d72191438e753830aa16742cc3dd50e1896e191a80ed01d074d18b6324862c822f192408b50df817a070a0efcfe503be3c1286ec2d70529436e1fc856c9afb35f473350d987f2116a86bc18b018543561ff8484a1a7169c5c450d182ca217a867c2030add432e1018568a193080c14a481f82ca207a862c1db056a09920e0c18b038142f616c82949eab034c7aa46d5853a1b527bec2051ef93ece0c38fb280df034c0374e0581a638127d6c0d31f593d860678f60865b034c19650b1833a40ea7dec0df1f793bc60218ef08943016c25050ad888242f2855c441215537063458dc0969b167c5a65097819a021a82ec2b120b9422e2ee862684a70a8c12947b581aa1ed23d9c48f0f6504260a281089bcf12246f343c18a720f02064c041019141f60c68130a0970af4825500986ba4022044c0c701113d8e3518f629ff317547fc4515832e145213ec2b704f936161bc8d848ddf1a743774e71856a39c2024c049042141e62c08784a0a301d403b8fe49f33127c15c80c29f07126c26c8fd69ee307ac13a471f8cf63aa42c985910936)) (q (ReplayFast.packedGroup 6 0x8c444a8c7d19660c8c08f857919c21a444794807a01a02cc058802900561674472835b025e201c118889f18fa32cc191811f0af2338447d869199ee1a4433c492b8b42169449552a7926216746908946a54b24ec84a8925016602c4014802b254a23842d58937222e08c444c8cb319ae0d8c0978c7d064636d2952c0b1005214143fe813111ee31f408f889906b6335a7fac5e11fe943662a4854d0cf210ac86c52a3a0221202950c03300620c0294fc07f01023e2a94ec37903fe0a3294dc463234d4a66742847ca52f1a043438626a52b167c4d54a859d9e0492541d1af1506168c54252938c9a1f840828858a523145c73f528f81a60344616421d83920872946c497093e1722945c2db21154a2614d821a9fab03347ea9082a50f0624072528581a6407293dc1d5243149e63258f4ca283168c4d34f6f89fa26724e1c1051385267e27e89a0931713f44c549898cda0d3a4bcc2ef049a0dc24b3c5d90aa2172a4afc5510c0a172a259c4b313361fcc4d0927b24f245043f989a10966266c324869d0cc60d844b3895f12f22624256868d24e2267c2a08f6f12b20df44a65271a30e1a7433186650aa21814938869b04523e5a941c4d91d0d0f9e1f3851308e54a06115927f8c0a15443328592a4fb1a8c1ba83911fc143c617b90f0a283450493cd279201a268a8a0c7f3134212cc4cd927b0966266c3f989a10d0617944ac85d7133e49f44af8979131207ac331914112cd49f693c8361134549ee2d489a29a6b179c69a52798966266c3f991098b5226824c8c5511303106c302910892f316a42d589a30cf226024b8c6050b211fce2ee9118896715242f085672176079c1ff83f721ca481c4d0864b24ea081c4ac895f0966268c34e91870cc625e44b382c312e23e02259c7f30626459c8808967132212cc8af52778c0a3d8a4b8c38312e1166610185e30b3149d610185e30ad11c7e34e871ea3ff127c8ff527386ca08f2938c6650c0a164a937c68b02ed49b67918f1ca4d716a45015269891a3cf2933c7070da23bc2932c5e10add498e1a98fa8a4c31a240ba525f854e087a1f5c46b07d51f2e2be82a70f953bae77586cea0f3124c83c50a7807e0f54853925d818e01aa92dc49f0c25496615c8264a4af398c1c186c0a127424c0a4813f1b6149560748122a4a70ddc0bb5251a0be09720d2c181027e0692791cf230589493e2be8784a49b0f5c247840ca49700e4034436f85e20dba6a4c19b0269153e6a4854f18c94926019803106023cb2923c077053209a4761524586fa1764877514fa29e06340ba51eb81e647aa921c49507c210aa920cfdf081a48fe006923d80261f2291dc577082644b42f84eff8baa3bfa6a0c05900b60caa250c4a11a8148e63458626a46f03ac0995235833204d2842c10521094266068909900d548ce24484a4a463014410842d585aa0e6a1d2c755074948be2a9841f0b2d48b62eb8116a43f0dcc90f522b86e6081c90f5229896e13aa759c3511d65487e1a88fa8a433014464e4d27848e09b46934e4d853639328acc3d7091e017403c81850dc611963b684649e7b036479e4f2f80ae3cba394c7770e51054e01d80e7019e054c8ac8068a35b01fc15a80c2a107123c1eb840a876f039c0bf815283c7098412e81e30b910eb61db83ad0d1935260a2813f1a913bfe2a585ca8d6f1adc3a84eb7858246b2477c65511de3ada48fc211047d245e068806a9203194c75d48ef83ce08fa46cd08307411ade3a082ef06dd16fe2b986b6817702ec05c85bf0c25069606781a51dfe01a2465c7af0e720caa458c40708123b5a189c31311de14a4480486986f60c6a189d21911b2245c1898869243e223e336835320e90c4e46c89170626223c90c8321123e194c031806121c2484491283810fe20d5c27b88cb0ce622c43e18eb90eaa04e41d1431380c2236448b80630642247c33285970a7a0c4c25684c0922b152c2ea916291b30c8448f816511b2167c9098914a44f19a483a522580c2017c911c6430c760d2a910c2ef0d6d487e3f8811f111d487601e8f54a437122c7aa52198642247c32987f109ee39ac90bc7b90f0212b426948b185de22c2819d03300d5485634f86d6864f0bc41c18326a427018c86c521180c6018402f866d21c2190c1a750b980c601842ca431380c6017c27690b90625483e82f8264a1930dd48644fad89163eb27e4c0951f9145ce1bd9172a41b1a948454ef181963bc20fdc5e303f5482e075907ca13b016c84e4ee180b23b823b0c0590ec11c7e32f871ea03b111c01f80688e171c2c3648067000a086a7a3c13f1f5a10ec74587ab0022000c7a342dda03a1cfa167c2dd059e030a80bc379202d482633286110d35481e2ed9118a40b159c89983fca4070de43464ff18ca63fc2900c1b923f9180e3008602a3ff0acc82d51fd872a0e4c061483f8a9220fa8a6c2ff05fa19b4839854922520ff48a691caa3f735e466e813b1b6147e6025804f02e547de03d8081090542ae03e80810a3136de8558db6825b04b41a545ff869208d41a742d585aa17fc31051f58c7a18fc07e51f38bb60ffc8b4515f8cda08ac8a2454f828a04e463b42238c8618ec1a441e58a9e07dc11181e4a2b31bc4362458b8b16191a874c377036e05ea870c66d0b2d437e8af8aba83f7153c0fd8568a12343a41324e2b815a) (ReplayFast.packedGroup 6 0x250405a80b300fe184c4a385e90fce38e2389c6f90522010c94f80b5016601fc38990a105ca0b5c4a0893b118a184c4a38857049a17a466447e78afa3832389c7e700860a4438986f90f960b6c42b893b253e250403f82330ffa1fe612688c48fcf010c14887130df21f2c2ed85690fbb190485589128f971c4c49d80b3014e0ba44a385e3040616942b783f911d11c4e05980a700f601fc33191170d061a1459682e88df30a4488680428523010c14886f90a921c4c93a87208e27152405980b1073649d405980a70e7a0ba237cc29100864a7c059807b00fe00ac11887cb0fba12843f382390ff21c4c3fe880704da210c42386f91091201e653857d193d1ff6661857d19551fe6250807f11762264467893310a209341c18cbe8fcf02cc0158231201a24ec656857d19ad1f7639087cb8086178c148929f016a02cc058807b00fe432493a820305b618ec14986130d0a0e6c34d456b8c8615aa389cc530afa312a148c291008615cc25046918bc215a233cc07b00fe201c33c8c4904d2313a33cc26b04da328a148c043253e020403d807f00fa0a4433c88a51282234483b88c50d220e0c6468cbf18a2338c6658c7b049e032c8ac46f98d220e0c2be8cae8cf319e4021469180fe01f466187f9191d19e634e86ef201a197494f80b5016619e411a9013201e184a33cc0b3005608fc118857b8bc242ea148c07b00fe1c842f18375052115ce03d807f1a31156e16b8720899f02cc058839a894302cc05887210735119631f8e9c86d334042b08d0c86831ab48014253a54e24ea021c4650086094c016802b094215ec2be85770ae60d5449888c50b3a251c34f89030ab62504267834106d201fc65f869919910d061a08678899f01fc03e8c8906d309349458856868319a403f836b06d22edc871879b0f4212ac3238913068214a463a84cf11fd19e603f807d19560dac64344a186aa24ea232c04304a602cc0158231010201fc2328679195632d42508cb9091e0f5c2bb82a50bee249449987a31f3a3bb449b85ab081919e60588081005201fc2be89251276226434e8679099604dc34887fd023e31d463f8c850542123c1eb85b70bee44b48124691810201fc2d5893712061ff4499811f205e31d233cc57d124a0204016801900fe23dc33c88e1080210cc2d58cc119d233bc150848f07ae16dc91d4465805a0064232857d12761a7434888f70cf2220447046918afa22640588081005201fc26581370d221ff408f8c7518fe123c1eb8eeb08191a4621c87fd023e3202232c0b3005608c4232907718e51196059802b04621a6403f8cab00fa321c657836b030a03a40408cb507ae123c03e8c8702aa119437c44a1995616dc65c425180fe32f2021c57104a6199434887130e7a1f7425089311282251c2d582510daa010c35187210ebb0dd47f040439262010c46846d58456165c321834684a31a444a089310cca15c405a80b30162029c1c388d1008608ac2cb8643069e372c29189208087231402e808100f601c403f807d114a0bb483b838318a2338c6468c7b197e123c1eb80e904a210343ae86b3008a010c3c7438786ae0e1a250d00d11e6403439e80b100520d6c09783030ae20204038807f00fa1b5411b82390fce12846448cc5197e21346558ca1030e123c0e482a70f911286040807b00fa1f2c6288ce3191a31ec6578ca507ae03a415081cd008612823e5c08100fa0dac6438c9118e2123c1eb8323112a227c2d587ca8fcf22e446085ab1156466445946d5816200a4097857100ba0204038807d11ba21b436a8ccb199e322c63b82a3030e0dac24783d71dde1f9c4418eed023e104a36ac57111ba21b40588029025e029c03d801900fa23ec4449199038604540b9904718b631746238c69030a1b52444c8e511562224463861b0706339247dc02d003210b4440c401215921b602e808100e201fc03e8c89198a32fc65d848f07ae061c14e8eef1dda103421c8cc68fbb1cf433287dd201a0d84438887b0b5621848cc886c8fbb24c44a088810fba360c1ae90f10e411f764a385ab0ae2234447d83530fb923ee03e88c500ba020403d807100fe229483b838318a2338c6468c7b197e123c1eb80e9049a094420688570eba07fc359804319491f7617b80b3014e08ac80b82e904851c4e3488713201a2504040807f197a336434c85b719bd1c4e38987dd11e70d641c348dd80f6237462780d918ad237606580cd19a1213603d807f189a033466347dd816602c41ad839a8e271a444a0869900f601fc2ca8235046e0a2c42b87130fba16dc403cc4d194209bc65d47dd98b2334c1378ca88e27020403d807f18aa349c66246918cca15444b842538d22094c33287130d321f723fcc36b19c11f7603e8c8f00fe330c670836b11891c4e03f8cc3010233c467b85910b6e15444a04253a01a01fc661807b230e0d841ad8253046e08d43fc8ccd0516329c13487dc84a715c403e8c8f00fe330c05980b1003200ac65981cd0d9e1c1c3898807194e08441338252900f01fc66181cd00fa323c03d8c53016602c4136825384a636d23fcc0b100520d6c0978c7d06c201fc66180a700f608dc11a8ccd0516329c1348843023e21347e587f903863262348d2a5254e348434847f98052006409c811518d51a4680680b3016200a4015892b100e23741ad87f9025e)))) (q (q (ReplayFast.packedGroup 6 0x497c76d86c300d600dc09880f723bd2206623858d1a060a6c9418e8709ce33ec43a86291da2342c8248d08897b33ec2c68d0300c600848ff8d070536344c06c86991a160624685858d1a063e0c0c88bcb097a21d462344bd9f7e160c03183db01020fec20d887b23be03dc28984bc90f704dc6f980f50b1121d667d86291e7121c62bb8439091621c42068eed10e921c621c848b10e221d63b98f3c90e3001c06c84391dfa01ac62348619a0e0a7c06c843b20f2340c430886d846a3422430cd070876122c06c8d01007a01ac36688578eee3cf2428c199026a10f626d843d1a2921360be884d19fe3c54079813519fa061c68583b1206238da426c17f030633f46f18d0a90931a6468b484783a2343a421c4e7084520fe30a8d1281170df4045817a907720ec676843b1cb920ee217843519f120d68b3916089cb177c16d929c89bf137c27281dc9063326c122482d9bbe325c0a18d8a904b033c77d48219b56335240ed04500d520360698e292465201e063902c8ffb3c9c03447f98ff215e42be8c428ff330842bb8c1c8fcf066c0cb80fc8fbb012c93c47d78872114c5e047cb854a4102008c75f0ec20044205471792a204144df4679a0060ddc0894505809e3d7a148c2e50489094e115824280874a7c4854021804234841488504805b0934161925680430084129802d0086348433c85a30e2e1e662f0883e8e2f01ec03e817310610086016802084a73484016804300f601f4010817304a616a4416425380f601f401082528cf301ec03e82528b33399c7558e628b2301ec03f906a85233484181802d00860a442d785a30b22166403d8029003201f43eb459990424394418459180860a442d48303005a01ec014801900fa04540b9882c852300b4181807b0052006403e811504a705cc41a402d805a34844868d21005a010c2d7829104a6235a282c04310f616a42d785a310e22184872887485230a4402144cf8bc23d92148c9070b522432016c02d0162029c28e81bc805b147403e80810a32191431e80b1005214a409880a703860ddc4128d830e420d441c883488043008403d802d0052006401581111a7e0452145c69f0169094e040807b07f211fa05ac5dd0c39010e129892100860064016802b00520a2c71380b50856141484a428b84a6197c8c3828b052219ec12980a7051600640589187038601ec03e81730052421a148c68520c90a2e14580b5005a010c21182530a5227ba145c043083602d4040807b212a3f5c23f4253808602d40168d371f96108c8cc842a8493179473b4043899e010c1458253099e010c124893b11a248ac498859d109e251a129c4cf0492010c1ce828b06a6094c10382451a421f2a129c24904a50a2e1a9900c8087133c021917f1189010e2678d97008645fc4684043849202cc0158231099e41dc02180b1014e0e741cd828b22fe22941c1880d0b220a442be8db3023e04fc47f904f1bc116462678207254d0a2e05984cf073a09240158231014e24ec1b08241048607fc17486a51a550926267917f0ae2133c021807b00fe23142cc88a504921654125828b0e42215c25088d1070619d44a0824d0b2234ca33ac08100fe1c5a2c8c039018e020403f8e331fa638c2145c07b00fe07fc80b82370515092e31f86430b21092602184cf0b3201ec03f824906f207fc3f34249a0ee229446280570166029c040807b00fe01f43908857094223441c185fd128e0ba41618dcf1c4a38fc69e8e411b4e092c124848f07ae031c01c86748b3323141a982f70456405c2ca90e10486090442b85e70a7a154416081e7128215ce138824d0f321c62267c0430cf2133c2b988d106ae166433683910da916660218679099e15cc46883570b320e4468f83771075166602186791276166442b807f118a02d4059808100f6251c2ce85a5126223a494f89410c2617a41268e3b1a76429c1fc8e348b33133c02186790ae623441ab807b05ae22442cc8243128e24c4115859d127515ce690839d099e010c33c80b50166029c03f89470ae6215c17482c30fba24ec2ce8931253e250430985e90ff238b23eec019005619b41159013123d15ce0218679128e0e7426785731262167449d822b0fba43822b9c5e3040615cc85d87ca8fcf17941494713849a495a37cc3750e41133e02186791076010c33c88a5101a02c4014812f01661be44688365099e23141cd83831bb604fc6d444cf86ca2344452880d016200a409780a70386133c46283831b52047c29188fe8df30ddc8db4679816200a41aa812f0df2428c05980a700320e6c389810f0376411c040807b00e201f433c8cfd1abe356c6ae8d55018e00e415181830882123c7974713805201ec00c807d0e251be603d8029003201f437c87138e261f5e08a81728e27428c05880a7038614dc84a46f9a14602c405381bb208e0064014810f0fae1c4c37c881c8e2702c401490a106c604bc6b446f9816602c40148355025e0e6c33c836b0df119e603f8d650cf2351a37ccd6b1a9a19e609f87d68523015c040807b00e201fc03e8e0b1b9234bc7108d9d1c3e37b40e580c7007203a422083d7206509462f08f4480870a4402186630d063d12021c0430e2615cc94f894110ae0944462824d0df2176c34f862684a3010c389857310ae4a7c4a088c5049a19e411a82508df31be449d8043253e) (q (ReplayFast.packedGroup 6 0x100c681898f0b86341437a884d893e345a37ac1cd03a2160438787650dea0f5c3a6c4971a21170e0528d0b0b86342419b884c8b87121c2018d0300b603cc67e807506d21b847778ecb1dda127c68b85c3092a343c6898581112a1bd63d38c468b8703cc67e84031a0600bc1328d11090e01d41b4805b0dc61db42da849b1a1e119e1eb8466814b029437a874d01e633f407b80f5005e2f2c3df85c31a091efe0c380e30f7d170e13285c318b131764448d0e98b7139c60e40a58e9a263c0798cfd030e100c681805b00ea03dc07a836917960294689848b0912343c68884e70b12490a2e0c5c118b31a54323474d931e345c0798cfd030e100c681805b00ea0da43a68c491dde3bb462c84cb09ce343c2c0923d0825316662480311f4e343c6a484031a0616040798cfd00ea0da40c390c2989303d407984930922343c6888e9924851d3633285711a2e03cc67e81870806340c07b80f506d200bc5e586470aa20994682890b1149100e45d84028d6b124c623843b0aee1ad2201c0f701ea00bc5e582310806343c2c7c5870b1e191a201cbcb01ee03d401782310b0a345c201874d188e263c24b8d111a26235c430498f989e344a3a6cc470052008c0be80c3018a2f2c07b80f5005e08c42c28d17092615c40798cfd00ea0da47928029004605f4061817f19fe104482d886086d30a5c1b4898f1a2e00bc3a68c490c0a08c2624c74d1276341c14e8c4891af343c11882330ae2340446b8c46984300c4017904b0b1a170417f8c20931f263c3a64c21a3aa30721b4c74d06d2345c4c7c29f0f690da624f874d052e008c014802f02fa030c1328d050532341c2c5836911fd162e17386128b0b16142c5474d9a0615561538d0b05522122210c5790552086c387874d184107762aa85e7006600bc0be8bcb18b233ec09b8df3084219ac20d81dd131d31662b88c59044a340a62ccc59189e071c015802502fa0aa462d807700f2341468882ad03aa125468080c3188e037c67f821b027e3b6c3618f1c98b70aa42468c4f038e1f2262cc02b004a06040c48cff1a16126c82e42fd85fa44d489d4c578ae216343d38d0e98ab12341558eee98a7033c0a480688ec31d842054c518d32342a0becc471a2605f4627c0d3188d31362178f9098873b3c78f474984f234120bec7491a0605f40cd819d032233ec6218d0a989734442e282649887395c67f47499886311c3a4813f033633ea068c0d1188d31264558d0a8e93066c0ce819119f61d2467f4c43832233fa3dac93b1a0d1d2649d87b51a2e311c685817d017a341c14e8c43063e1d22621cc471a160e7c14e80cf10da340401e926d04ce09a468281db1cde398412f8d0f0ae217147e98d108f6b311c0678d0b1276341c30b87b50e4a21b477e8f1d1a0124ee11b8d088e93033c1cf8749071117be0318021018640fc15d82b11a0a340c6838077039a24ec0688f9b0bde114c6894c218552121c2fa4c1d893a10aa596c199026d25c606f8f4e928f12241ea8466928310b4226842507b2343249dc0210afa15e46878f6b1a2d20ce15a8d0500ee0abc68382bd1a2e016414b80d9091a186441948438e9a17d23dfc36b02a91bae68b8619091a03642b882970182132c20d87bf19f601640c486eb1a060ad468281950f0e17d2375c18900b20c8c3758eef1df23c0400782208dd7002400586ea8f7f107c4214369988e163468780c5007a110403586c30d960da43938d07053209a4163861b1a250da6689836909161234687858d1a2d0da606f8cff1a26031401e857100ee0da4687832d09961efc15182a51092342a49bc0f523ad1efe02b87bf0f1233ec0bf818319fa342c1a1902286d3037c67f8d13015e00f403b858d1a2e0a9422987bf11a233ec273857103ce1b0c36586cd1db61e543bb89371a06163468b84530c2a16c470283691fae345249bc1cb0542086a499cecd00d524c65e584890916344468784df248524ae09f8925825e33ea490c29904d23cdc936490d82923c7a485c48d1a2523fe68482351a0123ee2da826491ef060c14e878891e701dc1518eee897b026c050848b091212346878d111a2e020492191ff097a341a474cf2d205523960cd813091c3104462388c511bb00f446848d7807a3f4a468c0d300d5233e06c8f4a918f15f410d48c58876311a460c269058d22ee19c8d08917345f468748b3892e0f9a455c3351a11229603b8e48913f341480f8cfc913316042498eed1e02103444ac01303a1224606c82a9087641e2444c48b1a25220e28b8e968bdf02642bc86cf0e1e1d342f785b70eea344242bc1c7039a479c68245ef8c2e15e414d85ee8be3185c2bc829b0f5201dc0058d051d22086c15b82670e1e09843a685b50be11ea614d805b0f923b040e381cd04ce3a7c68247758142344c4388d0f0f520f8424a861708e616d42528f8d0f0e1dd23d4cd1310e2343c2bc80a102fa0a6c28b8cfd030a33ec2738135063e087c42b870e8b07344c2b8829b110200841608bcb1dca122c2468d0f1a2e018c25e8cff01c21c0c68587a919f6066c27385831d0d2206000800b1aad12f62b8858d1a060a6c6898c4708a621ec68884bd110121ee03c84891dc912f66898c4708a61634681857103222f2c34c8d0b0b0633ec25e83231a1a497c7668fce8b07105c20d80210b0615c4031887b063e) (ReplayFast.packedGroup 6 0xda407182bf0572342c682836b080605522e1c98f0136343c24981231a06160402d8cfb030a01d402c83690dc21b8c76587650b8607446238013000a104c08f8ebe8b87026c687849300b633ec0c2836900ea048c68185810f8d048e4c783e700b633ec0c280750136343c1b481231a2e311c2bb8f24824701d402d8cfb030a0da402c814f02460f9c370870d23ea026c68780e3005e05f415e8231063e0bfc77c80fd0996133425d8d15093e14cc34c85371a160d2467f8389046e0e7c68343e781363172092c05b19f601d40c280e306d2016476c41238136343c444898f0ae2016c67d818500ea026c68783691e4a311a04dc05b19f601641b48bcb024a15c41f3809b1a06163468b812319fa01d40c2898f0dc21e1c49d8d070c2e17d2091c0f901f6163a04dcc47024a15c404d831f00b633ec01883230246342c68480990302061408d8cff19fa126c1d8901f1a0a1b3c76d86c31e3e10b421184d90b85048e02d8cfb01360c8c6858369024a15c41f386ed063e05f468481231f42341a091c05b19f6026c68483231a16311c1f381250ae20da4071803101a21dd424e87bf076233fc09f870b1d16048c2658423085a220477247bf824a0da41f3857100b633ec04d83231a161bb418f817d07351dd606883e700b633ec04d83231a1617c468b46ed85620adc6838d0501a222921f3c4870136016c67d8d13091212346888d1707ce340c2f7c32318a104960928d1284431c0c2f741258062126c212842b00b633ec011802909b2311c3148125014206040c48cff1a1641741108d068b17313c2524221988e313c2168f1f0253186c82241258062126c21584d900b6311c3148c4f084a10b42658cfb01c6310c091409b8936344c018809b084a15c4211805b06d2313c26c8d15188e04a4092862908a2341c3768e8b0b163b2c3648d0300d2001411041298062026c21184d91a2a016c0928e8b0c52114436486f08137016c21681291d161b24623809b1a06162c68386f10c52115c7e78d0c8de3034478f43e780b600bc5e5848d1a2e412c61082ff11060f9c07e458b805205f45e586f1055e3d04485858b1a25026e62381291d161b243768ecb085a0da43d487751a0e026c3784775885a0da43ba806a8f53245c3bac005043104a602d8cfb006205f45e587a91a1604a40508181030a33fc67e80f901f6311c3ba8d03024a10ac3df8589082217be2f78d16824b016c67d80e30996136431481248f7f1bc4683836900622f2c21585710b12087c68b870f0c32210a3bac09905761dd2094c7a91a1610b402d8cfb06d2038c0188023005204a409084cb0856311c2b88629027e3f5c67f8d091a1a344c82e803f189e12f468387a30c36340c797858d066a188444e47a9885a016c67d836901c600c401181891be20484265842b0ae2311c314813f1fae33fc6868d13097a00fc62786f10f46341c681861b0b1a3cbc310822b11391e8e44087c68de3016c67d805906d2038c01887a3055e0ac41568d031a1634140c480770de2263c77747a380b633ec1b480e3004600a40be80c3018a037c6898c4719fe04fc0c081211dc23a2c00086c908a601a23bac029004605f4061805b19f6038c0188bcb0302061467f8cfd1cd203e4623858f0856109426584d9085a18a45428f1e8e1324ec681458b8912345c688858d1842162a378c6e91e0204a47bb8df88bef08c4215831f099637ea201c6f31e020734052c3230431016e018805b1a2e1bc40528c5b1a1d0296052805b1a2e0af468182b91a0a07341b488c7014a016c68b80f319fa0afc68582b91a0a0dac20180e30bee1c1a378c0a500b6345c15e8d03057234140e682bf1a1603cc67e83690ae21efc384821a80b7029402d8d07055a0abc6828d030de21c1c3ba85710d9d1dd63788707014a016c68382af1a060ab468281cd108e029407980f5018200c474c842a8de303cc67e80a500b6341c1588d0b055a34141b5840301c617de378815480b7016c6818c4700ae03cc67e80a50576342c15a8d0501a2038c1148c491f65170e22a8d1480b7242c0688c470806016c0798cfd00ea0da477780a5018200c40be85c31a1e160444c87c7087e0c7c7998d148b87139c21584230ae210b47724403814a030405680f319fa0da40118029013202840c38d0b0e060aec68b8c471a06100c687844120f1100e0be85ee814b00c4011802902fa100c68185c30186031444a8d170f4634444288d0f0bee33fc4b88d07014a139c211842d0ee90296014802302fa170c06185f719fe104444a8d1712e2341c30c848d018a029468584031a0603cc67e807510ae1ea22fbc8951a2e242c0798cfd02fe215c44a8d170052008c0be85c3018603142018d0300b601d41b4802f0bed215e44a8d17080615e46814851912a345c014802302fa170c06180c5014a342c2018d0301e633f41b485810926215c67f817f10a11e8e44a8d170052008c0be85c3018603142018d0300b603cc67e807506d200bc24887a31a1e160442b8cff02fe17de37088a50f0e341447d85f690af0314208883f918a41e462347a3912a345c24885c3014a342c2018d0301ee03d41b480311796316421585710cca191c2a8883f0bea1e8c78088570435316607980f51d31214603a87c724820c7c4284895814a31422e1c5c30deb126c68745c39a26))) (q (q (ReplayFast.packedGroup 6 0x7360e68d06843b10ec46841dd925633fa0e6c709039a00840be85790afa345c68781d185660a3a0e6cc47039a017c030806319f6263c6818d0f0882077410e88970646342c68482391a0200f403586c303a2212210ec1cd188e018c687844100c2340c4c7831f043a340411c8d0883bb311c0e680631a1e11040308d0300be263c23281dd063e19b41a582391a02087610e803d1265077668481cd03ba02e40be8fa083bb311c0308d0300c6343c4c78d0b054e222426641cd8922345c0108c4702fa10840ee8d030b2a0aa40e680c3131e0ac46858493038233ec0c4832312161e8a249cc47089a115420ecd0d045b3e0c68a41dd8842124468b802102fa3d040ee8d0f046634044c7849283bb121c02d841d1a26137c01b8e89045a077226fcc471a26114c30a8c4f1039108621087088927311c01e8fd30e9910862488d17188e05f415481cd1e7634144c786cf1db61b0c2108d0f09261332210cc471282311c78f806b007e0704686862907b2115c21241cd9a26185421081cd1a0a09e40e48d00899b11043c244918042311c0be82b31a26030c627849d0932343c6888f310ec63b2c7e9803d1a0208cc68186cf0e91119e2738cfa88570f641f08d0d1a2211149194403853e3bba1f3c323124906ae245842f1ed9049e49d83e71a2a114424d806100ae05f45e58d07035610ac27384df19f618a437886c31dfa1b9c20185f719fa01f409380c28807313c15d82b5057a342c6828d17031201dc62a41ab87b2343401f83e11a220f9c68a845103550f9e7c1845309b23434921803f1a2224ec68381ab8c362032093c3e709da016c0be8d071a12049c3148339025d049e11a8d010d961c9c02d84031a16049c67d83391ea206ac0c18cfe824f1b0c2018d0b046a340436587270dce02bc5e5818903560c7c19d8331024e132c26688b88357031405681ab046239844988d050822388c67f4403815a08d468080c502fa0cd473089211a090f9e47f8389807a031403541d19db61d6c0e88013204903ee14d80d100b605f477e8f011e3e1ea407d862886d70a6c068857110f6160c688436999f6062443a42bf8a9615b210fc0791a21070602d817d1f6d06ae02b8e61193634146808077054600f475f412382fa01848d68d050d861d9c01080c31e820af46838d170c2e12443e540fb863e04ba04dd0b51a05016e5e580310136343c0918cfd01f203ec02d84870926123c68b8d110a2e1704239405b9a26263c0e081ab1a06026c687805b19f60da410f8cff0302049210fc09b1a1e06ac68188c50052008c10f8d1723fe341c623857d1c99087e689809b1a1e06ac681898f06d220fa0e0c98f0136343c02d8cfb099a345426581ab1a06048c67e80230052087c0c0818919fe342c29b8699188e345c0e08d131122341c82d83b3237d070629b80ad018239fc1c981590381087e0d58d030136343c1f38d0b043e0ac415b82bf1a0e341468b8077039a456a10fc21f06d60e2468b421f8356340c10f831f07ce342c04d8d0f0afa06ac681812319fa016c67d805906d200bc45287c91a0a072474f901f1a0209e4133839d1d86341a10fc09b1a1e06ac10f8d0287cf026c687805b19f606ac6818323043f087c1f38d1706d615f41b481ab0f8e340a1f3c1ab1a06026c68783690b021f1c1c4c09b1a1e06ac68185810bce048c67e803100ee01e41708d051a22125c28b84730b8e43aa10fc1ab1a06048c67e809b1a1e00c4060821f00ee01e46828d110572145c2398d170b8e160487582e0843f06ac681805b19f601641b48eef1e02087c68b82b91e86341210fc09b1a1e0da42c0821e83570f9c15a8d0500ee0da41578d0701a2016c67d80590576342c0c487890df61b843868eef0dd2038c2018cff073e06ac3d58c46835706240d5811f0711100e1f382b51a0a01dc1b482af1a0e034402d8cfb00b20aec68581890dc61db415e8d17024633f404d8d0f0806132c2668d150a6e104c3d98d108807311c1f382af1a0e034402d8cfb0576342c0c482b51a0a01dc15e80c1015a048c67e836901c605f43af86290e9614dc0ac81c31e0614ca1f3c12319fa03ec07c805b19f60da4071802f1796263c1f384031a2e16141b58231063e3be40c48c508807344c623809b1a1e24ec43043e79a26263c0918cfd0136343c02d8cfb06d2132c2668d1507ce04742018d17188e04fc67f85370826344403c86b48807016c67d83e7023a263c0918cfd01f603e404d8d0f00b20da40118029005e05f45e5858506d6127c118878901861b0c34c86690bfe0d24680823711c203821f3cc470136343c02d8cfb099a34542658d13131e048c67e836901c600bc20183e70302062467f8d0b0a6e104c68886991a2e026c6878d13131e00bc455887111ae341a209c4972521100e04d8d0f0876000403486cd0eee128a1f3c0591dc21b8c78c831f0eca001c11885710f4d0dae017807700f2312c68241558b8a4962092c57d1fbe48fc2094123824a170c68b81231a06016c67d818500ea026c687836901c6008c014817d0566263c0aa80c301be311c67f8d13027e122c2f78ee082ab170c42641259a0e049468585c3109104960aa80d10b86345c02d8cfb030a01d404d8d0f00b20da401783e70db604943b48d0504ca16d42e284671a2105562e18d170246340c02d8cfb030a) (ReplayFast.packedGroup 6 0x3c0098cfb01a2311c07d8123030233fc20881370d9a1ddc0e08d0f112221220e0c0d1002633ec0c08cff0822070430d858a838303440098cfb030233fc2088c47088e114420e413781a2004c67d818119fe10440628c47203a3c7c68688c508a208b468741238136341c0098cfb01a203140578c4700ae1e247778ebf216e1b0c780800509963c7c10d842d080a15c42148d0e81f7004c67d80d1018a311c03b8075013a341467e87d91da1026e007801319f603440628c4701be33fc0c08ed11a120c7c1d7806500ee01d444f4065802633ec06880df19fe060468980c5015e311c02b87891d7e1b0c001803f1e3e03ec3af8d0d087634542658fd71a1d003e0098cfb01a203146238d0b0312003c68380df19fe04fc04d87b5001f03440628c4700ae004c67d8d0b031204dc7778f010dd21e243618123015e070468681cb1a060c8c85a87c70f520294689857100ca003c10e8df11a1e132c7bd41cb8246004c67d8d0b0312311c02b80d1018a04dc3c486c3038234340e58037007a34040e6c1d301a202b405480a7188e016c1188571006a32741ec8d110f8a343a0e5c123002633ec6858189188e015c06880c5026e1e24361805b02fa3afc4958cff039a10420e0cc47007e070209bc1231a16004c67d80d10152016c03b80790002002c6828d11026e34040ea92191a1a07043618edb014a21b468141c181a20314623805b02fa0ad4033841103b904de16081e7047e03446858123026e33fc2088c4700ee34140068001018a39842b8861b08a601ac361875b0ece315c2fa8d16826f311c000801319f604fc7e24123802633ec685818901a203140548c4700b60c7c0918d03026e01dc03c80091a0a34440ed81c11a1a4864680821f082233fc09f81ca843f016c03b8d0503b601e468880d101524864680807519fa0024000831f002633ec0c480c5188e24ec07081cb0c52073436186e71be2132c29b8412839b311c06880c51f69072e0908ecf1e39070609b800900020c7c0098cfb031203440628c470382341c06f8d1319fe111c09f906100d1070609b8009063e004c67d80d1188e07042088cff073e3ba20e0c0d1018a311c2238129056a311a09bc01319f6062406880c5188e015c3c486c31a2604dc15a8d0c826f004c67d8189188e034406280a9014e016c5e58d0906620cec09b8d01007a114c797413783a623a2091c01319f6342c0c480d1018a311c85a831f002633ec685818901a203140578c470c5204fc67f841101be341c09181371a1a3f5c687843b039600040058fab122d04de01f82b5088e3cbc361800b1db60862091cc4701a2004c67d813f19fe18a46858189018a016c0be84cb0f6233f40b084d9188e0344208801319f60314687843b0396145c10f401380261c240e68123026e1d6c68981cd0996311c21d848b1e7d04de36180d10026037c67f8d13039a031462381c101f711444864013839a048c68380fb1a060a6c0e684cb026e1b0c3ad8edb044215f410d8013081d088621e81cc8383136c68a413780b605f40978c47039a034406280a9014e016c5e5866f09c2136c68a843f071201ac680803f038207644748d0c824b0344062812481f7016c0be88bb025d034612a8d0f093609546878c4701a203ec67d81891a1604dc0be818519fa01f4031822081f703ec0e6c05b02fa04c20cac3d9084503ee07d8d0b01a204dc12a8d0f00c6311c0be819519f6061467e807d0441065612a812389ce343a07dc0d104aa343c0c4846681a3344c09b82551a1e018c0e681231a060a6c62380d100b605f40ca8d0501f6343401f8447056a3cbc361807900163b6c6888219092a0c7c81f83e71a1503ee0ca8d0500fe344c09b82551a1e018c0e681231a060a6c62380d100ae05f41ec80fb1dde01e46888495207e030c68582b91a2e0b142b886eb110210b474342c58246340c2bc82e081f70654682807f1a2609546878063039a05f407d82c5084a40fc06184231a160ae437542c584aa1bd20cacd13026e095468781cd0246340c14d8c4701a2015c03b88a5032a3bbc2b887871dfa0ad468683d901f640447038d111a2e16dc30c85f281f7311c0e681231a06344c77e82b51a1a0954687842d08ae03ea15ac03f088e2342154c18119fd070602d817d025e0ccc68441379a2607340918d0305360344623813703820da468582551a1e018c24684891a2e34440408702838309546878f8309b234346898c470142095468781cd0246340c24484471a220dac921413784aa0704687411b863e016c0be811b1249047602d817d0996047409b42559a2607340918d030536311c068843b0916493a0e5c0570f123bbc79786dd0d863c040028f1f023e086209bc13119f5048e0e682c1188e108415e8d171a26048c4308d0e824704dc21082bd1a2e073468982bb1a160ad4682829701a2311c22981cb045234048088122826f108415e8d17039a344c15d8d0b188e016c0be88711a1e049c2b8841b045e04dc67d81891065072e03b8057007a09a40e5806b0d861b2c388872704aa3c3415482c5070a17ac3c4412383a607346238421056a341415e8d17018202cc030805b1a2216dc0918fcf1a1a014401a83d907be343c2e884410aee08a45a544219a2601840e6817d0042030c24d8d0f10e22132154c29911810a3e01f84471019)) (q (ReplayFast.packedGroup 6 0xb1631a82c48c33179430c47378916313213fc69f04fd1c8e1ab927c8e23031c925470f80724972386c66b245d02ee2ee80ba82bb058c0ae470b8baa3e7a384c37b23a11bee17f91d88197032c391406f829201ba37ac64d23c11bc62b589868ddb1a7c8b846eb8bc6441a372ce8709011b8e4188242824f145c09346e1809a1cda225c18524a9110e0ea8e9e876b42fc1778c6c87570eac1da868c887f145c7424437857217147f144318c7a390a08ec11d107610fc21b843119d5047608e86e10896110c67946e19cb21144673411d823a396a162c63b0c860b12349c3830d251b761ab83e68db70b8c0d983ce8d9f192c69246b58cbe42ec11a90128b8f171c53e469385e23ab2314c6af0a7518661fc90ce8bef08ac87d45f58cbe152485d9149228917ce32f8ea88be3192c84f45ef89ee468a2f5c3270f4a398a2e3c51d14e5170e047919a823b047472f45c19d9204ba2cac46f0d061a3c2e6458b8a56030a2c1c52b0a5a030a2c0c0f5060115ce1fc90a88adb1abc801456b89f213f4278897c8aab401c31344eb809e100226fc3530225133606f81c2897b13ac07591b0892737546cd813f1959124615d823083970e440e542bf8baa0afa233c2f10f5d10f624584a48857026c3208ffc884b01942c9442185c60f3a20ec48b1e8d104e0c081a6882304fc7884153828a054a207c4db1a9110168c38663070a1652201c3f924c90f9e35183c9078e0f2e8ff869a8763018c8ed43ad87c6108a1c4c01d005e04421c2c2bb1f2d0dae01780331fea10021b4c04f1f1d0cf66318c6504d2317a19dc21d09164292199c24d22a90cc607890ec831716ec837836c82bb03b40c5815c858b0f8c2134005800a2d2416285ad0b4e2e7a162cb49058a2e9216fc5d720fd0b162ae8b4917510ad6019825d04c60ae46dc42a988de3e7214dc5dd200909fe2fc869a84fb1a7c3724255a40a44cc48483fd22d108b635685df05bd08861bc91cd0635087e2b58eb081ef071c3288b7101ee1954553914716de194c5aa821f0b5a2cba0e3c0f70a46194c3288b590caa2a7c8a38b570c9e1a8434d852711da23ac2928397018646342d481c6843f106c0eec22b0b29076e2b4868b1f51074e2f280d0839b0de40ff926283970dcc17b921f06a23c1c1e340f78ca6194407b81c70bfa072a07bc6530ca2195432785a90b5e072c07b8b2f16aa2a9c5b7841b0456404a07bc5270b5e16a401086530c9e0734291869916ae2c943258549229a08ac323898901ee04c20e6c65523222a5c20d850108bd072e5b8852316b1071e6f78b74838304144e0413d89fa04f20bec081092e41620adc6830d160f1a09ec4f316c904de8c589a2824f065c8c14125a3f604946a5814718f104960a1813d18cd048e35783771fed047641d844719e9046e849882c81f73d5c18240d18c9a480a04ec2ed210a1eec735409b88de3e8a045c68308f9019e2f291c680cb190c31d834680b717a42a18572806f178c10190ba80270354201400f86ee0f2a005c3731d6500262f28484800b2d145a68b4716a5000e0258c9c80030004681893b00060022000c5550001000e00080d101be341c14e8d0b053e2122000c01301a203140548c47000222246878005082212f424680031a2e340c26c836918a10016002800981c20342002c0010142004c67d80d1018a311c06f890b1a2633fc68b8003027e340c34c90b51a15000e4448d0f188e123468b858d024d00060028d03001e004c67d80d1015a311c0be8001027e342467f8335206900060098cfb00060aa4001800f000a340c000806500120cf40058d0f01a2104462388611091002e0688411002633ec0c28cfd188e2f2c0938e690b1d00260688003002633ec0c28cfd001e0014681800100ca341c06280ad188e016c0be80091a0a248447f400982b606cc80f4003801e0014681800100ca341c0098cfb01a2031462380571d7e00dc001803f007a3b846868d01063e0732000c01319f6034406280ad188e016c0be8bcb00ee01d404e80010012341467e806703b6056c3618e9f218a1b9c2ec812101160eb47bc4005801e004c67d8c47023a1b2437f8d09000a0e741d88136800b311c0be80051a02072406880c5015a003c08e86c31db6086418f800b0136341c4908d050436004c67d80fb203e42740c28cfc8017004c67d80051a02072408e86c31db60864684800f01a203146238057027e046c67f87890762002a08ec0051a02311c01e801319f60344062806700d604fc67f8453082100160098cfb01a202a4623805b024604fc67f841103821b0c15a8d0d000a1c3c7808765023a01dc03c8d0524f6344208ecc4701a2004c67d813f19fe104415a8d0d0c52031402b8eef023a3e0c687843b1efe0872002c0d1002633ec6238123027e33fc20881c10d860ad46868051000a1dbc06f8d07001e18a4062821b043215c408d811f024a343c2f8861b0856115c7038d16800b311c15a8d0d01a202a4053805b038e001401a821d07b2343a0e0c00f188e004c67d81231a1204fc67f83b101a2031402b8bcb1db6002c3c4811b04323d0c0e38d051d3e09f413f8692801701dc03a800b1a0a33f43ec82188247003c0098cfb188e07041ce81230d92072c37f813799fe0604412412381a203146238067026e000409141cb876234220e0c09b1a0e) (ReplayFast.packedGroup 6 0x228428088fd023e213408181010342018c02f82150a6e363a10ac87109a60a6c2be877883431f44031806100be01540a281390346068463e8c730626085410b8501116223f23c1c84905351de6428893888630a6c438885108620a6c438816d00c60184011801710120c4c28088fd0ef204fc08f88a106a604548448c608ef30a6c43883130a0223f4256865709da1de414d88710a0223f42568782886321c41898537053621c418985070a0223f4404816d00c601840118017086222841a981151ac615f46b6443180c6018402f87ac86570a6c4388431053621c41958851106d0cae3e9882309a620bc05b80a9037605b4031806100be39ac3dc878b1b9a0cac1a988170f5b047c190478b90461f4c73587bb0ef621c4256829b0f0713b4204c06310850cae3e9884d0342068c25686570f9a05b4031806100be015408181011b9a051409c835318fa31cc40b8409080e073c10b8ed68643361c2be8d8e8537207c0b6832106c21934438837b06560a6c288432b82da059426988df06420d8447385a311c50c86269816511be21c443090d10fd60594011801706aa221c08a82ed2312041439687310656047c4698fcb06410cae32c806300be420419544d389a60594436831289a7134c438878310a2211c49e478390e2214426990cd06261e2c3d684d310e213b428388fd106e1d442ae878302da21340308023002e00941b2811524220e041d183a1033e0b046a8891e8f0712b44048783111e228432d8ea28f171eb4030806309a6119443884ed0f161dec1898507101223f4256845b07da413426481e701fe041443e8869106d1eb6218887089a7134c4388d9302ca199483987ad11b610c447847ad8f5a16a447c850112391eb60b288d30a522352269c16d10e213b485f87c30eaa1eec3978d930cca41cc26983810f5a22040f3886f0b5222f41a98f0510ed21be45a83531e0a21ba440c84d00c22362269c66520e6364c908887b09da42fc3dc87810ca6132c338850d0a3a12b4269811f111921ee40188758b521fd2439c2071d2521c60b28313213621b628e88d490af0e0c6fb8e629097168c49148418b5220a62ce893890430df404a85e505291fbe1be85e321dd1a5e350917682db05b4189851d0fdd0f962788fec874b148c189416d80be008c00b816d022a04946fe85371a8505b61f283a500be046c0b6900d00c21a5c1a2843110411a5e05c80b70d2e41d41cd482189da143441f851d0ce623ac3dc888d09e712b408f88288863140418943e58626403428e890e874b403405b80a903860f941d288fd0a36243a1d2d00d07ca02dc05481bb074a05ac218811f244e2282218c16d085a018c02f8dad18f2346c01c921b1b5d0f961d280ff033e21341f2843109fa195433987c10d7a052c08f90f7115910c605b80a9209d0f9605b80a90386148c05b80a903760e940b580ff03860dec0cf864d201a2134030805f07ca0d1483a83810c9e13f47f543e5907e222c2798673095a1eec3e1877b0eaa13241f68009053621041f2889a874b02dc05481c300be10c20b6d00d02da0e9237ac32320510e96189816500be1fac08d850f0477146c46a416d82da403487a884d016e02a43f581c30376067c0b284fd0476221c73388710f8643443aa864d06f60e9442583e50536238a1d2c3ed1fa108ee030805f068a48941c0816500c601841d187530f7a4384339865111bd05b60b6900d04760e9487a80b70152009c00b87eb0386100427e85371c9505b605b900d04760e9405481c30fd6017c0b684318a6e04920b6c0b70152403411d83a50376008c00b816d022a081c7d443a590e6489402f80610862008c3f5811b074a083c37a850e874b017c410423b82ca017c42b88db10da08ec08d87ea8477403487a8165110e21340cf805f0fd6049432a80610046005c08a84fd047619cc6d88e1b0f860c8c1d2423b80c20b04103823a90db4034436487380be37f43f548718caa19cc3dd872f00c20bb41828eb71e25215e2ae900d21ea009c00b840110da392c881852310ad21b60b2886191aa14a428e850890af13e427888d290a3141c18945df80c20902068c5df01a12136464851d0625212632e91970625211e03180610aa21814875484388b60fb4264483f8ca61954445483ba3fa0f9a419c5c90b9e0ae4928471f8c0a1c7a418c3f9208520760f384028ec30bbc3978f050f5e079c29e8fc2827b00c401187bf1efa498a008c07d21ad0036008800d0ec104de09e81368a672074299482d8c8e209625d84b900691dbe320876e903b1a8434d481195ee2c0c4808a588ab317642ac82590b9520361bc88108fb312ec07e47cb80fe3e620e0c1c112a513ce279896d09e2258a279c4f309fa2a923e4ca45148e167452047c787e6477214cc07705323bba1a8c39106a20f9a3dac6ab0c4e120406e87b48f8b1a7c83147bf86a640823dac48110e611f23d9c37d0f63280428e89f68f570eb42cd47a9829e1ada3d2c2db0d0a403a0afc19702bd1e8e3028fcc8d6f1adc1d147898a4614a41be89ee8f0f0b6c80747858d0a48e2100c6091f9907ce0f9820100691dd64e189548edf03f4700476d87060dba3b3d0ff14d10a8e15382a31c111d9687e8a048ec703d4596421f840e087a0a9c17f02a5029615380a48ebf17847f9474d891e36323a4c45311b9))))) (q (q (q (ReplayFast.packedGroup 6 0x200c43a810f07f202e2012c0b901520274013806300c20ef41d983c3036e00947ff846520ce426c0b78f030a19009608780b907f202a401383bd05ae018400b80250429015601380a905ae018400b80250c9a192c1088055077a090202ac0170c9a009c05482d7004a192c108806100aa0ebc1204055804e02a4087809d06ee05ec23b864b05ca018402f90fb00aa05940d0810310f620220d0cbd9180e0c8c9494165802e193401380a905ae00943258211073a01845ff8bb5181600f4208405580c6018402f805517f62fac5eb8bf9175e2fdc03c848f019e00ec0a281831d7e0a9c5f7410f80c6116c05cc3130fd6027487a81a1015206dc02f811b0a1e059411d409d874a027403080170046073c08780b9042e090205cc09d106e073c0548fdd0fda194c05c409d906e073c0548357107e027405cc7e101721f7c1768dcd1d71027641b80a906ae073c40b8823013a204a10bc02701520b5c00b80250472084480d908f0c960eea0e7c02701520b94031806106ba085c8048fff08ca073c4a288411259073e01380a906ba0dcc10b831d00c2018c7ff8465039d085e0118017022108561088240841b08342f191d2839f081c05482e5042a073c42582158b3e16a449a41cf81520b941038926804f073c01341f18bae15b20b6c6ad201d009e013816d015208548ae835710b219540f887b90f02426c3ef83130caa13b4280919f10c5085610a80a922ba0d5c189851d111908560b6802700c2426c27688ee83e3018c8928672804f07c4013892c83e3484c0b6402782da073c054806300c2009c01180250aba07c44a288292172116c11f923106ea20dc04a80671b7646ec2e2843e83e302a4031802508b60ea41169230839f02a4030835d0485068e2eb900282db43d40b681a1815205941ab835d0fd6221c42f84fd0caa041475d88a882db440c054881f029b1abc1bb87048233041475d41098bba0d02081c13f02722eb2080c11f05da0c1a05cc4fd09e21fb2054c0a901721f8a05dc1e71d2502e605480b90fbe02ec3f684ad020221c427684d30ff6194433987bb0e5e3c1417781e70f5e150c29f87ff1d261fd205cc0a901761fb4256810302da040443884ed109a134c3fd86510ce61f0c3aa87b90e621eec3a08165017202dc031830306a61f843f1839b064e0e0c233876d074615fc0848ce0820702a405d87ed020221c427684d30ff6194433987bb0ef60a6c03184ad108502ee054829b10e214043f840a9853621c4189850109a6046447a80bb02da13b408081a30f761cbc08180a9027205341a9888b064604fc05c80b700c60e6c2be8ce0829b08644314119820212b443884ed09a60a6c189850103461eec3bd80a9020604e420441038152068408c811f0202194c10b816d10e213b4269884d05360c4c28081a30f861d543e086bd0f761dec3dc832b017605940318055095a053409d810502060854326837b03e20c840e780a50e0e0bd41a686b3080e32641e0868d05e602e4031802505d60d9c18d8cc304ca176482a434d86a61f3a17ac0a50e0e0bd42ba87ae8643134c14d88710626140442684ed02023c2c0d142f38a8a1eba10ac84d02ca21c427681010176134c14d83130a02068c3dc87bb0ef61f0435e87c30eaa0684054811f029a041428e8864829b194c10a814c834321c427684d302020a6c189850103461eec39781a110c6041410cc73f1159085e0b6887109da134c080884d05360c4c28081a30f861d5405d80a90046005c08a821706a63a6c4454217820205b426980a9053621c41898501002e008c08a81f10ca203fc276884d03461f0435e814d0f861d543dd877b0f7202ec0b2811f042b0f9425682a7039e132410c83a7007e3b6c361891683e323d41a9907a834719cc85f865111e9068605d80a9020221c4276816d109a0d4c37a888a8297122c20540bb8626018405481a1027e21c409c8c61211a32dc863884d0346052c0f8806109a621c429a868d196a02ec65c80631966059425187731dda08540d584751961085603080630aee32ca0f8c06100c632cc0b284a30ee21da43a641a190e202a40a5816d02ca018401181a1027614dc6ec8d631e2e48746e941a180c214dc649414b80c601840a5848b196604fc29b8dd68297018465b813f0a6e3762054c06300c2017c0548d9f0296122c6d0414b80c2017c0548c7302da0594426814b0346008c0a28d451e2e365401e806b0d9a1ddc08081a11b42168c253414b820221c427681a10ca219cc3e086bd00c2017c0548c7300c6367c0b28da10296122c01d8f54815302a40d0c1010536134c43884ed0626140447a90bf0ca6485a054c06300be02a42be8c7c8153213405481a302da018c02f8023028a068401e857d1a9e3c5c6cc41a182ca01ac3628701020205b4031805f0046005c2cf857d1a9e04541818f171b3207240f840a990e202dc054806300be15f41a68d8e820305b443884d305361de43c18809109a02dc054806300c210c40828103020221f41a988a1034208540e18217027632642be8c92842f018c030805f06410856438829b02da134c3bc8783101210c40818101020a21f41a988a10cb21f440b2806300c2017c02a850111fa12b408f82151b3e31cc2038da101a640cc2a382f3119508560b6887109a60a6c3bc8783101210c4082887d06a6) (q (ReplayFast.packedGroup 6 0x4340fa84ad170213242ba838c83e7071c2d4800b0b3e2dac3bc89aa83bb12b427890bf0abe1eea005c22b0cda12d40e385a90b5a19c401081f306ae18241df81dd0eca2704894800a83bb008415b81dd0ecd18264f681dd16550efe0f984b5038e16a41df84ed09ee18244a943bf83e6071c2d484b5077e1b544a943bf838e16b401081dd015107ce25a81c70b5207cc4f6898d09fa16a44c682b714d637bc129c1050ce642cc75c87bb0ac218bc1df41f3838e16a43b4876513b6254c73587c30eaa1e0c4e0835303e60e041d082c104a51e0e2d489530ef313dc36a4769896a1da40e382b70b521dbe28e8a748ed3071c27887688abf1cbc1778f050abe1eba36ac4ad020a194c85f87bb0ef61b523b4d0bf0f761dec39787b90ca616a425687690daa04144b946d58daa42ca3b4cf050abe488225ac1c70b3e16a425a8b928e13127c7b1434587223d8c1e28345093e0acc06146d58ac2132225ac1c7096a130e2d489fe896b071c2d482b714fe2d8c57489a10ca60462212c1b9068b0d5c17183c4838f0d140e3841b8a3a27c21e7c66d05620acc21241c7868a071c1c7c51d16f9071e0e385a3068a14745bc438d87da11ac2618518838f0d1415b851d0696071c537811915b50d2e28e899283bb0ddc0db83570d5e0f241c7838d079e0b8c0618419055207721a2c3450a522dba1a2c9f9171a168c5c482b714f22d7c329899b02322b8a174c1590fb10ade336837b05ee00843df813d06a6498c11582b7068e0d2c38691e283e708ac1a2866d237a1b540109129083604c405e80ab04a609040f982e880170bdc00584b501d60d2a383c6fb23c912d61d5921e88eb12d423a470583721082381c2e5211511c623885c8823313f408c47018bba419a314c6af036e003a304c1b70c51181e303860901851bde30386f7092a3f3237ad05f04c50d461c183508dc317e430e46dd849a438a35ed25b0d351ace01183448cf30b3416c80c28c070af411f45df81a63f4a1d9c6a307660f2a250c391094210220e5c377039505860b092528203196c080421588de0852189c7c30eaa1eec3a08acd16822bec1898a988b87354488a882082cb0df40b243ada5420eb21c4c6410c8a1eaa18dc3890635104617184108b17279c27889dc8a8b17742a2853a802f005c3e54011802e00422c1c017107515fe00b882c8aeb005c412456d802e1dba2aac0170dc10f2e00b83ca83e7005c0f94547802e160a1f3c01707cd151600b855489a7005c7944221802e08820bec01702f90dae00b836a8663005c1984475802e464a001c0170005119600b88e8887f005c90c4431802e2422208c0171e910b3e00b82ce8813005c8fe4407802e48021fec0170c050f9600b91fe84ab005c12a43c3802e1c221e0c017193907f600b81fc8777005c8e643b9802e472a1d5c017231d0ea600b8ff4874f005c1fe43a5802e3cea1b3c01720b50d6e00b905c860f005c7ed42d1802e3fa215bc0171ef90aa600b870284ff005c74140c3802e030a01ac0170069043e00b86a1235502a60878529021e09fc28e80a884ff043c13f851d13c10a2600b85dd0d3e17e4481835b03c614b4168862284ff043c14483070d3e177415390670a3a078c59d85291686455c5938b3f14c609fc25686531cd909fe85f8b2683c717742fc846f05520b7c0f1863b056e09fa1adc017018202bc05f858a86170d7c8064307821e0c1c1858529164d0c2e1858307099602a21a8c24d03150cae19b92348617043c185832a869b1794747432b8a3a2d0a185c10f061614745a043218742091c1608dba861716a418541cb8cd2072a189c3831cc60e8412382c1058636ec510430b96760c1e28e810e8513043c28e8acc821f0a2432e8dc5021d0bd61bb9014821f0bd44f782f50512192408785dd1eca1494183837f002e34842ee869f0a4e0b4431185f90b86180a183d17f05110bd6144810f165e1a7c32482490bba419c88c8acb166242542818a1f164a298459981eb095a195c177853f1ee90bce6418ad285130a2459742a78d3e092431982db104236ec0ea82a705d7099492c82b70d350a9e34f82db0bba418a068c69f01a10a26087828905360a9c5988b3914c2287c0e3830b16690a9e2ee869f20ce277a14dc0171a42177434f85f90c46149c2928f288513043c4ef85dd0d3e025403382db2216418c779410f821e2cda10cc3772459043e0878219166216748c38b328477179487c4219821e2b2c59b917f0c921a748068af914c20d6c4ef8a9712fe09241c19189143e1cbc1618288842f0e0c7c042158bae1e8a0e7c7330f3a438a0e5c01707221b720d0c35d05ae07fc122416f8cd2072a0b2c5e5012a0a4a087cb31166e16a459c40b986e6005c3348350816f1994302914b0f4502a62859094813b005c7ad4063802e4682030c5d30f89017e345867880ab17643464027802e04348e7402581d604c2011c9370261005e054801706c6403400bc055002e02a404e837700be015404e810f0152008c0128ddd004e02dc1d5847b24de018428e816080c3018c05c8027021e02a404e80251bba0eac22f847b00aa49bc01180b72072143202fc6a322a5015604e80a9036e0c4a00bc0170152008c012811506ba177a012c05f004a015408780a9013a0ddc013817b08f60ee202fc0250152009c172908f1012) (ReplayFast.packedGroup 6 0x44841fe87ea80cb002c03282a50a3a00842f08f1b04aa00c474242a580ca1c3428e87f10016204c40b82a503ce0cbe3e986710de242cc33987bb0e5e3c1456f81050b5e260a152c00b08060a92174c37d0be10a96005806510261fc438686710de2143c3e982a505d21f642a242e9872e008408742a58d421f8a095c2b30c0504961be8f6480cb1fc4386800b00ca17841fc87ca80cb0ba4092833700ca0e043f8800b054a04ac33881e70e1a04dc28686690fa60cbc1a18c6f033e46fc73284290f5a1ac4580412580161fc4338870d0a1a049401085e107f2095422c80311f4d0496174800b00ca1fc4095870d0ce204dc28683990cd21f4c1a18125026203ac0828d78824b0cbc09243438ce226742d3856e865f079c32580ff1dc643cc8e090b3084e159432986511b6e2ca2174c70d0ce21434005838b0cd201940058209068a17fc01082e9046a0cbc11c87f1054a04ac338870d026e14343e983cd015a02f406081c308521ac42b781051af635bc6bb839f068515be4c18984879b1c348f5800b0fe20a941018671026e1434334831f1fc61af4342914f0fb235ec6ba8d73079a35821a2c0210c860d12174c00b00ca082438686690ade47ac174438b87f21182174c00b0c9619a403282e904061c3433881370a1a0c7c7228d791ba236441c58e2e8adf00841a48223068b1fec1dc412b801604ac032432f8c963b8c3c591c085d33b8c8e080eb044504ae2ed87eb0c021a7c0fb82090cd2208c3b2839905fe04ac2ff42a58cd200843518391054a1af4172900e854b072c1ab80ad017a06f41a240658fe2002c201870d24ca46a43f087d30dc201941528337065e19c409b850d0f8215bc17487d91afe360421c89e08adf1fc43f0867100ca1c3409b850d01fe151600584030e1a49948d487d307220e0419a86b105820d0c1d087510ea61cbc3de873f0f050d0e33887ad10222b1a152c7df001615a432180650ce21f8438681370a1a1fc420186e106860a9440f877c854b002c032839721221c3433881370a1a1fc43f084031c5e01dc2b791a91c9e01741a18db10dc200840768dd10f82061429586990a8a39540628e53054a123421c86150db1019600585e100c91a0e329865116b101963f3868500ca0d5c005856f0d061f843868671026e14343f884030fa646a43b3833923d6453c3ec8d7f1ae615f44fd476780161b8420187e100ca0d5c2b486430d061fc43868767103f0ba43e047678ce204dc28681bf18de1d9a3f3c7e10fe21f8e33486bd0d36089c159823e80cb002c2b486830fc21c3433881370a1a1fc4334822300ca47ac11386bd0d0a1a8c8a784030efb1f4c3ec8d788d07002c2f0800b0fe21f8434180210ad215bc3208643041e013c07680eb0f1643143f182370d0a0a343f0870d0ce204dc28687f10016100c8d487c10a3211dc358877d144a168c51146838cd21f9c34186bd0d36089c159823c8fcf15a42b7850504451f8600580210bb61a7c3f586010fce0e643f047e78d3e002c2ed87eb0c023f0c3218641226647cc3b2881f0fce208e01087e0903f002c8f985db22661d947e1869f0cd2190c010878b01d60d2411b900e902f1c346f786530ca216bc59448138d42149c01085250fc1202629280c290073e9c22d47ff8566090a3fdc3f720851fc6005866904561c343fd90e50fe11fee005854920851fd68e081108fe3152480983d922891fae34f861c8e1b1c3400583f90fd51fb67b785a3133d1fae00587790bc2410c2a6852925310cd61228335047d1f8e334834f044e1af2386c5230e190d0e19b834304811f86269900e8e1b1c3429885290f811b862f086e08fbf178400547d986061c5c2d3911c8f5b168c2d78afe8e1b002c3258549239208ac38685e10f591f4e3e985a314c91f4e53385a715111f460a789788f9f13f485947cd8d5e39d23e5c45b248611f23e2c20724c51de6337864b0042152c2ea8e930e161de493a913307bb1ebc21f83dd10651f063e085a30b5e2cca3e0cb410b4e2e4a3d7c20903ee00d23d6c021217644cc10480348f570fe478d870b1d2e11623c5c6430c7610c4075834e8f0742fc56447798c96152c8e44769983a18723b3c9490b4e25423b2c021006a10c41fb90a88dc300842b783f70751018e172816c8017008400580630d56071e2928527038d1826355928a876b13c44c542b789da0e320eecb1d0b4e2bf2031c2b70daa02a4304800b0c4e19c40ee8b89171619442a186e116be018c88784ad15c60ed453c41dd856e1b5405486090ce2167c3708b6100c6194c57281dd14f51b86298800a8dab16b486940638cd20084326835305ee0dec09e92630a1a018c0fa846507c61172356c5e72429189e34f85d30dc1182630489f88a63177434f80210a6214bc26986268c13167c15b89fa8abf1ab40ad861e845f19b41a38349045e04ac6e54545833a13de1cb80c2896b1a2c69443bf811a030a1c6c0210d56151215bc7f3001502d635580b483e7014411f41c789a6422a005c00b0a46071c0f982538b3e16a45c941f38016148c0f984c3038d07ce0e385a90b5a2d0400582b7038e16a48b784ed14fe071c00581f30a5203da0f9c5a904a62682005c1c70b3e16a40058a090016071c0f991af06a60bdc2d4859f16d626ac73587bb0ef613dc010837b0f7e3ebc09e806301fe))) (q (q (ReplayFast.packedGroup 6 0x148c0b8431389e61ee20b8c31b07ba002c6f78171062625ac4d689a7131a15042568e670f76119c4b943138636002c189842886870d74357834286270c6c1ee8e670f721e046f7851d234a3a8c5ad4171863605c44cf84cf016a002c189840303ce0e9c4b5910112c10e9e18d800b15720cde18c8a7e86270c6c05a800b00420fd41d39173066e178c2104171816a05c4280851b0f5505c600584cf016a03f601083f920860c4c86a875f0c82190c218816902e2352407e43a78c860be417d83a722e90fd68048eb1043e04341fa455f816a151610384028a632da42cf8b6a89cb4a544d343438cca14941a144cf863627fc28e89f487eb0fd41dd42a5854a139426785a3137d139605a90e5054a133c2d489bc899f0a9418d89c087330e642d1926a854b02d400582a5099e168c2d489cd1406195420181e70e2e1f3c4a844cf86360e2c6f780b50732100c0f381c10f9e254a152c2a50983439405a44bf8c22164a152c00b054a16a44a784bf1afa272a25fc2a50b520e2c239c52307690a961c5831b1bde0a921eec4f109fa26321ccca090b3e28121c5c31b016a0e644ff90e507150f360058abf0b3e2b0a1ccc9ff071b168c4fd42a58016273c1528952871716a44fc43498ca61954551420d86f208321a2c7950b610d063008620865f150c838431b863602d43f985db07f21c5422d846109b2490a18dc1c70fe6213c197853100161fcc1a0869f21160b0433987c30eaa0d1418d8b12868b002c1a086730f861d542cf8b1506370e8418d838315c6167c57243418ca208f219bc021040e0f0a18dc00b06350cbe7b7859f05e50c6e55a859f15650bce27e899a85770b94122824319360af415d855e85ab0adc10281f503b90ade1bd8faf063a04341dd41dd86f6009c1dd8316824b0be418d40b98e7a067416a40b585e602d405c8671000a081c0b680b50a8a0bcc05a80b90ce20014103812502db00842f0926507fe0f0a092c5af016a169c1798a08816b02e409280b506f605b205ac1dd0bb60bcc05c82b7065e02d43008e7b0a3a0d22197c12513c10776054812581720bcc15b812506f6169c2d6800b0bba3e5455e834103ba13b41c686d4856f002c27281ff05b6398411f423d8ca6195455041258b4e0bcc0e389fa81730bcc05c81250aca02a432585e3099e0df411e85a31eca2d0211ec2f30152178c267837d0c963d9459e416d9f2a02a2092c0b905e616b42d785a702da2e7c32585e317260494504416d8172182405c823d02d909561018820847b08f4325869f049108f617986d482db02e4179800b0ce20e2c3d282db04061bac730823d02da0d9205cc255073202e41798671056e13f42b740b98732002c12a82f30172171c3e98a0f1492294419786ab0e06296205cc39904aa0f742b282f308e6195405c8337079a44dc25f85a30982150c5a8433785e611cc32a81b706ee162c2d18337068a2d422c5cb4b068a288a2b2c1c704a90f761cc83dd0a8b0bcc267c9e30b46279205cc0b90b462b3a239c00b1536168c54e43dd87320f7432a80a913a244dc33987bb097e1d821e6cb4b14462b3c1978afe873313e41cc85a704aa0bcc00585c70fa6285452b8a4f0d560cbc3818a5e8733169c2d7825505e60e641e6865508e602e45218ba7065e2c840db8377068911ce1e6884f102607720e3c6ab0042071a0eec5a70b5a0bcc51f8b9d15da0cbc0ee43cd8b4e0bcc005851d155509563388835079a298c1e68473015235f488081e70bc209542b4447380162a621eec00b13890f3627c85a705e61b5453d85a70b5e0bcc5c9800b05e6169c55a8d7d2202079c7e182558a7a09521ccc2f30b4e002c4e687171af90e2e2d385ad14050d1675d867301fe1eec0ba87410fa10bce1a2803705e50c4e32584ce85e70bcc1a2820707990bce189838b073211cc00583dd05e6148c28e91b485e719c486f90e7238a2884161871305e50f7627e898486270e2c239831314c214748a84313868a0e2c1cc84730a8a002c18983dd0016147454b431395320c4c73345458ce2002c2a289e113be146c2c54545936e0f744e24473873211cc1c585af096b1dbc53f447389f216bc1c58345001610841ee84298a3a2aba210cb9716322ae451d832f15d10f76210910087330d14351839907ba0ddc7f743dd89f210a21ccc47307160d14325839907ba45421ccc47307320d14325800b07ba15ec0f39101153111ce1cc842993c214744ef439987320ddc3518fef06890e662d7838b068a002c4e083990843079c2bd44078c960f762f087cc879b15ec1a24399a202273a1c7c2c10bce12d21c5d20706890d262ed83f708e61ed21a2c0a90fe616bc2d6838f17190d0e1f38583080e1082197c24d0b310c6632a82a585da348a12ac4bf098108262d680a883b703ac47240b995e6169c56840658a9a1fea005c70d0cd2002c325802100ca152c2ea92810c4e3a4c38592752266079c103820901720bfc2bf83f90d060cba05cc5d50a96192c1ee40658016019410386710e1a02e428e840306a60bdc10383190f8a1a2c73d804f0d0a0734287853b1d6a466a05cc0650016081c201800b00ca081c1a982f71f5e008405c81bf0e1a19c428687c50d161a1433483191cf6013c08880eb06920e6412a81db0fe20b1415243378b4e168c51242a582361ac42b742558042) (ReplayFast.packedGroup 6 0xe4c1ca824084970b9468f83410811068e018835d01160dcc31f83170342081408840f18d46102406181910791022e1ae81a1034607d410282071b2e00648bf83730c9a0f9c045824b006a07741dd850d062e1fd40788ea508be10642c7840905c6090a125c08b003245fc28683f308c1022e1ae83731b2e1a8c04585290db627ba0d1c6a3034507e636d83c9078e0b4c0fc424187e611649218415077e11fa105c46d1f4507f62ab85d083f306b40618415074d06861ae824505c60b4c1ae8d310c7e487c6cb801906e609042c1838b0832092a08ec0b51401022e2978582803310c400c808b06ba048c0ce801906ba022c0a681230562047440c83730a9a1484061408b8342022a084c2b703f2082c0ee408b8e4200641ae808b03fa0dcc103855e811700641b9835d02120c5c086811d01161444054835f0589042639082fb0c7e0d7408e8373102a18fc32280a9106a144423983130521006608e852306ba047400c808b8cc2205200cc43102120064141901106ba0dcc1d8820703ea08147a6808b0aa50a0e17c810906ba04741b9841f05060c7418b82fb07550a0e08e810900320d743268245009a0c340fa82930b0e090a00cc10906ba0dcc00c8331063a0c5c14182fb062611fc1f083aa8663042400c833106d1006600c807b01021c8423f8d851e990da680882d722720f1410382051e9a11fa198c11d0cd619343cc80a906620da418543318f3202a4084835d06e60c4c18541098212365c19883db1d6200121edc11d05f618fc3228472878b0d741d882d304810cc608e866b06ba0dcc1ed81f5040a0cc41e28316866319ac198851109790f6e08e866b06ba34c41e2c64505f611ca17cc7210bca3d12120cd3104820be411843b186ba0912189c31307610d7e2b7840086171444162c29108aa11242278cea852737d423a8034843f40447038ff8823b0c2c287857f023a087c1ae829307ee09440fe429386e6087c1ae8313080215bc054421f843e1bc4054829186be11142268cf8824b090c2a986e309221abc09242018b1632b2092c56507890476092835d048a0a44103820503ea07fc100811d0151050e70d81431b35080620083db0bae36e42ab84350b9d0476148835d024a08040ff82c505260472162ce8720ae0b142e485d10886056a149c1f5024a0d741b985cd0a1d0806092835d048a0a441b98417040a07d40ff8201052602a2100c55108020f6c100429383fe07d48c3850f0522047474385510403175c7d1820104b904961ae829106e60b5c16985db243e04941498d31063a0afc32191ef1f26007c2f7860104620902300d1870a1e047405445ef9d0e450c2e845db85ca081c2ed80050522176c10380a90a1e1ac4743855104f23e8a2edc35d05221aa40f8867c8aef15dc2bc857d1ca115de70a85771c39173635490a1230e154a2c5ce150876386221ac2b904b90aee2e585cd01020272148c2bb086a0d74148435f9cba114c67642bb86ba0aec21a82e5040e090c310835f0d6202a21afc58d20ad0aee21a850f06be369485082ba8aff0d7c73e4435816a10d22b7c3d90d61159605680bd0379157e2f083f72015154e1218491078d153635787048a8b07249339288886b151421a84ed0de20d7c33f44358616279c1ae854506161abc1b98435068605bc6cb44358a1e0dcc002820720123e4c00f804f084e10d4725454586ba28042858e7c8a37020423f443599ba10d4727429385260c721b0c65f06c219ea280c82102ca0ab490744f3857a1a6a267cf05151d13061f680088637152418d44bf903a4442239c51123610f067e883c100cd0cee1e9833a88431a7c38043cf8d4a1082157c2af079d04f61bd813c86d700ac1b5441d819e10721d4c065075110c6351816e88530cfc3b14421a1b215ca19dc43b06750dae00e836a81ab035447b405f8d0a017a0fec1fd056d105e1ae8549040e45d48048293809e3e4a047c5e5011e42f2132c29504ca0a4a1fac1651042099616682648717183c2c140538122014a1a5c50f0a750c4e102804f063908f65148b73049a2b62099c1b721d203b492940fd95e6167c57740b5816a04cc2d1831301fa002c1c583f50696293c4b4810509fa2aac20181e72166146c11e43f5816a1514189438b8266168c07e800b156a0d2e2608313801604cc2d480fd062614745544313801604cc2d48ab301fb03f409985a906260fd4179431386960c4c07e81330b5229e418c899a862703f409985a907ea0bcc1fa831301fa04cc1c585a9016a00845b7899b1cce1ee439883eb05aa0d7458984170a522d7a20bc69315c50fae2a9841707e612e41f543f5869603f409985a908e50d2e09980fd0b520d2c2d486550ce61ee43c085230a3a467c5ab43a787e6116a189c0fd0266168c2d48b89026603f42d185a9062613f44d24313826603f42d185a90a462d9c4d28655062619ca18dc6650afd03f605a90e50abe02d418d81330b4603f43f6840303ce440453d42a58cca12fa07ec0b507f23c6c821854d01fa146c74240fd8abe0a9405a800b01f90cde112823e82e305e48df8010826705c4099831b0a522dd2099c1710636002c0998ab9066e2682099c17100160c6c4d08ab9063605c4338850d099e267c00580210266399c3dc873106362d8c58c869315d104ce1ae82d5006204cc2f78b6282e3)) (q (ReplayFast.packedGroup 6 0x18a4250808d026509660db809524a6179448c424b812a17940db83771bfe4372116c1d505d5070611686550b52070405a85d705f6092c4af87a324fe091c2378213161e2b7c7319069064d092e2ae8398845b15742d480b50c4e0f34302855105be2aba0e0c0270b5216b405a824b045a130c1ba82670bae0e74357868d022607045f282d717be036416587290951092e12585a9016a189c4ff424b816a167c2d4851d05360ad45c0422f8d4208ba120c78906fd08be29380d10dae149427b42278b3e16a454183cd2236290a110c00b05f107f61c8866904423d8c1ab860d044e07f4359422186ae08ac2fb91bd11c9082e17182d30ab6030a103c2ff045d07fe013927282c312b491040c18cda3b1c6f2826304c239cc37a81e101820bf44c484e3071104ce0db813302c107f61ab863b0c860e440fe86bc83eb0e4433483e683df04144b741cd8bf23bfa0dfc3811f0d066615081ee827b1a6c26a858482130424131410d8c0a3bfa085d29f01a3183430580c281731a8c1c99208816f190c2b6408b895a27a203fc46f1b8100b638580b4804f042c016810d0216009c016c69d06c1009e013807f05ee042c115911f0cca0d1c0cc80d1005a04c4014813d140101fe0858665017200b4013808b0c9a06fc1bd906505aa00cc018801f097202dc0ff807f0a0102de068808b0216009c0df802d016e2e640e68b8f0a82081c25941bf805a0c2a03fc6050bb201fa05cc0d116ee00b628e810b005a19b417b8027045603448f28029027a27da016c51d02161a840e982b5011602e4068802c823718144b3869704ae06fa013c10b0c9a199412c81f5023607fc4108249004e140411b86410d1e164a08dc08b01a207d41a982590842042c3cc8b8f056a2e6408d8541040f2aec5b28aeb1636196c10341f584b20d4c210837b01a2022c3268f65058a179428e802c839b1e64085416d93f617a44fe410ba2fe042c086c52301a214a45bb410b84b20dec068864d08420c3c08581ff041617942c8801d1eca2e6c1e181cc82170c3c12c842106f60344045816d24c6079c110864d04b205b43df810b0cd20bdc086837b24c607d43e284210482008400284650a3a143422e422196222e1c5c18ae114662e14161805a82db034418782590842022c0b68221023600b428e8b9516ca2bac58d8abb0a7e1964103c693095a0bc4318402d96222e1c5708ab1146600b45c2416d84b2081c0b64221963e0884837824a804f022c1bd906503fe023c013430f84b20dec32682c5084203445cd887303990c2e0688a0084b303443d84097803a025a125cba3174a2e848aa824b174508865608ba315e2430452042058b9e1724306905483f308c424884f2839b2e3c2ce8b94837f149c1cd417b9ce63b1c34d417187361af208dc975136225744b6897b005a26ba084c25d1d3e02f4060860d0a650346045864d0ce207e40e681ff06f202d42ec859101a242ec3028551223205c418a880d1eca36e408483bb009e06fc0bd916b0a1a48dc08d910913f105ee338830b015105c60fc80b501a218142ac85510cca17642c8837903fe19346dc927f046e0a540498221238200d2068c0d102e20c3a068c0d103f105c632681f9011602d42ec83791eca07fc0478591004f02544108165059a09640b8810d004e11b41028fc882e305c40bd430f861e0e62188c54f1ace325409d8d8883f307e4187c207061b3a4c05a421d807a087215dc52707f9077604e81dc80ff0aec03f809d08e200d20fcc1f905f7189c05a42f389e213e459541fd8cd20e5c113834683f3002c0fc80b50c9a07f41bd82c483fb07e4186808b016a07e417282fb03f90b9633286050aa20c3c2c941fd811607e428e89f113a6271c4eb83831cce1f0c3aa83a113660b0c2cf8a0883f30bcc05a81f905c902de04586650c0a154433a830f05aa166c01983e103fa3a7c05b41f986f6022c83281f8861f154430286651ce2172c1c2914a85f32afc2d18abc856f1db415b8e6281fb2d3c07e42b58cca181415a42f385f202d4179842103c627ba17cc0b505360bce1a9808b05f20bca186c6a1016a175c833841a85f719c429185a905210be632686a1016a175c83382c5061e0c4417c852305250be628e89d3138e275c4a5859921ee0e0c73382f1048e1afc3e18139027e1d541d082c1067a26ca179c08b06a602d42eb82e520ce0be41798b6f16262acc2ca82470b322b8a17cc2f90b52267a17cc08b06a602d42eb82e520ce16a455c86551cce1eec57482f90b32091c2ca8b7485f3175c54a8b090a5211bc58387a3095a2c5429f846685cb130c4fc42c58bae3d9215bc247029e10aa15ac551207a39c42c94293876a16a41ee429187ba46e2141d0570c3907760ee803484972bc41268a4084830f8c744917c841707fc1fa4205806600c41ef83c1034107e616a81f18aae077615a820a834700f42ef41a18bae3e8c21a85c882df175c24241258b3a26c2078c5a909c9022e351816f06e60d746cb808b0a9a03c40918525081103c6045835d06e6365c1a1854d049603c4103917f024a281c506859d1415049605a81f1011503c61ae83731b2e022c2a68e950c7e14942c1408b9b2e0dcc1ae81a103ea081404586650346077409282d305c603c429589ee83470dcc1ae808b0cce19943518d97003245fc0d1850d03f2) (ReplayFast.packedGroup 6 0x5cc0ba807b0d0a00d4754845722d909f651d8015004e284c50d82ef070607ec120827d0e5a3abc07f8fd902e909f628c84bb0c8a005450d80271dea398c123913122f61a2c24191f7012215d2059c0271426005450d838305de44447c086bb1dee1ccc396819f029e1e343ce8ef5056e398c51c8247209a15041f680210c2e16e405984630c8a12ec898917b0aea1a2c0488482848328d40138a13002a286c1c182ef03ce44447c086bb1dee1ccc396819f029e1e343ce8ef5056e28e46c8904d0a820fb430b85b90166118c25d8fd922f507ee32f86490bc2094485d83910a9236fc0f381590976470435d8519033e42ba0f6c15909763ff20e1c313002905b60c881c2823b00541898a28816f19243528e81002a0df4514868b0d4a14ac13e908b05ce3d1429680c2816728a42158519253628e2049d0950a52142a03fc1e7061900560fd89ff13de005403f89f90c961784346869d140202d41698605071901fe00a82cd1392009c4dd82ed03f627fc0e08a010c921a747a9868d13fa17944da81eb00fe27648c38da313f61e6c19989d480ff009c4dd82cd0382280432480150d3a1a342f289b503d627240fd89ff0586085c4ea4015859a009c4f7807f13f20704500865d1b8a276412089eb0a5a024c37785e7016e04744ec8689059a27244dd82ed06fe02cc00a411d823a275205bc2cd038228042a0853f13fa49c44fd4015859a272432d89ef095618ac25784b11ffa14644fe84630b721e6c3cf8ea70e761d543a380148167275416689c90cb6053c28a8fc70eda191c3a1853d095a1e82049c9ef004e26ec16681c1140219746e289c9048214b484a850b081e2764342811303f627fc1c08699227e26d41c2839b0166101404984570a2e3f62059c1fb13fe16744fd4093816642541528405016e115c0498008823b0b344e4865b08ce1ce4349894c802b0b344e482ed06ea27644ea838322221db475790511a820e8c0f681e9002a0eda03fc25113de0e4425d82cd1392009c4dd82ed0d0a04744da868b226609441c88341003607ec128868913fe27bc0a780f913aa0c6c0b6807f1d2505b64fd89fd02da0cba1a0c9ef0a5607ec34580650d12009c4dd89ff059a14a47fe851913fa118c1ca81e707321ccc3ce8dbd13f619942a490e5228a27841a08235201a14243584399859a44444e4439593fe100c85d89e10b4a27ea1c8c0650f5e0ea20fdc9ef1a421a7c0fd89f90d9e0e2e29582898a5a134c3c241fb83f61a7c144928b13690a260f582cd13920bb42ee81c1140244644fd89ef051227f43c785a107da27843a787c710050b361aa800b140107ee01389ba83f3009c1bf41718bc6192c01b8787040607ec74992750c763a342f8811d0716198c0b881f9059a08fa1c5ce93016a1eca08ec2030c3217c43c492750c760994749850b1d5204721c4c64b06990996865809506fa178c10181fb04c90c861c480ff0e7e1cb43978ef50ea20c847c34389812a0df46a88179033e1ea21bdcb950a3a2e0a185c64b06150dce4a780670ee9088e01385c68413082454341a18ce2002c16a836481631854252405fa53e009c3bc805e80570e4435783570eba148c1ab802700be00ac0148081016204c411181a086c30ddc3258d1c85e70dcc5a98b4106c2148c179436186e62d4c00580a9016a3a4c0f38a9d0caa19cc3dd872f22220d821b9c37306c10de66df8f830d690dce1aa8a9d212a13b44c2810516823f2c1af8369895a040217cc35905f10d860138a6686bf2c9c28e8b2485430a84749435d8aba02a21a9c1d70b0109e613c861e83b3191c0ec80f9087d07f60fe820e8693002c03343478ed2116a150c1d504ba09e46c885fb0ba6187a125c2a104950bfe2378fc905fd0d0e2f090da86830eb4211433d83d60bbc3c7433189121eda18ec42f08790c5e01f8069250a033c6ec42d7870a1bba0b8c69d0cba149c0b8425583123cba0dac2d704a9017e1ab81b521420d5c0fa82f9026e143402f8d7900161dd2129c63d04a50c5624f86de825b19bc09643138c921a74124430f8d4e198a185c5d50f990bfe2f0854b057e11bc10242fd8b760e0435642f986ee07d2175c54900ca457a169c54b05bd0b4658482c314510aee0f3805a85270fdc1ff83b8825b0bfc09642578bae11bc048848084a719043228706844f11bc2404209951a167454541fd85ee3ec480041b583ea1a2435785231ec60e443848527084a0aec0fe80c2835f013410841198bba02348cd4067816a189c03340f1812a0df46a882d302ed019e033855d0411019e08c80b51056019c0e0855d044e06bc0da829301e21544303916a81e3157427e80f0844f046403384ed09e9019e0e080b50232089c4158067004e094a033c1af00ce11a4168867904ae36ea129c09506fa35440bb80ed041e3f4208cc0b504a615442ae85ad0152260401385a9069229fc57481191341089e05a80270aba0ad411342e39e1e1c3a16ac02704150a8635781d284170704150824b04160a8605a802103820b5404a85d721ba0ddc1508dfe85ab213c2d4899f0b5229fc2d48ab90b52446c6be810512b50b2e2f280951aa2494c07682ca845b36ec116882085a703b410742cb832e391a150c1b3035a0b5c6dd8257018611a4033429b88de175c046848084c303ac8bd420b8382147429285270416)))) (q (q (q (ReplayFast.packedGroup 6 0x854572859d15c5027600e8267002a026c0f185d700a60c7c01a8ae916322e3415b80670e862e6c753869d2226419c53f409b8bae014c18f8035003a00545848ad90706026c5b7806716ee1a748338a6d03d644fc10b8b750582018204dc053006a2c2456c8383003a099c04d81cd16ea0b441d08751004e1cbc53680bb1e09026e56c80351612014c00e8267048e495c1618b750d3e0a8202dc2c307061b0415b405380b6014c02d8aa7002a026c55d80b500ce07b455982510721026e00e809d00b6030455c82c3154e2a4429480fb0136085484a8ab70a16439455981eb01a103ee02d8015154e14a400e8a91013a030455c82c30b3a2acc12890950722142c0f6840305762ada060c05b002a00741338aa7152217740f184210d3e02d455b8a4d0a522aec29590950a160a2c3e383cf0bfa0d1c55983ed0679027602d80351529026e02d8ab4812300d458a407d806a2c5a02dc00b00b61a7c03e866316ed01f602d85dd22321a7c0058663002a108400e8a8115d60dec0488f0503ce07ac03e8b8e80b7002c0108035003a099c00a809b013a0d5458d8b9b15d60dec161859d171e17841c8913303da098c2948b990a56093402d85e90a1a04dc0f38e3d0256184a04ec00b0139026e005809b013b0d545bb409b8042007413382150136192c2f090e50a9203042b383ff0526079418d409b801603ec04e809a81f70d545cd409d813a00740f5800b006a0d5458d8aeb17320b0c068409d80160272048c72d1dea1ccc3ce8b7715d6007413381e31732150c1268090813b0d54072409b86aa2e3a048c2fd1f0d013652e8035802a013404880b50069024635185d708de0a6c75086370b92173c8e1801680a7009c5264035806a03941b190a100a600741338721002a0bd410c8035004e171c53f8a4d05e20244029801d049a0db43a2879d006a45548c38a7a81231aa400a837707020f241e3865d0765014e0598035802a0d84181801506ee00d45c791b706c6005400e8ae304322e2c12683770cba014c0df83e680a700541bb8303236e0be455987431d4e46244cd4035802a0ddc02986a30d1a00541bb804d00a6045c00e826715d600d45cc824d0c661a040bd8529026e14346144035802a013400e826703e207b414d82570042027401a809b04b6151a029c091003a07ac2eb85dd01fa0bbc07f824d00a60e047c24053803a093407d82c102b6014c399879d21c6179c37740ff972e16745c840fd95d216748c38ae481f70bbc00e81eb01f609c2048c01d03d6175c5758b99012203461388d590e35024600e85dd15d6175c5cc824d03d63c14399879d21c6185c5cd4053803a07ac1ac8f0522262a42026c04d0bae17742f08b7516de02d45bb91870b3a2dc2026c01506ee013408b8b76809b009c0268b6f0016082a026c361002900760488053002a007402680fd0bca0b2c1a6906d036606b431a80d105bd013600e801500a606d40268b7705aa2dba07ec0530bca007400a834d0d4641b4319852b0a5a0b3c1164053809a014a048c01d06ae007400a8377004e46dc0fa404da146007600e804d012102ce0138a54809b02cc58d80fd004e005404a8b7700420df45408aeb009a059408e824701fe170c0bc8fe50ea10136177809506fa079c782872d0a5a14ac77a86791b76091c1b8814f02f2013407f866906420e041be8fbb0a52067c90582dd058236ec0ea85750bfe146423583b8823b1cfc3968ef505de0df40b28821048e0b041b882dd029e067c7dd40fd81662aec00a8b1b15d602dc072c027150102de1c183208167005405a85d901662c2404a82268167002c00a80b304ca019c5b740b3816a0054132800b054e009c10a80fd1506019c19083831565024600e8053945228f40298a350bc20c3405a846f0a96081203ecf950a563f0c32090ab0511014e1a48a3c803b04740e18a1d003a28dc1aa8a1900a619640138a1314360e0c17782b70e861d04753873b0ea23abc19483a302722562029c1c3004e284c05b811d003a0d5450c8a371476005451c8053146a09441c88159097614642318dbd0f36024c75384be80a7070c00e8a37016e167451d401d86aa15c40e18015023a286c0138a1305de02dc51d8a1d14320e0c0fd8a35048202cc0f4801d02da118c2378a390a82014c2f391a703161e6c3cf824f1d4e1cec3aa87471d5e0e8c3b683b702fe1bcc3748f0104360c9c192865b1e120392029c6ef05ae14b481b823e803b04740e18a1d016e28ec50c8015004e284c50d82ef070607ec120814f06de1d0c7538eaf01fe0074048805300f90246049811c80fb01f400a811d02b2070c50e8a1b14320e0c0138a13029e0dbc3a0875107420b0405b8a3b05de07ec12083eb012100760e18a1d002a047450d8a190706009c509814f06de1d043a883a10582056403e80b714760bbc0fd82410cbe1924924801d01230cdc01a401d8386287400a811d143628641c180271426053c1b787410ea20e8416087431d4e3abc07f86b7033e055c0ac865f0c92007404881f307f60c0469c82291d520e6c09e850a82db04740e18a1d016e28ec00a80271426286c177838303f6090432f85290a32191425c84bb02e61a7415a909502f6142c0b69131014e02348d9803482e7146425d84b9002a009c5098a1b05de0e0c0fd827d23f2100408a91f90cbe) (ReplayFast.packedGroup 6 0xc1c6968cad014e0d9c7078035013a099c137826b1bd638240eb825c807f3864265804f1c2600fc65692850d861b243ad86e70eae1bfc39b8e1509b2139c70d8d9b0166112c7088dc7250e06246b88f611baa057428b8de71c2d00fe265804f1c26386465680a11c2a00fc19d40a189b2139c0a1404f9c32013c05180a1091638547c184e71c3632b40a180350c7e191402d8e19015e02ac05680a7183632b40588dd5060e0d9c6968e0f0072186c84c826704d6494470440b1995a021e043807d995a01be02d8f20809f132c01a8e19015601bc03e8e1b09b2136c70a8d9b009e32b47d68e8b0161026e34c8e1c809f00d405580ad195a013409d8d7101de013c088811503660bdc1cd407d80de00d42768cad00fa05240a181471baa0cfc7ae8d7080fb01bc01a8cad013601f46cd409b8136375402d80b31d161b2479040b3899600d422590b11b8d026e265803500b602bc05580ad060e34b438886c30dce026c6cd80b1889640ec6e3409b806a01f619f80f51dcd01be26580350c8618fc322805b1c3202bc05680a7183638440378d2d00fa37541b38cad1c1e0a740588e1b0166061c0c48dc71b36139c70a80bb0e221b0c3ad90831c2e076404d40bb828e3f046b840b3995a00e4039805b018a3cba058ce11014e02bc056807d1baa0d9c707829d00de34b4656803900e6016c06284db04aa366a03ece11195a060c0378d2d00b6386401c807d1c36314c043c6c90dfe3d82037ce1901ba036c6568e0f1baa0e7c0c1807d00de386a03ec4d90162385201ac07d195a00d470d8e19015602cc70980870286051c3958d711c2a139c01240878166384c05380af015a021c6ea83671c1e32b401a8e1b00b6386438888070d861b34133826f04d61d5c3bb8deb1c123cac7f18e1d0b6a17144a38e168167029c05780ad010e37541b38e0f195a00d470d805b1c3202ec38888070d9a099c137826b0eee37ac7048f2b1fc638742e280b30183122470b40bb814e02bc05680871baa0d9c65680351c3638640558c1b0286051c6b8802501d613a427384e11e5a155404d8e14810f32b401c80351c36016c62986c50da203140434035806a34b4656805b018a1c3c01c8ede8137383c6f580931e1e3bc200ecd2d195a3864245805b018a007433b403580b6036c6568dd5009a3c8470c80351c2a122c02d80c50d9a1ddc04d84a48163132c26d841d1b35026e06e8e0f0c363862026cdd5009a32b201ac03500fb026c6964035983602bc7c184d900b6386406280bb1c1e037c65680350162387403e869522f902c624680b080fb020c60d8589018211fa01acdd50ee61dc477e86d100fa00d2060c16f116502ee7c18e131c32020c60d80af09b20b0430d8cad01c202cc29b8e7f051e123470b8e1d2486144c2c440b380b6386406281290e1d027602d82e30111007601c819f00b6386405580a718363bb477e871118a6124c0a2801d1c3635c40758025099619bc26b87370296384c1e8804f0aaa07f204dc0dd0485024e656821d1bd5024677e870e80fb375401c805b01561c4462984931c361374012405b9c32014c2278e1a80a7386410084451f06384a026c493028a136c0ed8d70806b03246b8401d9baa32b424981451da635c200ac091006a02740298093009a007403e8035049a495c02d809b0bc20b0417880150d4a187c2f383510a86419c2fe8a7a809b00d4026409b806a024402d809b013b009c53f405b80b602d4072409b804e1a942ee809300a6007403e824d24ae0b0486087450f3a00d453c913d21c501f601a809100b602d400a8b970b8e2e642ee86a520cd00d6049809100a6016c05a801d013600d403e8b9717322e2c0f582170582483203ec0350136024c048801d00b6014c05a90c10e863a9c8898b8d171e1fcc80a809d171100d604d80530126024401a805b016a007458c807d16362c4c126901503d6444c399871d0f3a09c41c790e28137024c0488053006a016c05a801d01362dd458c8b9b172e425486085290e863a9c782881d0a15026e01a805b016a02cc584809b163502ce7ca85e10126007402d8053223202cc04d8b73013a2dc2059c09300a6016c05a801d17320dec04ec2f1049a150c92b838f06a1026e29490950a560f3c285409381222ba4010805b15b2177405a8aeb071618b2048c0910166016c0488053016a2bac56c82ed0136027418281e70806024a04ec09b0bc2014c176805b012202d45758ad90e5a1e04294900d212a2b5c1bc84ed0cb612b426885bf15c9026e02982ed003a00d402d8091158a0b0c05a8aeb15ce2b8c89f911303d60e04399878f0e3a1e741f686ef04ee179c0419185234d0246029803500b602d400e82f10136027403e8b1b049a02ec1b683810dde179c0488b13039e444a048c03500a6016c05a809d1636007403e809b0d3a197458485e11d5219ec0498379080602440f383331bd2444205dc01d00b6027403e824d006a014c04d87430e8a3a9c3ce91131e0a455458981e70af6024204ec09b003a099c02d8053016a0b0c1c1821724ae44fc0f3824d047a2e2c20180931731026e04d804d804e013204dc05300b600741619257049a088a02dc01d04ce175c00a809b08de016c2a5820505fe0fe47c582d306d610d202dc09b042a014c01a801d013a02ec02d80910b3a2c4a05dc09d0136)) (q (ReplayFast.packedGroup 6 0x12c2288c531c261b343bb8030802f014c00b401d8eb20d741f84017801a385c01c8e1507ae123c02e8079006a35c400980031c3232b406b803b00d2008400e86c30de61d6c373840d0aee0aa4708818301aa23cc7048017032e066c6e38d9b01ce05440d29257024100e626c806e801b02140068e15007e375401c80351ae24a0c022842d1b8e054c656404589b20112006c03f1baa3864009800d1b8e01d40bf805700b2125c0408003052e030c0ce8e1105560a8c14e8e1d1c1e171413d809704bd016601f8dd5001a371c0bf8075092e386404380810026000c7e88057052e030c0ce8e1105560a8c70e85c51ce5015e245805d01ae3b52006c4971c32021c709842f091600fc6ea80d708f200e404080130006306c0cb80c3052e01ec0b4868d0a6a049c26584db1b360604006403f800605f400180130102386401f807d1c2a125492180591b36021c7098cad250a3bf4020c0bd1c3232b406980570006010470881890486016c1d288f31c1101660c6813500b23d3a03ec013010e384c65692850d9a1ddc361875b1dfa034c02b803f000606ac0448d9b00fa063409a8dc700ea02440c38e11072e05f2048c48b010e384c04080031dde0a5c06184991c3a17b418e4089891600e401f8013010e384c65692851dfa034c02b80030a6e049c0be8dc7052e01d40c28eee807f021c709801301121b0c01f40898996021c70980390eb61cdc26c8e14810f11dc042c0231a5901f6079907c8073386c0118d2d08ee00e4709407b8a2e057a037c06f07b2386401a8d71002632b401d80d300f6108c05f848708a61ff403e407b9c3232b406980351ae200ec0098003085a01a436486cd00421bfc3bb807b00fa121c24680c30ffe387203ec0210006129c46786151c1e074470e407b8026066c0c88d9b08263752037ce13006a131c6b84059855e090a025d2851e4e0cc2022d24324fe220a01cc035098a35c201ac039006900fe9428cac807332b40118d2d02d637540b38dc702fe004c70c80d7034e1bf477e806e806311dc014c0c10945008e6568e190072004c2298711018e3b7a00eccad00263cd200dc01b228226a200dc59f0249004e70c802300263854245801d007e37540018031008a06ec0148cad0402026400d8003004600fc6ea8031008a06ec0148099013e1abc1ce8c1b003a004c70a82671cf20a1c1428e0f1e46024a022c03f1baa06346cd8023003a32b40a1813b0a7235c475e81d3022500a6018802300263854245801d007e37540d88cad0402034c014801b9d7a449c6b8801b009604ec2518e131b361dcc1e981311dda132c20540299836000c01f8dd5003a008c01881b1195a034c357839d00263854245805d050e39e46f58281050a00a2018c023007e37540018191037900a670792471c11008e00e803f1baa05ac6b88cad0076004c100921b1c29004e00e803f1baa004c6b8804702d6071400e803f1baa004c6b8816b195a000c3a58142802732b401f8dd50276051c6cd8e1b09ba41f40188fa7007e3754656813b1b3606340a38e1b09ba04d40118e13002641f40188029003a01ec0018419040e01061ad82428053306c09a8253088e109c81380a88047007401f8dd50006306c0118d71028e3e0c70d402387b205ac75e847b1cf206340a1845709d60834089401d807e37540c88023003a050c656401d848600fc6ea801d0a6e133200ec03f1baa01147098243004600746cd8cad027635c48298029024600d2014c243007e37540118d9b00060114709801d195a04ec6b890531c22062402c8d2d037a058c6e380e9019a01cc0018f831c2a122c7d98e09002e387415586b91f4900766cd8c1b2446009c33486fb041e00746564023995a008c100807d1a59008e01f8dd50046482c6b880451c263efc22b8088804700fc6ea818d010a3b4c6b8802309ba0222011cd2d007e37540c680851da635c40208243025e00a402d84cb019a385402e80231c2e08047ea4023807e37540c68ed31ae201046a98dc7025e038c0178003010e38440c38fb31c120ab40114087856205f2042c243007e3754010808506b614847de40859a5a090c0428d71008204b4265803f1baa06342e080870026022670d81471959021e01080031c2a10e47ea8e17195a0cb42bb82b309323d3a042c0451c26009c282407d8072234436286d1212d01162228d2d07da01f428d8cad008a00fc6ea805b1ea901f66568e0f1a5a0244369876b0ee60224778926904ce09ac6f58e1d1c12075421b82b904be385c2da894680b712341f28e1c807f00fc656404f855a013613d825c807f067c0a4804d1c3500d60138112804701cc12e815504ce387404282ab0d71007609d8d70802703d426e907c800700d402d80c5007e013c6ea80130006384c65680230d8e0c5a001c0031959004e0c181811c2210a46cd4003809e3754011809d1b36060400180871c35000e0278dd5013a366c0c0802300ae00d470c80c51f063854245801d01ba383c0378efd053238240f0801300f201d470b8dc701f2000a009c04f1baa3e0c70a801d01ba383c02b809d1b36060470c848b004601bc77e807d1c22004c04d407d809e37547c18e15003a03747078e190916008c02b80d50d8601f204ec03f006a03d44724023809e00fc01a86430c7e02ac60d80230925013e05580ad015e) (ReplayFast.packedGroup 6 0x1a42007c0150a4e00cc0db801f0d460204292800e810320641c98133011a2022019c081006602d2040c01f05aa27c2007c377001e0f241c3841080fb041c6be4077a37e3d3a03ac65702c101ce00a851d16b101c631d8830807f148c00a401980323b02016c02d038e005201cc02d16fa009c53a89f5002a3f2c1b08b5b161e2b7c1778997210a1ce4349830f155d00b60048027005a29d44fa80151f960c4c5ad8a3109de07ac1848996805b16ac004c009005a00e45c382f3232a2dd201cc6270bba00240168035015200e4489869f002a27dc08c852704fd00b601682fb007d00b6038802d05e501c62f080710ae63c6c376862707d101c64098b2e807f0d245be4009807e002430c8057165d017688884ce80af1a840b84009807e002402b80730b522b6c58589f1016e002c554405780e60e2439182d500ad002601f800900e2005412589f6801301c459c803f00e600243d98b1100ea079c570805d048e01dc2ec8295012a27da03bc91305820b6492b8ab1045e2dda02ed0cb16fe17644af805c80eb01f48658b7f0b6a2c44133872d0e623bd42ce837b250226445588b5d15c2196c2f5400980e200fc0398b8500ea2dfc004854113ee025403b807d9e0a2b8203bc7330f1a13042b1400980e2079c03b89f70bca009c1be8821012a023c1568009090205f4078407780e2079c0b289f680eb09944fb403f807e01c4039807500fa01dc5198b7f15c22c440f582c3042e03442ce8ab1170a4a041bd407d80e201cc03a80770b52002c05a85a305ca2de203bc40303ce00b45198ae116220b0c0688915170901d603880731672287c57c8acb058601d40f3821700162a5a03ac07116720c34054403f80e601c401f89df06c202a201fc03f06c227dc016803f807e2dfc4838057039627c202bc99306322aa201fc03f05aa2ac41768a330d46444c2ce87330e5a0dec3ce8ef50cca0ad45c2805715c100fe7b185e70b5228cc57081eb1e0a1674399837b0f3a49dc01f4073804e01c453b8a61004e16a42d18a6f21ca29c2038c0390d3a009c53080710cc62a5c4bf91890e5a2cbc3988fcb06be1a4c56540718cba371457c402d87f200b2031c06304da09bc6114063981a09ac6074061a2f6044a02ec59d06f500ae3ba800b06e5008e00f8998803300640058019005601c402e875100c601841d0838100e622fc34f85f90e7a008c170859f116d01ce00c802b00e2018c1ce85a90b4622dc170803705c90186031802b00320b0403088bf058616a442290cb116d01c602e873900c60064015807700e21954193925704260b04039802700c249fc43c85a305c101ce03b8019005601c403a81df03ce017432a925705821ce41938213073a19c40ff407180c6006403a8077004e216c0ef81e700ce3a4c449405d803e0172015c02b00c702d400c402b8c4e018c0f3802a80c701f40138080805701f400c802b00c624a416a802710f2007c038807506ae1c8c0e5885302be07ac6e1406380fa018c039408190f201d403b81df117d01ce01388790032002c186889d03ce080c039885280c7018c015407d803200ac00582d5003e01f4482407380e601dc040407d8032168c17080370056006405a85a300260b8202ec0270e82219c82888ae80570064005802b0606221400c8085119a01743a1807c810b019c00c40819eb2444200cc01f0032209a03ec85d20a2229a00cc019002a1474488401980320052015c02710b9006632486a7049200640138f670056041403e851d115d00ae03980770fd21f6c3f290510e8a1c747b88fe70fee204c4024019802a1abc01590190a0e00640408085010e20f43ed810500fa2112043c6490491021600a802b010208ec4074081a032141c00c886b0d5e02143ea837721de175c7f7880101021fda042c07300ee041413a810500fa206c20388b6805720e4015801504b22442015c855005624fc00a807300ee009c43f80850e321cb413982c1029a0d5c40591891145021603a8ef512f2230a040c07300ee16f2015c855002a01cc03b830b125e009c015887f22ca228a03ecffb20a101ee5f0868c80f30d6c1e5406f80f216a403783cc80f301e4110811f16cd01e62cf85a3044201be08f853080db006c01381050019006e00d89ab134a16a41bd406987fa030c34d82b10c4501561be805480bb3a9c03f911080b7007c4b74059a1ca0baa011c0231d25005e32f85d50dee005a02bc6dd1a6a47b2029c00b001a0dec082801a8097336c2644045804e0d92020c5a30b4e0bca01fc6dd170900e684a8507002900d64098014806700ac00a4031933213ec59c4029a3d215a2011c5d304f23bfa009c0b90025007e28e8014803b177431140178a92159c7eb86b4802715242ea810d20aa15a2008c033003e0842006ca830411000e0098cad000610b401a8d710076386406980690d9a1ddc0068028800700440018e13089a32b2008c0351ae232b401d801300da003470b80031c260f5401a8d71195a00ec00e86c48007008c1ec800309963e22001ce190046000c7df8d9a8007004c6568453006a35c401d80d300d21b0c3738efd0042008c00b8dd50006112c6e3849b00820042011ccad1c2a110401a8d710076003470b8e150026386406980690d861d5c3a64017802e386c0068e17006a35c40098e190046035c6968cad0076))) (q (q (ReplayFast.packedGroup 6 0x12d4001928f0c9600cc01f8045048a012c3c987970e4a1b3416388d10e1e099c01d8000809710b42b8800f0b6501162168003251e192402280498b6616c432681a0808b1e4c39282c9073a011201fcc17046a30d2019c03d122e426436581eb06890096325801f008211042298c3f187a3d342c687dd00a231145ea8025182d00863258bc50c36008400f804108722efc5e087dd1e9a16345d5805117922ecc012c29f019500865e2861b0ae200840078bc7085a2f1430d80030c961a2432486870c9a16cc5d287910eb62eec11a8bb30022467422b8295178211dc9268bc280431924276916f052100465d98561177d002e001806317a22f341348bce8007000c324803f0022007c010800b093a06540198bbe804300440128bc08017004400582371775002e0108003007e192c34086490d0e002c1418004801700840058003003e192c32480050ff20b6c1bd85ad147d008631a86330b26448c3438635007e000c74385c9002208cc5e48bb30dca02d4008803f00063a1c5e1864b0c921f743128bbf176e15842db8ba280230044001803f0d0e3a1c02486e48023000c00f803f0c921154220850f1881002e001801f007e192c31a86330c9a099c0058011225608cc8a28427004100ce224850f178d0086019843308822efa005c04d0016008400f804b178a013e2208c3e809b002c010801f0fae012e001803f0d0e3a1c024c7dd08f90086001801f007e1a1c5ea86e517a610ec5d5400b8016020c133802500410106226802b888a2f12010c01f00560084019cc3b089a2f02015c003007e1a1c3724025803e110400f843917890086001836b23dd002e0418003003e00fc34386e5001611045db826d1765002e60a826d1849000e010842d007e192c324864d0006009411b82390066002c089802b17b62f745ec8bad007a033c09f814900d6012c5f386c306563b6c5f18e03063e103a005c003006600fc343864d00922ec400591eb175e0134081400b804a08dc0248bb500062ec411c8bb3006600fc32586350c6618e434486490c9a49840bb90f3008203745d78141178e143400585970b260c5422b82b305522efc061834f177a158428f83231551002e32586490c9a3e9c5e0857d06f601cc00581a1023e2af2024c003004a00cc11c8237085a00fc344864d00922ff45ff805700822fac02e917b02ee00bc02780d31811013e01e81c90c923ee43618edb014a301c1d78045063e3dcc0278c0080bb1934343804c80af1a245ec8175027647ac5f54049800600cc01f8689027e0514024817523d62f5a024c003004a00cc09f80cf047208dc216803f0d0e19340208bed007a3ee436486ff009201360768167041e1212024cbef019e18cc31c86890c9219348bd817717d200bc0bf81a9073a011418f834f1ee60ac40268bf080831a2432691eb04c100ce3248032804b000c324802500662eec60286890d021a1c3268041028a064c03d80eb00c100960018649180a10b401f8bbb004a033c0118f1f00161b2409a86ff08262fd2012cc050d121a043438bbb00820514012807a800718d431980df00ba017c02480030ae210646188597224608cc24c8c11177630d40d18c328007037c02e864900be015c05a8049090e10b41bd8067000608cc6088bbb243a30d2033c57d0af230c424e8c3680930124061405f8c661a0405f807880af18d434391f101be015c061405d8c9208dc1de804500ba037c3198639099a38ac03b818f069d017631986810a4a01e202bc6350d0e4a32020c04117e9012e32586490c9a00ac5eb40498c661a0415882b30d3501065dd813f180900ce0078022803f005428e800880270e0c1d087510e5e4622007c0150016007c01980130d4202d402a800f02360ba43388523008a006c6a4806f17e900ce009800b0a3a002421680b5001e16bc02082e51701007694f822f015a0234291810f0ebe143a009c0130a4a02d4481801c803f002c0e0851d003e27c200ec5d70d4217e400e852705ce01a200fc6a11fde003c0fc800b0382147402b89f08027004c00a801f0a3a009c32e8a76803f0054009851d0cd2009c00f806714dd007e0138665002a004c40984b50a3a168c538401380260054350851d0cd21994333863b0c66007c162803310260124038807f008201cc7f8872f00b90126276856b0a760fe41a18f6902dd00ce00a801f0a3a19a4333806716ae007c33480150a3a019c554801f09e219a400a80130c9e14740338033217e1f0c3aa87b90e621eec3a085b5220201f456d859910ae06641934033801e1474585401f803e18ec4188015003e004c32e86670a3a44bc33480230de2041401982bf07da13243bf873523122ac2019c1e700960fb4385401f8026189c32e8665003e0012009c65d0cca005428e80b500260dec00f80a90b422dfa00fc0150a3a10b40044013802a204c28e865d170e1974332837b002a14742d28008800301240d78000801f003c3518171016a003c02f800f1d26003c0fb801f001e004c0f8929f096e1eba009c1f1001e004c2a585e10066192c33880270c8e0c041a99163043e007c29185112451007e007801f0066042477f854b0bc2458c33886a3002a149c08581b9069500ce00785e10c76159c00786690d463fbc37c83f700660d84333801f004e1ebc0898d4902be47d2019c00f0c76) (ReplayFast.packedGroup 5 0x464ab871300b5003e0028007005a1a741748992801b0d54002c00f0002009c53b8009085a001c0118031002a1a841248a33000a2e1c409918116fd00160008007002a1a841248a33004e29dc011810515c21cfc399879d001216ac5bf836116220014558801d170a148c199805906f5001616183830e26085c89f81e7000a2dfa003c0071295002e5548035155d001e0048007004e26e44fb80f709fe19cc3dd877b001604148598eb903ce18bc26483ef0af627c2005c9f3000e169c4fb4007800e27cc00589f1006a16944fa400b800e16844f94007800e005435385f2800f005428189e9000e0414276808b06aa04044e34007804e26e2002c30d1d262e12001c9931d262652000c00100064a5a000c01f0002000c11f842d0c9600140038bbf178a44ac1ec84391781001e015800588a600140208c3c800b114c216804f0c96000460f80050d0e0f643ee912b25462f5460b85710a890016001800680030004001864b0c9219340058c2d001a003c00c803f000a07ac1348ba5184e0b0c7308357163d00160018011251e00043258649001600142168019007e3ee43658727046a30b434486870c9a009414a828d1cc20cd40298c3917ca3b14089816b1811006661a800b8022000400c80210066099c7388267001600bc32586490c9a006c0368bdb1d7a011c08a8bfd01d604fc5f6402f801e19343258649001a07ac5d2861b005e0ce40298045003500be001800f0c92192c326800d03d62e9430d8615185e0af4118802f0006192c324864d00da45e45ef40338042006400180010d121a1c01d83571cc200ca01dc0210032000c00880010c961a2432486870c9a00ec73083350672003c012805300360a54022861b007a2c8c5ed8c13073e137c0b58bfc808b000c5ef8bf309be05ac09f8c02807b1d243668777007a114c30d90990146233a01dc01900060004344868700670a34012c64b0c92003c3e440218032000c12240198022000400182351856114c30d8649001e0dec326864b001a079c324864b174a14fc57a8f050e5a01d45b6852900110046008823517750046000800f0c92192c0018bb9178a186c5d289430c9a003406c86890d0e09145d98011233a07ac14a828d08ee39845e18335067212245de8baf053a062400c400180060004003cbb9185a114c00f40018042000430b861b188a163461f8441003d00060108571004a10b4000829f006608d40248003251e15c43c887970eb61b340358fb9000e00fc60c87a70b1a3052019c001053e15c40108025085a30d40258c370f221e5c2c6875b0d9a30c446880070f4d00062b88021004a10b4112822b0c9a)) (q (ReplayFast.packedGroup 4 0x1c4bb800d152617cc0138fcb09da296c00c8b048007001c00080031615001e85180048003009c0008007000a000c537803514ea003452580150d4e002c004891b006e005c50885c705861c4c52940098002007c0018a6f006a002453a400b800a00040018a6f006a29d400a86a7003e17cc004c5a514e1001e0028fcb000229b2001c02d0009000600280070d3a0034007800100060ba450b400380120014001909509da0062004c001001e0024514800b0009002600280070a461fbc51340018002001400780350072000c006909509da1a7400482c3002a148c008871300250066082836880272b540f78368802310b400285e100ca17d4009400f800a00b400680111551002e189800680030004002869d005a001c005800f16f60154515400f8016001484a800f0a462dcc8658a28801f001434e8007001e0ba4517400f800a00d401c8009000e1c7c00792450b4a28b2007cedd0011002e002802d001a00240078aa900162ab438f80138b4a2aaa007c00f002300140168003001200547e5810509f62d5c8828100801f00041338003000a003432e8035212a010c01c82c3081e003c2a585d5002a14dc899900d1d2600a411c81dd23820c42007c01315b9000e002800f12ae00b4006899312ca00d401c82c30022000c0f3821700b5) (ReplayFast.packedGroup 0 0x5428e8015003e001c0008003006a2c3c00285a51619001600286a70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27374 : (runProg 6 (evenMask 217) (s27374,get4 s27374 0) p27374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h68 h76 h84 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27374 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4035 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),(R (R Z5040 u14 14) u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1762 u106 106),Z6302,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2859 127),Z7539,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4308,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z5401 u48 48),Z1112,Z1112⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z6759 u68 68) u104 104),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u42 Z444 42),(R (R Z4622 u45 45) u48 48),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R Z1282 u93 93),Z5595,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2273,Z6887,Z2273,Z2273⟩,Z3489⟩,⟨⟨(R u7 Z710 7),(R (R Z4842 u48 48) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5829 u45 45),Z1553,Z1553⟩,⟨Z2632,(R Z7163 u104 104),Z2632,Z2632⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4076 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R Z5251 u48 48),Z943,Z943⟩,⟨Z1808,Z6446,Z1808,Z1808⟩,⟨(R (R Z2927 u104 104) u116 116),Z7599,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5476,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,(R Z6794 u68 68),Z2036,Z2036⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z514,(R Z4668 u48 48),Z514,Z514⟩,⟨Z1352,Z5644,Z1352,Z1352⟩,⟨(R u111 Z2432 111),Z6921,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3545⟩,⟨⟨Z764,(R (R Z4886 u48 48) u76 76),Z764,Z764⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5855,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2669 52),(R Z7222 u104 104),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4194,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5301,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u52 Z1828 52),Z6638,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2961 121),Z7699,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4412 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z5497,Z1182,Z1182⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6821 u68 68),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3341⟩,⟨⟨Z553,Z4716,Z553,Z553⟩,⟨Z1381,(R Z5690 u48 48),Z1381,Z1381⟩,⟨(R u57 Z2512 57),(R Z7017 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨Z808,(R Z4949 u14 14),Z808,Z808⟩,⟨Z1651,(R Z6002 u68 68),Z1651,Z1651⟩,⟨Z2757,Z7309,Z2757,Z2757⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4268,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u93 93),(R Z5355 u45 45),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6735 u68 68),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4496,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1224,(R (R Z5564 u45 45) u93 93),Z1224,Z1224⟩,⟨(R u111 Z2228 111),(R Z6849 u68 68),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3388⟩,⟨⟨(R Z651 u93 93),(R Z4796 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1435 84),(R Z5797 u48 48),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u52 Z2576 52),Z7064,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3647⟩,⟨⟨(R u65 Z854 65),(R (R Z4995 u14 14) u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z6130 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7454,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4042 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),(R Z5048 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,(R Z6330 u104 104),Z1782,Z1782⟩,⟨Z2864,(R Z7568 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z270 u38 38),Z4324,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1121,Z5409,Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z6767 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z461 u14 14),(R Z4631 u45 45),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5625 u45 45) u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2289 u106 106),(R Z6891 u28 28),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),(R (R Z4869 u48 48) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u63 63),(R Z5838 u48 48),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2656,Z7191,Z2656,Z2656⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4092 u14 14) u45 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R (R Z5285 u45 45) u48 48),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1816,Z6478,Z1816,Z1816⟩,⟨(R u57 Z2941 57),Z7637,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4374 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5482 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6805 u68 68),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u126 Z3303 126)⟩,⟨⟨Z519,Z4683,Z519,Z519⟩,⟨(R Z1364 u28 28),Z5675,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6955,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3551⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4892 u76 76),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1633,Z5866,Z1633,Z1633⟩,⟨(R u52 Z2677 52),(R Z7248 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4204,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,Z5315,Z1025,Z1025⟩,⟨(R u52 Z1832 52),(R Z6717 u68 68),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7743 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4438 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),(R Z5523 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6828 u68 68),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3355⟩,⟨⟨Z564,(R (R Z4739 u14 14) u76 76),Z564,Z564⟩,⟨Z1390,Z5696,Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z7042,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨(R u1 Z814 1),(R (R Z4959 u14 14) u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1655,(R Z6026 u68 68),Z1655,Z1655⟩,⟨(R Z2766 u125 125),Z7323,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3875⟩⟩,⟨⟨⟨Z163,(R Z4286 u48 48),Z163,Z163⟩,⟨Z1077,Z5361,Z1077,Z1077⟩,⟨(R u102 Z1900 102),(R Z6739 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u1 Z398 1),Z4508,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R (R Z5569 u48 48) u93 93),Z1232,Z1232⟩,⟨(R u111 Z2234 111),(R Z6857 u68 68),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3425⟩,⟨⟨Z686,(R Z4808 u76 76),Z686,Z686⟩,⟨Z1459,Z5804,Z1459,Z1459⟩,⟨(R Z2608 u116 116),(R Z7072 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3663⟩,⟨⟨Z873,(R (R Z5021 u14 14) u45 45),Z873,Z873⟩,⟨(R u65 Z1704 65),Z6170,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,Z7489,Z2826,Z2826⟩,(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4056 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z5200 u45 45),Z915,Z915⟩,⟨Z1790,(R Z6362 u28 28),Z1790,Z1790⟩,⟨(R u127 Z2869 127),(R Z7588 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4344 u48 48),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1126,(R (R Z5424 u48 48) u93 93),Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R Z6773 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4643 u45 45),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1326,(R Z5630 u45 45),Z1326,Z1326⟩,⟨(R (R Z2294 u76 76) u106 106),Z6895,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3517⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z4876 u45 45) u48 48) u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u127 Z1586 127),(R Z5843 u48 48),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2660 u116 116),Z7198,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4104 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5289 u45 45),Z969,Z969⟩,⟨Z1820,(R Z6542 u28 28),Z1820,Z1820⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7653,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4394 u48 48) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5486 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z6810 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3318⟩,⟨⟨(R Z541 u76 76),Z4688,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1369,(R Z5681 u45 45),Z1369,Z1369⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6971,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3566⟩,⟨⟨Z794,(R Z4901 u76 76),Z794,Z794⟩,⟨Z1638,(R Z5970 u68 68),Z1638,Z1638⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7253 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4236,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,(R Z5328 u93 93),Z1041,Z1041⟩,⟨Z1836,(R Z6722 u68 68),Z1836,Z1836⟩,⟨(R u57 Z3020 57),(R Z7753 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4464,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R Z5529 u93 93),Z1212,Z1212⟩,⟨(R Z2210 u47 47),(R (R Z6834 u68 68) u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3373⟩,⟨⟨(R Z620 u14 14),(R (R Z4746 u14 14) u76 76),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1421,Z5702,Z1421,Z1421⟩,⟨(R u121 Z2544 121),(R Z7048 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩,⟨⟨(R u1 Z827 1),(R (R Z4967 u14 14) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨(R Z2771 u125 125),(R Z7358 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3967⟩⟩,⟨⟨⟨Z194,Z4292,Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5392 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,(R Z6748 u68 68),Z1914,Z1914⟩,Z3071⟩,⟨⟨(R u65 Z422 65),Z4598,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5575 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2245 42),(R Z6863 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3443⟩,⟨⟨Z695,(R (R (R Z4819 u48 48) u76 76) u93 93),Z695,Z695⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5818 u45 45) u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,(R Z7097 u28 28),Z2613,Z2613⟩,Z3690⟩,⟨⟨(R Z888 u20 20),(R (R Z5030 u14 14) u45 45),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1735 u38 38),Z6186,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2848,Z7503,Z2848,Z2848⟩,(R (R Z4022 u48 48) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4064 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R Z5215 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1797,Z6398,Z1797,Z1797⟩,⟨Z2888,(R (R Z7592 u28 28) u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),Z4352,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5447 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z6786 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z497,(R Z4655 u48 48),Z497,Z497⟩,⟨Z1338,(R Z5635 u48 48),Z1338,Z1338⟩,⟨(R (R Z2346 u110 110) u125 125),Z6905,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3527⟩,⟨⟨(R u71 Z748 71),(R (R Z4881 u45 45) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1598 127),(R Z5848 u48 48),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2664 u116 116),Z7208,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4115 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R Z5294 u48 48),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1824 52),(R Z6582 u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2953 121),Z7672,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4400 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5491 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z6817 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨Z547,Z4702,Z547,Z547⟩,⟨Z1375,(R Z5685 u45 45),Z1375,Z1375⟩,⟨Z2499,Z6978,Z2499,Z2499⟩,Z3574⟩,⟨⟨Z804,(R (R Z4944 u14 14) u45 45),Z804,Z804⟩,⟨Z1643,(R Z5986 u68 68),Z1643,Z1643⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7273 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4254,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z5340,Z1056,Z1056⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6730 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z3033 57),(R Z7798 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4486 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u111 Z2220 111),(R (R Z6842 u28 28) u68 68),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3382⟩,⟨⟨Z632,(R (R Z4777 u48 48) u76 76),Z632,Z632⟩,⟨Z1427,(R Z5791 u45 45),Z1427,Z1427⟩,⟨(R u121 Z2551 121),Z7056,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩,⟨⟨(R u65 Z847 65),(R (R Z4984 u14 14) u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z6110,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2807 126),(R Z7418 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4303,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5397 u48 48),Z1103,Z1103⟩,⟨(R u102 Z1960 102),(R (R Z6754 u28 28) u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z430 65),Z4610,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5590 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2256 42),(R (R Z6874 u68 68) u104 104),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3449⟩,⟨⟨(R Z703 u110 110),(R (R Z4831 u48 48) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1544 126),(R Z5823 u45 45),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2620 52),(R Z7133 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3707⟩,⟨⟨Z895,(R (R Z5036 u14 14) u48 48),Z895,Z895⟩,⟨(R u102 Z1750 102),Z6206,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u127 Z2853 127),Z7511,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4038 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z5042 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,Z6306,Z1765,Z1765⟩,⟨(R u127 Z2860 127),(R Z7541 u104 104),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z247,(R Z4316 u93 93),Z247,Z247⟩,⟨Z1114,Z5403,Z1114,Z1114⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6760 u68 68),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u42 Z455 42),(R (R Z4624 u45 45) u48 48),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨Z1288,Z5596,Z1288,Z1288⟩,⟨Z2274,Z6888,Z2274,Z2274⟩,Z3491⟩,⟨⟨(R u7 Z713 7),(R Z4844 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z5830 u45 45),Z1554,Z1554⟩,⟨Z2651,Z7174,Z2651,Z2651⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4086 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z5253,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1813,Z6450,Z1813,Z1813⟩,⟨(R Z2928 u104 104),(R Z7613 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z316 7),Z4363,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5478,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6795 u68 68),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z515,Z4674,Z515,Z515⟩,⟨Z1358,Z5650,Z1358,Z1358⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6947,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3546⟩,⟨⟨Z775,(R (R Z4887 u48 48) u76 76),Z775,Z775⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5858,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2671 52),Z7227,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5304,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1829,Z6650,Z1829,Z1829⟩,⟨(R u121 Z2962 121),(R Z7713 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4415 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,Z5500,Z1197,Z1197⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6822 u68 68),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3351⟩,⟨⟨Z555,Z4721,Z555,Z555⟩,⟨Z1384,(R Z5691 u48 48),Z1384,Z1384⟩,⟨(R u57 Z2518 57),Z7038,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨(R Z809 u76 76),(R Z4950 u14 14),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1652,(R Z6006 u68 68),Z1652,Z1652⟩,⟨Z2758,(R Z7310 u28 28),Z2758,Z2758⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4278,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5356 u48 48),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1871,(R Z6736 u68 68),Z1871,Z1871⟩,(R u121 Z3048 121)⟩,⟨⟨Z387,Z4502,Z387,Z387⟩,⟨(R u84 Z1225 84),(R (R Z5566 u48 48) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2230,(R Z6850 u68 68),Z2230,Z2230⟩,Z3390⟩,⟨⟨Z679,(R Z4804 u76 76),Z679,Z679⟩,⟨(R u84 Z1438 84),(R Z5799 u48 48),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7069,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R u65 Z856 65),(R Z4997 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z6134,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),Z7461,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4043 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,(R Z5049 u14 14),Z907,Z907⟩,⟨Z1787,Z6350,Z1787,Z1787⟩,⟨(R u127 Z2865 127),Z7569,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z287,Z4334,Z287,Z287⟩,⟨Z1123,Z5410,Z1123,Z1123⟩,⟨(R u7 Z1984 7),(R Z6768 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3208 126)⟩,⟨⟨Z472,(R Z4636 u45 45),Z472,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5626 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6892,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3503⟩,⟨⟨(R u71 Z733 71),(R Z4870 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1579 u63 63),(R Z5839 u48 48),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2657,(R Z7192 u28 28),Z2657,Z2657⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4096 u14 14) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z5286 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1817,(R Z6494 u28 28),Z1817,Z1817⟩,⟨(R u57 Z2945 57),Z7639,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4376 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5483 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z6806 u68 68),Z2083,Z2083⟩,(R u126 Z3304 126)⟩,⟨⟨Z531,Z4684,Z531,Z531⟩,⟨(R Z1365 u28 28),Z5677,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6959,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3555⟩,⟨⟨(R Z783 u48 48),(R Z4895 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1634,(R Z5954 u68 68),Z1634,Z1634⟩,⟨(R u52 Z2678 52),(R Z7249 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4206,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,(R Z5319 u45 45),Z1028,Z1028⟩,⟨Z1833,(R Z6718 u68 68),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7744 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4442 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1208 u20 20),(R (R Z5524 u45 45) u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2189,(R Z6830 u68 68),Z2189,Z2189⟩,Z3357⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4743 u14 14) u45 45) u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1391,Z5698,Z1391,Z1391⟩,⟨(R u121 Z2538 121),(R Z7043 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩,⟨⟨(R u1 Z817 1),(R Z4960 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1656,Z6030,Z1656,Z1656⟩,⟨(R Z2767 u125 125),Z7332,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4287 u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z5387,Z1079,Z1079⟩,⟨(R u102 Z1902 102),(R Z6741 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),(R Z4590 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5570 u48 48) u93 93),Z1235,Z1235⟩,⟨Z2239,(R (R Z6858 u68 68) u104 104),Z2239,Z2239⟩,Z3427⟩,⟨⟨Z689,(R Z4810 u76 76),Z689,Z689⟩,⟨Z1461,Z5808,Z1461,Z1461⟩,⟨(R Z2610 u116 116),Z7073,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3665⟩,⟨⟨Z882,(R (R Z5022 u14 14) u48 48),Z882,Z882⟩,⟨Z1706,Z6174,Z1706,Z1706⟩,⟨Z2828,(R Z7491 u28 28),Z2828,Z2828⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4058 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z5201 u48 48),Z917,Z917⟩,⟨Z1791,Z6366,Z1791,Z1791⟩,⟨Z2874,(R Z7589 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u102 Z292 102),Z4347,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1127,(R Z5435 u45 45),Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z6780 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4644 u45 45),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1328,(R Z5632 u48 48),Z1328,Z1328⟩,⟨(R u111 Z2332 111),(R Z6896 u104 104),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3519⟩,⟨⟨(R u71 Z742 71),(R (R Z4877 u45 45) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1588 127),(R Z5844 u48 48),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2661 u116 116),Z7201,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4108 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R Z5290 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1821 52),(R Z6546 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2949 121),Z7654,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4396 u48 48) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5488 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R Z6811 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319⟩,⟨⟨(R Z543 u76 76),Z4696,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1370,(R Z5682 u45 45),Z1370,Z1370⟩,⟨(R u111 Z2449 111),Z6973,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3568⟩,⟨⟨Z798,(R (R Z4929 u14 14) u45 45),Z798,Z798⟩,⟨Z1640,(R Z5974 u68 68),Z1640,Z1640⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7258,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3840⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4243,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1044,(R (R Z5332 u45 45) u93 93),Z1044,Z1044⟩,⟨(R u52 Z1837 52),(R Z6724 u68 68),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z3021 57),(R (R Z7759 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4478,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),(R Z5530 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2212 u47 47),(R Z6838 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3375⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4748 u14 14) u76 76),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u84 Z1422 84),Z5705,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),Z7049,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2800 126),Z7398,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4294,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5393 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,(R Z6751 u68 68),Z1923,Z1923⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4600,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R Z5578 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2246 42),(R (R Z6864 u68 68) u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3445⟩,⟨⟨(R Z700 u110 110),(R (R Z4823 u76 76) u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1539 126),(R (R Z5819 u45 45) u48 48),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2616 52),Z7103,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3691⟩,⟨⟨(R u84 Z891 84),(R (R Z5031 u14 14) u45 45),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1739 102),Z6190,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2849 u63 63),Z7505,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z4024 u48 48) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4067 u14 14) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R Z5228 u48 48) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1799,(R Z6410 u28 28),Z1799,Z1799⟩,⟨(R u52 Z2897 52),(R Z7593 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4358,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5449,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z6788 u68 68) u104 104),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z499,(R Z4660 u48 48),Z499,Z499⟩,⟨Z1339,(R Z5636 u48 48),Z1339,Z1339⟩,⟨(R u111 Z2428 111),(R Z6907 u28 28),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3530⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4883 u48 48) u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1600 u93 93),(R Z5850 u48 48),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2665,(R Z7217 u28 28),Z2665,Z2665⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5295 u48 48),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1825,Z6602,Z1825,Z1825⟩,⟨(R u121 Z2955 121),Z7677,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4404 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5492 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z6818 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3333⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨Z1376,(R Z5687 u48 48),Z1376,Z1376⟩,⟨(R (R Z2506 u104 104) u110 110),Z6981,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3575⟩,⟨⟨(R Z805 u76 76),(R (R Z4945 u14 14) u48 48),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1646,(R (R Z5990 u28 28) u68 68),Z1646,Z1646⟩,⟨(R (R Z2741 u54 54) u61 61),Z7293,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4255,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1062,(R Z5344 u45 45),Z1062,Z1062⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6731 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u57 Z3034 57),Z7799,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4490,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),(R (R Z5560 u45 45) u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u111 Z2222 111),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3384⟩,⟨⟨(R Z646 u93 93),(R Z4781 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1429 84),(R Z5793 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2556,Z7059,Z2556,Z2556⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z4988 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z6114,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),(R Z7444 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4304,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5398 u48 48),Z1105,Z1105⟩,⟨(R u102 Z1969 102),(R Z6755 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z431 65),Z4612,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5591 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2257 42),Z6884,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3469⟩,⟨⟨(R Z704 u110 110),(R Z4836 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1545 126),(R Z5824 u45 45),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2621 52),Z7141,(R u52 Z2621 52),(R u52 Z2621 52)⟩,Z3708⟩,⟨⟨Z897,(R (R Z5037 u14 14) u48 48),Z897,Z897⟩,⟨(R u102 Z1751 102),Z6210,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2855,Z7513,Z2855,Z2855⟩,(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4039 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5044 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1773,(R Z6310 u28 28),Z1773,Z1773⟩,⟨(R u127 Z2862 127),(R Z7547 u104 104),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z268 u14 14),Z4319,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1118,Z5405,Z1118,Z1118⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6763 u68 68),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u42 Z456 42),(R Z4627 u45 45),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5617 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2276,Z6889,Z2276,Z2276⟩,Z3498⟩,⟨⟨(R u7 Z716 7),(R Z4846 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1556,(R Z5833 u45 45),Z1556,Z1556⟩,⟨Z2652,Z7176,Z2652,Z2652⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4088 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),Z5255,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,Z6466,Z1814,Z1814⟩,⟨(R (R Z2929 u104 104) u116 116),Z7634,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5479,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u38 38),(R Z6797 u68 68),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 Z3301 126)⟩,⟨⟨Z517,Z4676,Z517,Z517⟩,⟨(R Z1362 u28 28),(R Z5672 u45 45),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6950,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3547⟩,⟨⟨(R Z779 u14 14),(R Z4889 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5860,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2672 52),Z7234,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4199 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5305,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u52 Z1830 52),(R Z6686 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2963 121),(R Z7737 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4416 u93 93),Z334,Z334⟩,⟨(R Z1203 u20 20),(R (R Z5514 u48 48) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u42 Z2151 42),(R Z6823 u68 68),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3352⟩,⟨⟨Z557,Z4722,Z557,Z557⟩,⟨Z1388,Z5693,Z1388,Z1388⟩,⟨(R u57 Z2521 57),Z7040,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3594⟩,⟨⟨(R Z810 u76 76),(R Z4954 u14 14),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1653,(R (R Z6010 u68 68) u104 104),Z1653,Z1653⟩,⟨Z2761,Z7320,Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨Z156,(R Z4282 u45 45),Z156,Z156⟩,⟨(R Z1075 u93 93),Z5358,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6737 u68 68),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u1 Z389 1),Z4504,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R (R Z5567 u48 48) u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u111 Z2232 111),(R (R Z6851 u68 68) u104 104),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3413⟩,⟨⟨Z680,(R (R Z4805 u45 45) u76 76),Z680,Z680⟩,⟨(R Z1443 u76 76),(R Z5800 u48 48),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2596,Z7070,Z2596,Z2596⟩,Z3651⟩,⟨⟨Z859,(R Z4999 u14 14),Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z6150 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7463 u104 104),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4044 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R Z5054 u14 14),Z908,Z908⟩,⟨Z1788,Z6354,Z1788,Z1788⟩,⟨(R u127 Z2866 127),Z7577,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4338 u45 45),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1124,Z5415,Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R Z6770 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z483,(R Z4640 u45 45),Z483,Z483⟩,⟨Z1322,(R Z5627 u45 45),Z1322,Z1322⟩,⟨(R (R Z2291 u76 76) u106 106),Z6893,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3505⟩,⟨⟨(R u71 Z736 71),(R Z4873 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,(R Z5840 u48 48),Z1584,Z1584⟩,⟨Z2658,Z7193,Z2658,Z2658⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4100 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5287 u45 45),Z958,Z958⟩,⟨Z1818,(R Z6514 u104 104),Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z7642,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4386 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5484 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6808 u28 28) u68 68),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u126 Z3305 126)⟩,⟨⟨Z535,Z4686,Z535,Z535⟩,⟨(R Z1366 u28 28),Z5678,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z6961 u28 28),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3563⟩,⟨⟨Z787,(R Z4898 u76 76),Z787,Z787⟩,⟨Z1635,(R Z5958 u68 68),Z1635,Z1635⟩,⟨(R u52 Z2680 52),(R Z7250 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5320 u48 48),Z1032,Z1032⟩,⟨(R u52 Z1834 52),(R Z6719 u68 68),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7749 u28 28) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4447,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),(R (R Z5525 u48 48) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2198,(R Z6832 u68 68),Z2198,Z2198⟩,Z3359⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4744 u14 14) u48 48) u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1392,Z5699,Z1392,Z1392⟩,⟨(R u121 Z2541 121),Z7044,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨(R u1 Z823 1),(R Z4961 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1657,Z6046,Z1657,Z1657⟩,⟨(R Z2769 u125 125),Z7334,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z3899 u14 14)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4288 u48 48),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1082,(R (R Z5390 u45 45) u48 48),Z1082,Z1082⟩,⟨(R u102 Z1903 102),(R (R Z6743 u68 68) u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z418 65),(R Z4592 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5572 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z6859 u68 68),Z2242,Z2242⟩,Z3428⟩,⟨⟨Z690,(R Z4811 u76 76),Z690,Z690⟩,⟨(R (R Z1469 u30 30) u61 61),Z5814,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2611,Z7075,Z2611,Z2611⟩,Z3670⟩,⟨⟨Z884,(R Z5026 u14 14),Z884,Z884⟩,⟨Z1712,Z6178,Z1712,Z1712⟩,⟨Z2832,Z7492,Z2832,Z2832⟩,(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4060 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5203,Z932,Z932⟩,⟨Z1792,Z6374,Z1792,Z1792⟩,⟨(R u52 Z2884 52),(R Z7590 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u102 Z293 102),Z4348,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1128,(R Z5436 u48 48),Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R Z6782 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4650 u48 48),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1336,(R Z5633 u48 48),Z1336,Z1336⟩,⟨(R u111 Z2334 111),Z6897,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3521⟩,⟨⟨(R u71 Z745 71),(R (R Z4879 u45 45) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1589 127),(R Z5845 u48 48),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2662 u116 116),Z7202,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4112 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),(R Z5292 u48 48),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,(R (R Z6550 u28 28) u104 104),Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z7666,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4398 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5489 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),(R Z6812 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3322⟩,⟨⟨(R Z544 u76 76),Z4698,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1372,(R Z5683 u45 45),Z1372,Z1372⟩,⟨(R u111 Z2486 111),Z6975,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3570⟩,⟨⟨Z799,(R (R Z4930 u14 14) u48 48),Z799,Z799⟩,⟨Z1641,(R Z5978 u68 68),Z1641,Z1641⟩,⟨Z2719,Z7265,Z2719,Z2719⟩,Z3841⟩⟩,⟨⟨⟨Z88,Z4247,Z88,Z88⟩,⟨Z1046,(R (R Z5333 u48 48) u93 93),Z1046,Z1046⟩,⟨(R u52 Z1838 52),(R Z6725 u68 68),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z3022 57),(R Z7765 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4482 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1215 84),(R (R Z5551 u45 45) u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u111 Z2216 111),(R (R Z6840 u28 28) u68 68),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3376⟩,⟨⟨(R Z625 u45 45),(R (R Z4749 u14 14) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1424,(R (R Z5789 u45 45) u48 48),Z1424,Z1424⟩,⟨(R u121 Z2548 121),Z7053,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z6082 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2803 126),(R Z7413 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z3975 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4296,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5394 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1956 102),(R Z6752 u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3107⟩,⟨⟨(R u65 Z427 65),Z4602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1256,(R Z5584 u93 93),Z1256,Z1256⟩,⟨Z2251,(R Z6865 u68 68),Z2251,Z2251⟩,Z3446⟩,⟨⟨(R Z701 u110 110),(R (R Z4824 u76 76) u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1541 126),(R (R Z5820 u45 45) u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2617 52),Z7114,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3694⟩,⟨⟨(R u84 Z892 84),(R (R Z5033 u14 14) u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1741,(R Z6194 u28 28),Z1741,Z1741⟩,⟨(R Z2850 u63 63),Z7506,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4068 u14 14) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R Z5240 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1803,Z6422,Z1803,Z1803⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7596 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4359,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z5451,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z6789 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z500,(R Z4662 u48 48),Z500,Z500⟩,⟨Z1340,Z5638,Z1340,Z1340⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6918,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3531⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4884 u48 48) u76 76),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1606,Z5853,Z1606,Z1606⟩,⟨(R u52 Z2667 52),Z7218,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4191,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5296 u48 48),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1826 52),(R Z6610 u104 104),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2956 121),Z7684,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4410 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5494,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u106 106),(R (R Z6819 u28 28) u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3337⟩,⟨⟨Z550,Z4714,Z550,Z550⟩,⟨Z1378,(R Z5688 u48 48),Z1378,Z1378⟩,⟨Z2507,Z6983,Z2507,Z2507⟩,Z3579⟩,⟨⟨(R Z806 u76 76),(R Z4946 u14 14),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1649,(R Z5994 u68 68),Z1649,Z1649⟩,⟨(R (R Z2744 u54 54) u61 61),Z7295,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4263,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5345 u48 48),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6732 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7808 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4492,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z5562 u45 45) u93 93),Z1222,Z1222⟩,⟨Z2224,(R (R Z6844 u28 28) u68 68),Z2224,Z2224⟩,Z3385⟩,⟨⟨Z647,(R Z4782 u76 76),Z647,Z647⟩,⟨(R u84 Z1431 84),(R Z5794 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2560,Z7061,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u65 Z851 65),(R Z4993 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z6118,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7445 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4306,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5399 u48 48),Z1107,Z1107⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6757 u68 68),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,Z3120⟩,⟨⟨Z436,Z4614,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5592,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2258 42),Z6885,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3471⟩,⟨⟨Z705,(R Z4840 u76 76),Z705,Z705⟩,⟨(R u126 Z1546 126),(R Z5825 u45 45),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2623 52),(R Z7153 u104 104),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3712⟩,⟨⟨Z899,(R (R Z5038 u14 14) u48 48),Z899,Z899⟩,⟨Z1754,Z6294,Z1754,Z1754⟩,⟨(R u127 Z2856 127),Z7516,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4040 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R Z5045 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,Z6314,Z1779,Z1779⟩,⟨Z2863,Z7567,Z2863,Z2863⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4322,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1119,Z5406,Z1119,Z1119⟩,⟨Z1977,(R Z6766 u68 68),Z1977,Z1977⟩,(R u126 Z3204 126)⟩,⟨⟨(R u42 Z460 42),(R Z4628 u45 45),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5618 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2285,Z6890,Z2285,Z2285⟩,Z3500⟩,⟨⟨(R u7 Z719 7),(R Z4847 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,(R Z5835 u45 45),Z1564,Z1564⟩,⟨Z2655,Z7189,Z2655,Z2655⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4091 u14 14) u45 45),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R Z5277 u45 45),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1815,(R Z6474 u104 104),Z1815,Z1815⟩,⟨(R (R Z2930 u104 104) u116 116),Z7636,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4371 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5481 u45 45) u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u48 48),(R Z6799 u68 68),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u126 Z3302 126)⟩,⟨⟨Z518,Z4682,Z518,Z518⟩,⟨(R Z1363 u28 28),(R Z5673 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6953,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3550⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4891 u76 76),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5863,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2674 52),Z7239,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4200 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨Z1831,(R Z6713 u68 68),Z1831,Z1831⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7741 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4424,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R Z5518 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6824 u68 68) u104 104),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3353⟩,⟨⟨Z561,Z4724,Z561,Z561⟩,⟨Z1389,Z5695,Z1389,Z1389⟩,⟨(R u57 Z2522 57),Z7041,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩,⟨⟨Z811,(R (R Z4958 u14 14) u45 45),Z811,Z811⟩,⟨Z1654,(R Z6014 u68 68),Z1654,Z1654⟩,⟨Z2764,(R Z7322 u28 28),Z2764,Z2764⟩,Z3868⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4283 u45 45),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,Z5360,Z1076,Z1076⟩,⟨(R Z1897 u45 45),(R (R Z6738 u28 28) u68 68),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R (R Z5568 u48 48) u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u111 Z2233 111),(R Z6856 u68 68),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3422⟩,⟨⟨Z683,(R (R Z4806 u48 48) u76 76),Z683,Z683⟩,⟨Z1458,Z5802,Z1458,Z1458⟩,⟨(R Z2607 u116 116),Z7071,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3661⟩,⟨⟨Z864,(R Z5000 u14 14),Z864,Z864⟩,⟨(R u65 Z1703 65),Z6154,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z7469 u104 104),Z2825,Z2825⟩,(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4055 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z5196,Z910,Z910⟩,⟨Z1789,Z6358,Z1789,Z1789⟩,⟨(R u127 Z2868 127),(R Z7578 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4342 u48 48),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1125,(R (R Z5423 u45 45) u93 93),Z1125,Z1125⟩,⟨(R u7 Z1990 7),(R Z6772 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨(R Z487 u76 76),(R Z4642 u45 45),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1325,(R Z5629 u45 45),Z1325,Z1325⟩,⟨(R (R Z2292 u76 76) u106 106),Z6894,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3506⟩,⟨⟨(R u71 Z739 71),(R Z4874 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,(R Z5841 u48 48),Z1585,Z1585⟩,⟨Z2659,Z7195,Z2659,Z2659⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4102 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z5288 u45 45),Z961,Z961⟩,⟨Z1819,Z6530,Z1819,Z1819⟩,⟨(R u57 Z2947 57),(R Z7648 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4391 u45 45) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5485 u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R Z6809 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z540 u76 76),Z4687,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1368,(R (R Z5680 u45 45) u48 48),Z1368,Z1368⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6962,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3564⟩,⟨⟨Z788,(R Z4899 u76 76),Z788,Z788⟩,⟨Z1637,(R Z5962 u68 68),Z1637,Z1637⟩,⟨(R u52 Z2683 52),(R (R Z7252 u28 28) u104 104),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4228 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5322,Z1038,Z1038⟩,⟨(R u52 Z1835 52),(R Z6720 u68 68),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z3018,(R Z7750 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),Z4452,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,(R Z5527 u93 93),Z1210,Z1210⟩,⟨Z2204,(R Z6833 u68 68),Z2204,Z2204⟩,Z3372⟩,⟨⟨Z599,(R (R Z4745 u14 14) u76 76),Z599,Z599⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z7046,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩,⟨⟨(R u1 Z825 1),(R Z4963 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1658,Z6054,Z1658,Z1658⟩,⟨(R Z2770 u125 125),Z7344,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3915⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4290,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1088,(R Z5391 u45 45),Z1088,Z1088⟩,⟨(R u102 Z1905 102),(R Z6744 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z421 65),(R Z4594 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5574 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2244 42),(R Z6862 u68 68),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3437⟩,⟨⟨Z692,(R (R (R Z4818 u45 45) u76 76) u93 93),Z692,Z692⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5817 u45 45) u48 48),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z7078,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3689⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5029 u14 14) u45 45) u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u42 Z1726 42),Z6182,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2847 u63 63),Z7501,(R Z2847 u63 63),(R Z2847 u63 63)⟩,(R (R Z4018 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R Z5214 u45 45),Z935,Z935⟩,⟨Z1794,(R Z6382 u104 104),Z1794,Z1794⟩,⟨(R u52 Z2885 52),(R Z7591 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z294,Z4350,Z294,Z294⟩,⟨Z1129,(R Z5446 u45 45),Z1129,Z1129⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z6783 u28 28) u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4654 u48 48),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1337,(R Z5634 u48 48),Z1337,Z1337⟩,⟨(R u111 Z2336 111),Z6900,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3524⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4880 u45 45) u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u127 Z1597 127),(R Z5847 u48 48),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2663 u116 116),Z7203,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3800⟩⟩,⟨⟨⟨Z35,(R Z4114 u14 14),Z35,Z35⟩,⟨(R u84 Z1001 84),(R Z5293 u48 48),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1823,(R Z6566 u28 28),Z1823,Z1823⟩,⟨(R u121 Z2952 121),(R Z7668 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4399 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z5490 u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3323⟩,⟨⟨Z545,Z4700,Z545,Z545⟩,⟨Z1373,(R Z5684 u45 45),Z1373,Z1373⟩,⟨(R u111 Z2487 111),Z6976,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3572⟩,⟨⟨Z800,(R Z4940 u14 14),Z800,Z800⟩,⟨Z1642,(R Z5982 u68 68),Z1642,Z1642⟩,⟨Z2735,(R Z7267 u104 104),Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R Z5335 u93 93),Z1053,Z1053⟩,⟨Z1846,(R (R Z6726 u68 68) u104 104),Z1846,Z1846⟩,⟨(R u57 Z3032 57),(R Z7777 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4484 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),(R (R Z5552 u48 48) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2219,(R (R Z6841 u28 28) u68 68),Z2219,Z2219⟩,Z3378⟩,⟨⟨Z629,(R (R Z4776 u45 45) u76 76),Z629,Z629⟩,⟨(R u84 Z1425 84),(R Z5790 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),Z7054,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3620⟩,⟨⟨(R u65 Z845 65),(R (R Z4983 u14 14) u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z6102,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7416,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4302,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5395 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R Z6753 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3116⟩,⟨⟨(R u65 Z428 65),Z4604,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5589,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,(R Z6868 u68 68),Z2252,Z2252⟩,Z3447⟩,⟨⟨(R Z702 u110 110),(R (R Z4830 u45 45) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1542 126),(R (R Z5821 u45 45) u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2619 52),Z7124,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3696⟩,⟨⟨(R u84 Z894 84),(R (R Z5034 u14 14) u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1744 102),Z6198,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2851 u63 63),Z7508,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4074 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R Z5250 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,(R Z6430 u104 104),Z1805,Z1805⟩,⟨(R Z2926 u116 116),Z7598,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4360,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z5473 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6793 u68 68),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z503,(R Z4666 u48 48),Z503,Z503⟩,⟨Z1341,Z5641,Z1341,Z1341⟩,⟨(R u111 Z2431 111),Z6920,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3534⟩,⟨⟨Z758,(R (R Z4885 u48 48) u76 76),Z758,Z758⟩,⟨Z1614,Z5854,Z1614,Z1614⟩,⟨(R u52 Z2668 52),Z7220,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4192,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5298,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1827,(R Z6634 u104 104),Z1827,Z1827⟩,⟨(R u121 Z2957 121),Z7698,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4411 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z5496,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6820 u68 68),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3339⟩,⟨⟨Z551,Z4715,Z551,Z551⟩,⟨Z1379,(R Z5689 u48 48),Z1379,Z1379⟩,⟨(R u57 Z2509 57),Z6988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨(R Z807 u76 76),(R Z4947 u14 14),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1650,(R Z5998 u68 68),Z1650,Z1650⟩,⟨Z2748,Z7308,Z2748,Z2748⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4266,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z5347,Z1072,Z1072⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6734 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z3046 121),(R Z7823 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4494,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,(R (R Z5563 u45 45) u93 93),Z1223,Z1223⟩,⟨(R u111 Z2226 111),(R (R Z6847 u28 28) u68 68),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3386⟩,⟨⟨(R Z649 u93 93),(R (R Z4792 u48 48) u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1433,(R Z5796 u48 48),Z1433,Z1433⟩,⟨(R u52 Z2564 52),Z7062,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3645⟩,⟨⟨(R u65 Z853 65),(R (R Z4994 u14 14) u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z6126,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),(R Z7449 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4307,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z5400 u48 48),Z1109,Z1109⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6758 u68 68),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R Z3123 u116 116)⟩,⟨⟨Z440,Z4616,Z440,Z440⟩,⟨(R u121 Z1277 121),Z5593,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z6886,Z2262,Z2262⟩,Z3472⟩,⟨⟨(R u7 Z707 7),(R (R Z4841 u45 45) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1547 u93 93),(R Z5826 u45 45),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2629,Z7154,Z2629,Z2629⟩,Z3715⟩,⟨⟨(R u84 Z901 84),(R (R Z5039 u14 14) u48 48),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1757 102),Z6298,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2858,Z7518,Z2858,Z2858⟩,(R Z4034 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27374 ok27374)
