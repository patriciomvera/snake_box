import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s34555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963856087935844363) (lf 8191327227616722354196) (lf 155653)) (node (lf 774711505958748292) (lf 126455112319016) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 42336231399437) (lf 8265123232001670463546) (lf 42336231399437) (lf 42336231399437)) (node (lf 827437) (lf 1130514568553513002) (lf 827437) (lf 827437))) (node (node (lf 81000834017446539126980612) (lf 963886874261880843) (lf 891809487940616224) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 128654404042796) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121510599237781) (lf 1080990361923141704) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056411) (lf 7010438362724686807048) (lf 2056411) (lf 2056411))) (node (node (lf 7822122132367603810436) (lf 128653061865496) (lf 8560181054193896308774) (lf 7822122132367603810436)) (node (lf 12148048020) (lf 8486421107193269551156) (lf 12148048020) (lf 12148048020)) (node (lf 121510733439131) (lf 1080983764853358682) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309863) (lf 8191237149027105013768) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305635340) (lf 10469802012) (lf 8560262136579375169606) (lf 1279039888305635340)) (node (lf 117111747289221) (lf 119860458373196) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 1130514567077117972) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 7969741114352389636108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106663500726404) (lf 963869282075574283) (lf 7969741119849947774998) (lf 106663500726404)) (node (lf 2751782949) (lf 918826688061177896) (lf 2751782949) (lf 2751782949)) (node (lf 1712331) (lf 1080966173606936634) (lf 1712331) (lf 1712331)) (node (lf 16040943847) (lf 1130522266477199422) (lf 16040943847) (lf 16040943847))) (node (node (lf 9961448981879765155846) (lf 119855223881739) (lf 999907975236206624) (lf 9961448981879765155846)) (node (lf 95119165653132) (lf 7896161321232462676012) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511405016791359471638) (lf 1080976068271964236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3482023) (lf 8559982879317617229832) (lf 3482023) (lf 3482023))) (node (node (lf 14362534034) (lf 8265096191712208519192) (lf 8781541985277836836906) (lf 14362534034)) (node (lf 105015911276715) (lf 8855419039062914973748) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 1053968763756265572) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 8191327221019652587528) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 1035913683047874588) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 123159664394326) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 1130534358420930582) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457383) (lf 7453367388276404027404) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 102259413696523) (lf 7674755344256643710998) (lf 11074117765)) (node (lf 57727649128457) (lf 8043744278822639026216) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750363153) (lf 1053947873035321408) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507124760752) (lf 1130525566220091472) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659219) (lf 7526974227183351070744) (lf 7674728330355460833316) (lf 10134659219)) (node (lf 62126769446953) (lf 94566456524844) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 1053958868151599188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522835) (lf 8191093033839028895752) (lf 3522835) (lf 3522835))) (node (node (lf 5972959257) (lf 1035911484024848408) (lf 7969885257028256448574) (lf 5972959257)) (node (lf 1564858) (lf 112162668904506) (lf 1564858) (lf 1564858)) (node (lf 123160269373654) (lf 1130496974085505032) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195205) (lf 7674512144379207122956) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919820304) (lf 1053928081826021404) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745221) (lf 15033417824) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139051561) (lf 138000118136864) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424627) (lf 8560226075896518934540) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605869320014209030) (lf 1053947873035026443) (lf 8781415875692177211418) (lf 79791760605869320014209030)) (node (lf 1044931881915941000) (lf 8855491090059883266088) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14295916691) (lf 1008923970718318664) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8781280757807751200776) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 8855211858086892765208) (lf 8191147093527231856678) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 8855446079352376918102) (lf 15101272279) (lf 15101272279)) (node (lf 3440925) (lf 7969759126551875895304) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 774704904525938716) (lf 7674755369545411149892) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 12885721152) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 7231817308207136849932) (lf 3244369) (lf 3244369))) (node (node (lf 8338730055520019054755) (lf 8633850937998068514856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328511995280900106) (lf 8855301948771138011194) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 131407411962027) (lf 1130534359360454692) (lf 131407411962027) (lf 131407411962027)) (node (lf 702645106632753163) (lf 7231862348601457147924) (lf 702645106632753163) (lf 702645106632753163))))) (node (node (node (node (lf 286731) (lf 85770362912779) (lf 855766396733489174) (lf 286731)) (node (lf 10846892702916925472774) (lf 8043618178033072422952) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121509793849541) (lf 8855419042361449857082) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574827) (lf 1130531061228175402) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552966797) (lf 116556688949259) (lf 891817184522125344) (lf 112711552966797)) (node (lf 26941055131661) (lf 8043618180232095678508) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217428) (lf 131949851967560) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69826438225983) (lf 7674521149379438624776) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230220957885309060) (lf 864774696171208728) (lf 7969930279830390702118) (lf 7822230220957885309060)) (node (lf 4362412057) (lf 954862083760619572) (lf 4362412057) (lf 4362412057)) (node (lf 9224371956933029675210) (lf 1035947769519194202) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244331) (lf 7674737322161552801800) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230805) (lf 7527109337371195686940) (lf 8781695123058330501190) (lf 121506572230805)) (node (lf 116561454579844) (lf 128656551526476) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563847118798886) (lf 1130488178931875862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277151) (lf 7305676342096147333132) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 12482723851) (lf 7305766419586253045782) (lf 2483101701)) (node (lf 57727649128487) (lf 92365688209448) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663175) (lf 8855355995265201438784) (lf 1663175) (lf 1663175)) (node (lf 62129856913489) (lf 1130512371275055172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 123153758814219) (lf 1044949469739221024) (lf 5435957261)) (node (lf 4228259887) (lf 954857687458938924) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881943) (lf 8855491109851092566092) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 891787497707929608) (lf 3260681) (lf 3260681))) (node (node (lf 1677910037) (lf 8043744270026546003992) (lf 7305793455477668479024) (lf 1677910037)) (node (lf 1126004372998078618) (lf 1008905281033994292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 128651317035108) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277113) (lf 8781695088973470040072) (lf 3277113) (lf 3277113))) (node (node (lf 6375596055) (lf 8633995046589074866204) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 131955757547606) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394278) (lf 1130496975293464602) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441003) (lf 7453376395475658784780) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 981886979388424203) (lf 8560262110191096102934) (lf 13221798021)) (node (lf 128104447402149) (lf 8855401018067335692328) (lf 128104447402149) (lf 128104447402149)) (node (lf 12396716473473078722576) (lf 8855473088855513284672) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 811059) (lf 1130531064717836382) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 92369177608216) (lf 7674737337554715590692) (lf 10403111059)) (node (lf 91882494649641645491159056) (lf 1053936879261270060) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603545) (lf 8855473099850629562452) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211543) (lf 7231871349203642138632) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507017) (lf 8634112137980363456536) (lf 7969930293024530235454) (lf 119307280507017)) (node (lf 35738356162593) (lf 123157785346106) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 1130512367248523272) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260743) (lf 8781316788803793485836) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1032292) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960214593576) (lf 138002265882656) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3252619) (lf 7674521155976508391444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11275411588) (lf 119852807815179) (lf 7969849208440028119066) (lf 11275411588)) (node (lf 58827831894059) (lf 810742497637990444) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 1008926169741606984) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 7010429355525432049672) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 810731502521712664) (lf 7969849215037097885734) (lf 99516339626131)) (node (lf 12148170899) (lf 8043645206227906461748) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493337) (lf 117656200708182) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211553) (lf 8560081958509419560968) (lf 3211553) (lf 3211553))) (node (node (lf 120409073885339) (lf 810733699665920028) (lf 8560226106682844512324) (lf 120409073885339)) (node (lf 14161600707) (lf 12885934144) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1130514566540247052) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 7969687071156861091852) (lf 3391829) (lf 3391829))) (node (node (lf 55528894308389) (lf 810740298614734888) (lf 55528894308389) (lf 55528894308389)) (node (lf 15772262603) (lf 1053944574500208698) (lf 15772262603) (lf 15772262603)) (node (lf 1126030764498763946) (lf 1130511269750145062) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 918817891967762443) (lf 7231979442191768993812) (lf 918817891967762443) (lf 918817891967762443))))) (node (node (node (node (lf 548899) (lf 918828887084204043) (lf 972859988789952534) (lf 548899)) (node (lf 10847144907794593103878) (lf 7527136365566029725736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 1053944574500438074) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 1130514568956166192) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112161730035853) (lf 1080981565829988363) (lf 1044939574134423584) (lf 112161730035853)) (node (lf 3020201997) (lf 94564711465004) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 963882478899740748) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 8781325793804024987656) (lf 3162371) (lf 3162371))) (node (node (lf 84023517438318590189256710) (lf 1008889885857742872) (lf 8781650069469870669862) (lf 84023517438318590189256710)) (node (lf 171528109228056) (lf 8265105214304626065460) (lf 171528109228056) (lf 171528109228056)) (node (lf 15101305051) (lf 1035951066443448416) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 8781541966586139164680) (lf 3211569) (lf 3211569))) (node (node (lf 120956816408724) (lf 8633913981795782049820) (lf 8560262142076933308496) (lf 120956816408724)) (node (lf 47833655337027) (lf 119860995244116) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643239) (lf 1130496975025029142) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440993) (lf 8560054939110678544396) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 14630469643) (lf 7453367393773962166294) (lf 4630618117)) (node (lf 3288670245) (lf 92367433039912) (lf 3288670245) (lf 3288670245)) (node (lf 1958087) (lf 8265123235300205346880) (lf 1958087) (lf 1958087)) (node (lf 62129454063665) (lf 1130517868967493702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 126452293746699) (lf 6494001601647080685604) (lf 3288604689)) (node (lf 7449468971) (lf 981879283478380588) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 963886875201421396) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195149) (lf 1044909887320227848) (lf 3195149) (lf 3195149))) (node (node (lf 1677910025) (lf 8265123213309972791320) (lf 8191291214212866113584) (lf 1677910025)) (node (lf 69823350956091) (lf 98964503035956) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 1080992561886003306) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473723) (lf 6051198665889813790732) (lf 3473723) (lf 3473723))) (node (node (lf 53328528777241) (lf 963856088875843612) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874311) (lf 126458467762266) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 1130512368456482842) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244399) (lf 8560181039900245147660) (lf 3244399) (lf 3244399)))) (node (node (node (lf 319495) (lf 102263037575179) (lf 882790193923620890) (lf 319495)) (node (lf 97318121808009) (lf 981877086199955496) (lf 97318121808009) (lf 97318121808009)) (node (lf 131956429430988) (lf 1035940071326974024) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023651) (lf 5534653800828964536328) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 8264898033328603856920) (lf 8191291207615796346916) (lf 14161240211)) (node (lf 132504104607917) (lf 112162266251316) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 981902373222563926) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 7969741112153366380552) (lf 3326231) (lf 3326231))) (node (node (lf 118757524684936) (lf 7084306414808068325404) (lf 8191327250706466537534) (lf 118757524684936)) (node (lf 1581246) (lf 131953878499386) (lf 1581246) (lf 1581246)) (node (lf 1585320401054597152) (lf 1130531058946473992) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457353) (lf 7453160222693544607756) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 1080949680932519964) (lf 11476967587) (lf 11476967587)) (node (lf 99135164195684672269221896) (lf 131957099724906) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145129) (lf 1130494776941264932) (lf 16175145129) (lf 16175145129)) (node (lf 3416479) (lf 7969687075554907602964) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 954875276826345483) (lf 8560226083593100328986) (lf 106507)) (node (lf 90068884532267569981440010) (lf 11543314476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522516036) (lf 1053965465221333064) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781975) (lf 7969660047360073564168) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 10201137176) (lf 7674728331454972461094) (lf 117108525703317)) (node (lf 3557187621) (lf 8633941016587685855284) (lf 3557187621) (lf 3557187621)) (node (lf 1794139) (lf 1080981566769725526) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 7969849198544423469064) (lf 3326241) (lf 3326241))) (node (node (lf 981886983818403986) (lf 8855247889082935050268) (lf 8560289157077627813956) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 14630469704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1053968771877191842) (lf 1130488178797658132) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3539285) (lf 882782497342226444) (lf 3539285) (lf 3539285))) (node (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (node (lf 15772246211) (lf 8633995063081749282874) (lf 15772246211) (lf 15772246211)) (node (lf 925803) (lf 1130522264866586662) (lf 925803) (lf 925803)) (node (lf 1008889885857349643) (lf 8191237155624174780436) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 1597573) (lf 864790088797028363) (lf 7674584207470803320854) (lf 1597573)) (node (lf 15436415143) (lf 864783494143279144) (lf 15436415143) (lf 15436415143)) (node (lf 936861435992506508) (lf 8855473085556978401338) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584177088541540398) (lf 1130511271360757822) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 253963) (lf 1035947767908483083) (lf 999906875724562464) (lf 253963)) (node (lf 97318390243469) (lf 918828888695078956) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 981896877409255500) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 7453178234893030866952) (lf 3252619) (lf 3252619))) (node (node (lf 10201784466) (lf 8265060162915189489688) (lf 8191210146121038413866) (lf 10201784466)) (node (lf 1414164371814629418) (lf 8265123228703135580212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305045) (lf 8855473106447699329120) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 7969930263337716285448) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 8633941003393546321948) (lf 8781650096957661364312) (lf 2214846491)) (node (lf 12027736542807803314182) (lf 128657088397396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805324288167) (lf 1130514567211335702) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457381) (lf 7453340366678639755276) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 8781532967083465801750) (lf 10000343173)) (node (lf 7046766629) (lf 8633995053186144632872) (lf 7046766629) (lf 7046766629)) (node (lf 53331750395977) (lf 1008911876358930496) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 1130517869235929162) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 6346382606463792283672) (lf 8560036937906308562980) (lf 1543675923)) (node (lf 1450033) (lf 8855446056262632734764) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 1008922871475208276) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244303) (lf 7231862342004387381256) (lf 3244303) (lf 3244303))) (node (node (lf 1677893641) (lf 981868290106933272) (lf 7969876249829001691198) (lf 1677893641)) (node (lf 11732696719070832476190) (lf 1053941277307781172) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913288357932669026334) (lf 1130488177992351752) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3277119) (lf 7010429357724455305228) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293657) (lf 8634058096983858167836) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259986953) (lf 15033204832) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498665) (lf 1130531060154433562) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457393) (lf 8191264172823892541452) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40134926082057) (lf 981890277923356683) (lf 7969741122048971030554) (lf 40134926082057)) (node (lf 792726454291169416) (lf 1080956277062664232) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 1008922871206674504) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 7305541231908302716936) (lf 2056403) (lf 2056403))) (node (node (lf 46731190542357) (lf 7527046284777389129752) (lf 8191120071929467584550) (lf 46731190542357)) (node (lf 131953275011240) (lf 123157382692916) (lf 131953275011240) (lf 131953275011240)) (node (lf 12691792317210438467608) (lf 981902374967394390) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277083) (lf 7231889363602151653384) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 7969885260326791331908) (lf 50031738724379)) (node (lf 4765294659) (lf 116561118134336) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095064) (lf 1130488178260787212) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293515) (lf 6051225687487578062860) (lf 3293515) (lf 3293515))) (node (node (lf 12013854883) (lf 7822194198753371848744) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 8043645209526441345082) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960491) (lf 1130512369127571492) (lf 7449960491) (lf 7449960491)) (node (lf 3441023) (lf 882786895388737556) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155085) (lf 112156897542155) (lf 891803990382395424) (lf 1155085)) (node (lf 129205167022243) (lf 119858310889516) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510599237843) (lf 128649974808648) (lf 121510599237843) (lf 121510599237843)) (node (lf 2015448) (lf 675614713043927048) (lf 2015448) (lf 2015448))) (node (node (lf 99516339626117) (lf 119856968712216) (lf 7453376409769309945894) (lf 99516339626117)) (node (lf 99517816152213) (lf 98962757976116) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 8855446081551400173658) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 7305793433487435923464) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 116558702215196) (lf 7969930297422576746566) (lf 18143888236557)) (node (lf 55531042054213) (lf 16107044936) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1130496974890811412) (lf 1892455) (lf 1892455)) (node (lf 3473751) (lf 972854491231813644) (lf 3473751) (lf 3473751))) (node (node (lf 95119098552453) (lf 117659019165736) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 8043744288718243676218) (lf 1679437) (lf 1679437)) (node (lf 925797) (lf 1130500274902138922) (lf 925797) (lf 925797)) (node (lf 10469212171) (lf 8191246162823429537812) (lf 10469212171) (lf 10469212171)))))) (node (node (node (node (node (lf 286725) (lf 981870486713761803) (lf 7305604289999667413014) (lf 286725)) (node (lf 810740302977712260) (lf 128654135607336) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 981886980059775034) (lf 44535388872717) (lf 44535388872717)) (node (lf 630829) (lf 1130517867088445482) (lf 630829) (lf 630829))) (node (node (lf 81000834017453136398098442) (lf 981901273039798283) (lf 972874282441244704) (lf 81000834017453136398098442)) (node (lf 128655344099490) (lf 131952938975276) (lf 128655344099490) (lf 128655344099490)) (node (lf 119311307415701) (lf 126452293746760) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 7231799291609604079624) (lf 2056379) (lf 2056379))) (node (node (lf 7822230220957885309074) (lf 131951596797976) (lf 8781541983078813581350) (lf 7822230220957885309074)) (node (lf 4362510377) (lf 8633995059783214399540) (lf 4362510377) (lf 4362510377)) (node (lf 122610245066907) (lf 119855223963738) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247))) (node (node (lf 1279038238836817932) (lf 126454307012636) (lf 8781623065464292442182) (lf 1279038238836817932)) (node (lf 116561924366530) (lf 123158993305676) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029808136231) (lf 1130517865612050452) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 8191102043237306908684) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 981883680853491723) (lf 8560036930209727168534) (lf 1089541)) (node (lf 22542605918217) (lf 954855485617012776) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712327) (lf 1053947873035092032) (lf 1712327) (lf 1712327)) (node (lf 131957436268774) (lf 1130525565012131902) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1140957193) (lf 123152013983755) (lf 1044943972181000224) (lf 1140957193)) (node (lf 96768634421388) (lf 954857685714108460) (lf 96768634421388) (lf 96768634421388)) (node (lf 103367511432038939215052822) (lf 112158642569292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178761) (lf 747672307484590088) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 954846690597830680) (lf 7231979457584931782704) (lf 1253401)) (node (lf 105015911211163) (lf 981883683269722164) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 1080990361923141732) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 8560262102494514708488) (lf 3178809) (lf 3178809))) (node (node (lf 4228112411) (lf 1053928081825792028) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 14362116182) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 137999044313114) (lf 131407143297191) (lf 131407143297191)) (node (lf 3228009) (lf 7674728317161321299980) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221601413) (lf 918836583665713163) (lf 8191291199919214952470) (lf 13221601413)) (node (lf 7046766601) (lf 963862685945610280) (lf 7046766601) (lf 7046766601)) (node (lf 12396644407632368042000) (lf 1080969471202197568) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1085498367650955440) (lf 1130531063778312272) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403094675) (lf 702645111464624152) (lf 7969876235535350530084) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 8855473077860397006892) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 1080980466318475348) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 8560027915313891016712) (lf 3178773) (lf 3178773))) (node (node (lf 5972893705) (lf 1053925882802765848) (lf 8191246185913173721150) (lf 5972893705)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 7969660049559096819724) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919787536) (lf 1080949679992897564) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166948361) (lf 15435874404) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 138000520839200) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473779) (lf 8781650055176219508748) (lf 3473779) (lf 3473779)))) (node (node (node (lf 92919001325701) (lf 1080969471201902599) (lf 7674638252865355120666) (lf 92919001325701)) (node (lf 1400875) (lf 1080956278002286632) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 117654455763016) (lf 14698602707) (lf 14698602707)) (node (lf 1126035161941164210) (lf 5534689829625983565832) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 86321931657363) (lf 98966247473176) (lf 8560081975002093977638) (lf 86321931657363)) (node (lf 3959840787) (lf 12080627764) (lf 3959840787) (lf 3959840787)) (node (lf 123709622509721) (lf 1035945568885309526) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490077) (lf 8560054936911655288840) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 8486276978811053899804) (lf 8560199085085080240196) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 126456722931776) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 1130500272888872972) (lf 6913040483) (lf 6913040483)) (node (lf 3293521) (lf 7305604284502109274124) (lf 3293521) (lf 3293521))) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (node (lf 12175328519691929477130) (lf 864793391492759610) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 131407411765419) (lf 1130496976098770982) (lf 131407411765419) (lf 131407411765419)) (node (lf 10200743943) (lf 7969732111551181389844) (lf 10200743943) (lf 10200743943))))) (node (node (node (node (lf 548875) (lf 1080956277062172679) (lf 882787994900365334) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8633913988392851816488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 981886981804605498) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 1130534359763107882) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 94568470126724) (lf 981902372551442443) (lf 936853181466918944) (lf 94568470126724)) (node (lf 24741897609229) (lf 8633913990591875072044) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 954875277900152908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1720444884563640414) (lf 7969669054559328321544) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 918817891968155672) (lf 8191291208715307974694) (lf 1237015)) (node (lf 1405158271601672216) (lf 8634031088580233429044) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 9224371956933029675162) (lf 8855491117547673960538) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 7969885227341442498568) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230797) (lf 8043618171436002656284) (lf 8560226109981379395658) (lf 121506572230797)) (node (lf 954875284410613892) (lf 131955086458956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214755541699262988326) (lf 137998775877654) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 7969849206241004863510) (lf 4630585349)) (node (lf 2751782921) (lf 1035920280117641256) (lf 2751782921) (lf 2751782921)) (node (lf 1827019) (lf 8634031095177303195712) (lf 1827019) (lf 1827019)) (node (lf 62129856913457) (lf 1130525565414785092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 128649974808587) (lf 999917870841004064) (lf 2214731785)) (node (lf 7449485359) (lf 963864884968865836) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415303) (lf 1053954471447314508) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 936823494652723208) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 8265105198911463276568) (lf 7969876242132420296752) (lf 18143619768329)) (node (lf 1126004372998013082) (lf 1035926877187637300) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825498701915) (lf 131949851967588) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309881) (lf 5534689831825006821388) (lf 3309881) (lf 3309881))) (node (node (lf 6375858207) (lf 954848889621086236) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 14362329174) (lf 57729259987013) (lf 57729259987013)) (node (lf 8781695141208057757862) (lf 1130500273828397082) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457387) (lf 7674737324360576057356) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7231862348606289805445) (lf 1008908577555300359) (lf 8781623039076013375510) (lf 7231862348606289805445)) (node (lf 97318121824393) (lf 981877084455125032) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101206733) (lf 8855491103254022799424) (lf 15101206733) (lf 15101206733)) (node (lf 679987) (lf 1130534363252768862) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 7084306412609045069848) (lf 7969885242734605287460) (lf 12013723795)) (node (lf 91882494649641645356941328) (lf 1080958477025542188) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 53332287348809) (lf 8855491114249139077204) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 7305658325498614562824) (lf 3227927) (lf 3227927))) (node (node (lf 119307280490633) (lf 1080947481909264408) (lf 8191291221909447508030) (lf 119307280490633)) (node (lf 4362477601) (lf 12483067962) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 1130514566271811592) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 7010438364923710062604) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 1035913684658733084) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 128658296356966) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145191) (lf 138002668584992) (lf 16175145191) (lf 16175145191)) (node (lf 3449251) (lf 6125012668180596998164) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92369178402948) (lf 123151745351687) (lf 7674728324857902694426) (lf 92369178402948)) (node (lf 90067113590792198824411146) (lf 8633886968994110799916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 1053962166686400584) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7231790284410349322248) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 8855247886883911794712) (lf 8560145025396877279270) (lf 117110136283283)) (node (lf 12550824099) (lf 8265006135112823734324) (lf 12550824099) (lf 12550824099)) (node (lf 14564368537) (lf 8634112172065223917654) (lf 14564368537) (lf 14564368537)) (node (lf 3244321) (lf 7231979435594699227144) (lf 3244321) (lf 3244321))) (node (node (lf 102265051635858) (lf 810733701544968220) (lf 8191327254005001420868) (lf 102265051635858)) (node (lf 15235342531) (lf 13690830920) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1130517865075179532) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 8191048000041778364428) (lf 3424597) (lf 3424597))) (node (node (lf 55528894341157) (lf 8855247895680004816936) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 102263037689914) (lf 120410282221763) (lf 120410282221763)) (node (lf 1126030764498567338) (lf 1130512369261789222) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 954846689523597323) (lf 7305793440084505690132) (lf 954846689523597323) (lf 954846689523597323))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879282806915083) (lf 999881586956828694) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 7822284270745919422504) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301325) (lf 1080966172667314234) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291503) (lf 1130517867491098672) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828892453707908) (lf 117656200593419) (lf 891820483057057824) (lf 918828892453707908)) (node (lf 97318390292645) (lf 1053936877918814252) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 8265123241897275113548) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 693629111553441800) (lf 3187075) (lf 3187075))) (node (node (lf 10256777027746147745798) (lf 83569595187224) (lf 8781695105466144456742) (lf 10256777027746147745798)) (node (lf 1405158271601672216) (lf 963869283015376948) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 14832853205) (lf 1053965465221365856) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 7674755336560062316552) (lf 3244337) (lf 3244337))) (node (node (lf 120956816408716) (lf 8043645193033766928412) (lf 8781623070961850581072) (lf 120956816408716)) (node (lf 56630687899719) (lf 123159530176596) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 1130500273559961622) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 8781415867995595816972) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 15033171979) (lf 7674728322658879438870) (lf 2483200005)) (node (lf 26940786647049) (lf 7822338313941447966760) (lf 26940786647049) (lf 26940786647049)) (node (lf 1958111) (lf 8486484164185122619456) (lf 1958111) (lf 1958111)) (node (lf 13577312605488242360368) (lf 1130525565549002822) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436088337) (lf 1080992560946429963) (lf 7231871364596804927524) (lf 5436088337)) (node (lf 4228243495) (lf 8634058105779951190060) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 8265123246295321624660) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 1071931485487104008) (lf 3244301) (lf 3244301))) (node (node (lf 5972893719) (lf 981868288362102808) (lf 8560289146082511536176) (lf 5972893719)) (node (lf 69823216705583) (lf 8855473082258443518004) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1130480481410842632) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 6124985642184786214924) (lf 3506491) (lf 3506491))) (node (node (lf 53328528777233) (lf 8855401011470265925660) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120453641) (lf 128657491050586) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1130514567479771162) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 8781541968785162420236) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 918839882200645643) (lf 891797393312579610) (lf 581639)) (node (lf 128104984289445) (lf 8486511172588747358248) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728595) (lf 1053954470104891464) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 5682227753418909384712) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 756688306993168408) (lf 8191327236412815376420) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 116560312827956) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287332377) (lf 8486484176279750525014) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162395) (lf 8191102041038283653128) (lf 3162395) (lf 3162395))) (node (node (lf 118757524668552) (lf 7822176177757792567324) (lf 8781650082664010203198) (lf 118757524668552)) (node (lf 12953567408) (lf 12483280954) (lf 12953567408) (lf 12953567408)) (node (lf 123710025212121) (lf 1130534357481406472) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162443) (lf 7674521151578461880332) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 6641602578033813061672) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527523827993837576) (lf 15704506474) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131957033582760) (lf 1130496975964553252) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359103) (lf 747678904554356756) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 963882476215304203) (lf 8781650062872800903194) (lf 221195)) (node (lf 102815948431523) (lf 112161729380396) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522515988) (lf 1080987063388209224) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577798361) (lf 8191020976244990836744) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516071190661) (lf 112160387203096) (lf 7969876236634862157862) (lf 99516071190661)) (node (lf 3557187605) (lf 864790092957876276) (lf 3557187605) (lf 3557187605)) (node (lf 52232909840411) (lf 1008926170010091610) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 8191210127429340741640) (lf 3178789) (lf 3178789))) (node (node (lf 119859250946194) (lf 102265050841116) (lf 8781650085962545086532) (lf 119859250946194)) (node (lf 1613893) (lf 15033172040) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 137998641659924) (lf 6778806341) (lf 6778806341)) (node (lf 3359063) (lf 891789696731185164) (lf 3359063) (lf 3359063))) (node (node (lf 99517145063587) (lf 11274879016) (lf 99517145063587) (lf 99517145063587)) (node (lf 15772377291) (lf 918836587021303866) (lf 15772377291) (lf 15772377291)) (node (lf 876645) (lf 1130525563401519142) (lf 876645) (lf 876645)) (node (lf 1053925882802143243) (lf 8560172037099036901396) (lf 1053925882802143243) (lf 1053925882802143243))))) (node (node (node (node (lf 1335443) (lf 98960878764043) (lf 7231871356900223533078) (lf 1335443)) (node (lf 15436406946) (lf 8486367057400671240232) (lf 15436406946) (lf 15436406946)) (node (lf 990906280989769868) (lf 1035930177333149754) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538450182190) (lf 1130512370872401982) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 385035) (lf 1053962166686400519) (lf 1044942872669356064) (lf 385035)) (node (lf 792728653582860428) (lf 8486421102795223040044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 1008918473428697164) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7674539163777948139528) (lf 3293443) (lf 3293443))) (node (node (lf 117657945956498) (lf 918817893578801176) (lf 7305793452179133595690) (lf 117657945956498)) (node (lf 1414164371814629402) (lf 981883681524891700) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305037) (lf 1035951068054077536) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 8191291192222633558024) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 864776898818342940) (lf 8781695136252470034526) (lf 2214846487)) (node (lf 12027736550504451858438) (lf 131955623329876) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108608413863) (lf 1130517865746268182) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506533) (lf 7969849200743446724620) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 15704342539) (lf 7674737329858134196246) (lf 11074084997)) (node (lf 57727112224777) (lf 7896161319033439420456) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 8634085138372831739968) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789224625) (lf 1130525565817438282) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 6641530511643681980440) (lf 8560081973902582349860) (lf 1812111379)) (node (lf 35737416605737) (lf 1035922479141126188) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571270) (lf 8634085149367948017748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260687) (lf 7305649318299359805448) (lf 3260687) (lf 3260687))) (node (node (lf 5972893717) (lf 1008889886126374936) (lf 8560172060188781084734) (lf 5972893717)) (node (lf 12886466746) (lf 1080962875072053300) (lf 12886466746) (lf 12886466746)) (node (lf 12913288357932668993566) (lf 137997836353544) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3309887) (lf 7231790286609372577804) (lf 3309887) (lf 3309887))) (node (node (lf 87045020344130017658339344) (lf 1008892085149630492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852101) (lf 126458870415456) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243913) (lf 1130534358689366042) (lf 62129454243913) (lf 62129454243913)) (node (lf 3482023) (lf 8560199054298754662412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79790579942186610048679940) (lf 1008911876090232843) (lf 7010528444612839030810) (lf 79790579942186610048679940)) (node (lf 1044931881915957412) (lf 8634112146776456478760) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14430150867) (lf 116554944118856) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 7453115184498247565320) (lf 2056371) (lf 2056371))) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 8560054953404329705510) (lf 46732801155093)) (node (lf 131954281685164) (lf 12080414772) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709622509781) (lf 1008923970986836054) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326235) (lf 7305676339897124077576) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 7084324429206577840156) (lf 8191246189211708604484) (lf 50031738740763)) (node (lf 5033730115) (lf 117660629778496) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095056) (lf 137998104789004) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342667) (lf 6125012663782550487052) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 7895981175048344272936) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 8265006138411358617658) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 1130514568150859812) (lf 7181262891) (lf 7181262891)) (node (lf 3473791) (lf 891794094777696276) (lf 3473791) (lf 3473791)))) (node (node (node (lf 42334217805837) (lf 1053954470104891403) (lf 972868784883023904) (lf 42334217805837)) (node (lf 102266125508770) (lf 123156845821996) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307530389) (lf 131948912345160) (lf 119311307530389) (lf 119311307530389)) (node (lf 16510681304) (lf 6051207670890045292552) (lf 16510681304) (lf 16510681304))) (node (node (lf 117110136348821) (lf 123155503644696) (lf 7674737338654227218470) (lf 117110136348821)) (node (lf 12148162724) (lf 1053941275965325364) (lf 12148162724) (lf 12148162724)) (node (lf 1558295504352788506) (lf 1008926171754922074) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 7453367386077380771848) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 117658213859356) (lf 8191291226307494019142) (lf 15944730714125)) (node (lf 55531042086981) (lf 1032264) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1130500273425743892) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490135) (lf 6272631652368769122316) (lf 3490135) (lf 3490135))) (node (node (lf 99517145063557) (lf 119858042454056) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921925) (lf 8265105217603160948794) (lf 44535388921925) (lf 44535388921925)) (node (lf 925773) (lf 1130507971483648042) (lf 925773) (lf 925773)) (node (lf 85766739034123) (lf 8560181044298291658772) (lf 85766739034123) (lf 85766739034123)))))) (node (node (node (node (node (lf 548869) (lf 1008892084880637963) (lf 747680004065984534) (lf 548869)) (node (lf 810742502000967812) (lf 131952670539816) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301387) (lf 8486484160886587736122) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 1130522265135022122) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 116554944118795) (lf 999895880608120864) (lf 95118293049477)) (node (lf 1417261) (lf 11543756844) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 1080992560946430024) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 7305586267904576503816) (lf 2056413) (lf 2056413))) (node (node (lf 7822230218758660702340) (lf 10201579544) (lf 8191264187117543702566) (lf 7822230218758660702340)) (node (lf 4362510361) (lf 8855355988668131672116) (lf 4362510361) (lf 4362510361)) (node (lf 122610245001371) (lf 8634112174264247173210) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 8781532959386884407304) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305586188) (lf 131951865233436) (lf 8560289158177139441734) (lf 1279039888305586188)) (node (lf 954875284410613892) (lf 13691027532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65427854647335) (lf 1130525562193559572) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490139) (lf 8560036924712169029644) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 98962757812235) (lf 7010555464011580047382) (lf 872488965)) (node (lf 3288670247) (lf 963862685005971496) (lf 3288670247) (lf 3288670247)) (node (lf 1827025) (lf 8265060184905422045248) (lf 1827025) (lf 1827025)) (node (lf 1974385) (lf 1130531062570352702) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1053965465221333003) (lf 972891874627551264) (lf 2214731789)) (node (lf 3288719403) (lf 8486457131592242069548) (lf 3288719403) (lf 3288719403)) (node (lf 119311441748167) (lf 8855473095452583051340) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 855758700152094728) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 8855392002071987912728) (lf 7305766433879904206896) (lf 18143619768341)) (node (lf 102816351084699) (lf 1008905279289163828) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265136760400524181660) (lf 126452293746788) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211577) (lf 8560289124092278980616) (lf 3211577) (lf 3211577))) (node (node (lf 6375596059) (lf 918820092602056732) (lf 6375596059) (lf 6375596059)) (node (lf 126458200121538) (lf 126458199326806) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805189808295) (lf 1130493676758532122) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309929) (lf 7969876222341210996748) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 954865381221548043) (lf 8560226081394077073430) (lf 11074183301)) (node (lf 97318121824421) (lf 8486466136592473571368) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396716465226405969936) (lf 105561572802624) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132506722107568) (lf 1130534362313244752) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 12013707411) (lf 8855139800492854706200) (lf 8191237164420267802660) (lf 12013707411)) (node (lf 91882494582086001678942224) (lf 1035922480751755308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 116556689080404) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 6272640657369000624136) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 1080947480969642008) (lf 8560181067388035842110) (lf 84122774184073)) (node (lf 4362592305) (lf 117660227125306) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018385) (lf 1130507969201946632) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 8191020978444014092300) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972785569808) (lf 85770363502620) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57729259970569) (lf 15704342628) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 138001460477984) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506547) (lf 675621310113693716) (lf 3506547) (lf 3506547)))) (node (node (node (lf 92369178402948) (lf 1080969471201902603) (lf 8191147086930162090010) (lf 92369178402948)) (node (lf 32438747504683) (lf 98967589650476) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134467) (lf 1053959967663112264) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 666607513789169672) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190675) (lf 810731500642664472) (lf 7231979452087373643814) (lf 99516071190675)) (node (lf 12550840499) (lf 837768493448773684) (lf 12550840499) (lf 12550840499)) (node (lf 14564384921) (lf 1053959967663226966) (lf 14564384921) (lf 14564384921)) (node (lf 3522845) (lf 7231916385199915925512) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 8633850931400998748188) (lf 7969930296323065118788) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 128655746220096) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 7453178237092054122508) (lf 3342673) (lf 3342673))) (node (node (lf 29140078370853) (lf 7527082322370501181480) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175328519691862294538) (lf 981886979388538938) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 129207851638955) (lf 1130500274633703462) (lf 129207851638955) (lf 129207851638955)) (node (lf 10200743947) (lf 7010528441314304147476) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 286739) (lf 11543085063) (lf 891795194289324054) (lf 286739)) (node (lf 10847144904496058220550) (lf 837761898123837480) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793849485) (lf 1008908579568877626) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574823) (lf 1130507971886301232) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112160656171140) (lf 1008923970718318603) (lf 972881979022753824) (lf 112160656171140)) (node (lf 26941055082509) (lf 7896071249239915102252) (lf 26941055082509) (lf 26941055082509)) (node (lf 990909030104334484) (lf 8486457149184428113996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884563640382) (lf 8191029983444245594120) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47830836387863) (lf 954846689523990552) (lf 8560226090190170095654) (lf 47830836387863)) (node (lf 171528109326360) (lf 8855392017465150701620) (lf 171528109326360) (lf 171528109326360)) (node (lf 9224362949183415074970) (lf 1053962168028708954) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 8191246156226359771144) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 8264979100320919928860) (lf 8191327257303536304202) (lf 121506572181645)) (node (lf 116561924366468) (lf 13691240524) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407277777123) (lf 1130493676490096662) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375457) (lf 7674611223571009454092) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 8191210135125922136086) (lf 1409392645)) (node (lf 7046766631) (lf 1053934678895558696) (lf 7046766631) (lf 7046766631)) (node (lf 1958091) (lf 963875880085143616) (lf 1958091) (lf 1958091)) (node (lf 62129856716849) (lf 1130534361507938372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 131948912345099) (lf 1044953867785797664) (lf 3288473609)) (node (lf 3154468903) (lf 8855401020266358947884) (lf 3154468903) (lf 3154468903)) (node (lf 119311441649815) (lf 8043744303011894837332) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 972852292208558088) (lf 3326217) (lf 3326217))) (node (node (lf 2214797335) (lf 963853889852588056) (lf 7969885249331675054128) (lf 2214797335)) (node (lf 1126002723126591642) (lf 1053941275965554740) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701911) (lf 1053968765098475622) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359035) (lf 5682263784414951669772) (lf 3359035) (lf 3359035))) (node (node (lf 18143888220177) (lf 8634031075386093895708) (lf 18143888220177) (lf 18143888220177)) (node (lf 40136939708425) (lf 123159932829786) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076843046387410583718) (lf 1130507970409906202) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506539) (lf 7969885229540465754124) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 102261292744715) (lf 747682203089240090) (lf 73735)) (node (lf 128104984289447) (lf 8486484150990983086120) (lf 128104984289447) (lf 128104984289447)) (node (lf 16174948557) (lf 1080969472141819968) (lf 16174948557) (lf 16174948557)) (node (lf 1666396739890462770) (lf 1130534363923857512) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 756688305114120216) (lf 8191246171619522560036) (lf 14161207443)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287348761) (lf 1053958869493825620) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 7453232278088559411208) (lf 3277079) (lf 3277079))) (node (node (lf 84122707067016) (lf 6641584557038233780252) (lf 8560226103384309628990) (lf 84122707067016)) (node (lf 12953567408) (lf 126456320278586) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315920) (lf 1130517864806744072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342663) (lf 7231799293808627335180) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 8855491083462813499420) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 131956831289446) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404841) (lf 138003608223776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3187075) (lf 7231817312605183361044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11275534473) (lf 123151745351691) (lf 8560172040397571784730) (lf 11275534473)) (node (lf 90068884478223274941366282) (lf 102266124582956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 119855223881800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 7305577260705321746440) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657349) (lf 102264782405656) (lf 8781505954281794551846) (lf 86321931657349)) (node (lf 12550824083) (lf 864790091213045812) (lf 12550824083) (lf 12550824083)) (node (lf 15101272217) (lf 1035945570495938646) (lf 15101272217) (lf 15101272217)) (node (lf 3277089) (lf 7305766411889671651336) (lf 3277089) (lf 3277089))) (node (node (lf 119857237680274) (lf 8486313007608072929308) (lf 8560262135479863541828) (lf 119857237680274)) (node (lf 14161633475) (lf 14227767368) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 1130525561656688652) (lf 15772442819) (lf 15772442819)) (node (lf 3473749) (lf 8781343810401557757964) (lf 3473749) (lf 3473749))) (node (node (lf 88253503491431971867082756) (lf 810740300359565352) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129206375243971) (lf 8043699252721969889338) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126029114627145898) (lf 1130514568285077542) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 981868287690473483) (lf 7674728321559367811092) (lf 981868287690473483) (lf 981868287690473483))))) (node (node (node (node (lf 1204357) (lf 1008900880973791243) (lf 1044917583901622294) (lf 1204357)) (node (lf 11275657378) (lf 7896071247040891846696) (lf 11275657378) (lf 11275657378)) (node (lf 121509793800333) (lf 102263037919290) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995246) (lf 1130525564072607792) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 253969) (lf 119853479051271) (lf 936856480001851424) (lf 253969)) (node (lf 97318390292621) (lf 1080958476085690412) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 981896875664425036) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7231817306008113594376) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044749778950) (lf 1053925882802536472) (lf 7674701312056231444522) (lf 10256777031044749778950)) (node (lf 1531963) (lf 8855401024664405458996) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1080987063388242016) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 8191264170624869285896) (lf 3309873) (lf 3309873))) (node (node (lf 990878240020267148) (lf 8265006121918684200988) (lf 8560289163674697580624) (lf 990878240020267148)) (node (lf 56630687883331) (lf 14227898452) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 1130507970141470742) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 7674638245168773726220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 819207) (lf 8191237156723686408214) (lf 4630683653)) (node (lf 57727649128485) (lf 8265060171711282511912) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978771065159878) (lf 8634058116775067467840) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192074449) (lf 1130531063107223622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219409) (lf 131949851967499) (lf 7969741127546529169444) (lf 5436219409)) (node (lf 7449468967) (lf 1008900881242652716) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 981901273710936148) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 8486484142194890063896) (lf 7305793463174249873470) (lf 2214797333)) (node (lf 11732417495893935505438) (lf 1035926878798266420) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825364451359) (lf 1130484879457419272) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522875) (lf 6272559594774731063308) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 981870487385358364) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745223) (lf 131956025983066) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 1130517866014703642) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309935) (lf 7674755338759085572108) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 954868679756480523) (lf 936833390257373210) (lf 1122313)) (node (lf 128104447385737) (lf 1035920280117870632) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 1080976068271767624) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 6124949611188743929864) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 6641602569237720039448) (lf 8560289139485441769508) (lf 1220629)) (node (lf 105564995944616) (lf 117659824472116) (lf 105564995944616) (lf 105564995944616)) (node (lf 48933972287513) (lf 8634058128869695373398) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 8560036922513145774088) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 8264898035527627112476) (lf 8781695118660283990078) (lf 1269787)) (node (lf 1581232) (lf 12885491776) (lf 1581232) (lf 1581232)) (node (lf 123709890961617) (lf 1130484879725854732) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195211) (lf 8559964867118130970636) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 94569274638376) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485861384) (lf 16107159664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1130500274499485732) (lf 1925227) (lf 1925227)) (node (lf 3383707) (lf 792714901499150356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 981896874993221643) (lf 882795691481792544) (lf 352267)) (node (lf 129204227498147) (lf 116559775957036) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531270608053633044) (lf 123153758814280) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16510681304) (lf 8559955857719852957704) (lf 16510681304) (lf 16510681304))) (node (node (lf 117108257235077) (lf 116558433779736) (lf 8191237165519779430438) (lf 117108257235077)) (node (lf 3557072917) (lf 918833285130944564) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275530) (lf 8486511200076538052698) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 8560145008904202862600) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 105563585773596) (lf 8781695121958818873412) (lf 1286173)) (node (lf 46734412161093) (lf 819272) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 1130493676355878932) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408215) (lf 909804095509102604) (lf 3408215) (lf 3408215))) (node (node (lf 99517413499043) (lf 112161460944936) (lf 99517413499043) (lf 99517413499043)) (node (lf 129207314768067) (lf 954865382295502906) (lf 129207314768067) (lf 129207314768067)) (node (lf 876621) (lf 1130531060959739942) (lf 876621) (lf 876621)) (node (lf 83571339624459) (lf 8781532965983954173972) (lf 83571339624459) (lf 83571339624459))))) (node (node (node (node (lf 1597587) (lf 918833285130780683) (lf 7305658333195195957270) (lf 1597587)) (node (lf 1384489) (lf 8633941009990616088616) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 8855491099955487916090) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090855) (lf 1130514569895690302) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385031) (lf 1053962166686400523) (lf 936857579513495584) (lf 385031)) (node (lf 96768634470564) (lf 8633995055385167888428) (lf 96768634470564) (lf 96768634470564)) (node (lf 103367511432038939215151174) (lf 1035940071327170636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 7969687068957837836296) (lf 3318163) (lf 3318163))) (node (node (lf 117657945956498) (lf 8855355973274968883224) (lf 8560172049193664806954) (lf 117657945956498)) (node (lf 1414164371814563866) (lf 8486484157588052852788) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101304989) (lf 8855491120846208843872) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 8560226073697495678984) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 954848888547246108) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504384708614) (lf 14228111444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526567) (lf 1130525562327777302) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539301) (lf 8191210129628363997196) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 16107044875) (lf 8560181045397803286550) (lf 13221568645)) (node (lf 3288670217) (lf 954855486690852904) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 8855446067257749012544) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124957392) (lf 1130531063375659082) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1812127763) (lf 85772107743256) (lf 7969849213937586257956) (lf 1812127763)) (node (lf 62125695672361) (lf 1053936877919043628) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 7674584199774221926408) (lf 3293455) (lf 3293455))) (node (node (lf 2214797321) (lf 8855446045267516456984) (lf 8781532989073698357310) (lf 2214797321)) (node (lf 12886466746) (lf 105565599039546) (lf 12886466746) (lf 12886466746)) (node (lf 12913288357382577635358) (lf 1130493675550572552) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 87046200935750735069642768) (lf 8855446047466539712540) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729796874309) (lf 128657893703776) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 137999715434528) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359091) (lf 8781559983183671934988) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760533807327459983364) (lf 105559827677195) (lf 7674611231267590848538) (lf 79791760533807327459983364)) (node (lf 1044928033423917192) (lf 8855473075661373751336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698586323) (lf 1053958868151468104) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 7674476113383164837896) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 8043555118842196099096) (lf 7231916401692590342182) (lf 46732801187861)) (node (lf 131954281685160) (lf 126455917625396) (lf 131954281685160) (lf 131954281685160)) (node (lf 14564384981) (lf 8486511197877514797142) (lf 14564384981) (lf 14564384981)) (node (lf 3375389) (lf 7453250292487068925960) (lf 3375389) (lf 3375389))) (node (node (lf 50031738707987) (lf 7822194192156302082076) (lf 8560181070686570725444) (lf 50031738707987)) (node (lf 5033746499) (lf 119859653066816) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062288) (lf 1130493675819008012) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178833) (lf 6272586616372495335436) (lf 3178833) (lf 3178833))) (node (node (lf 12013887651) (lf 774711501595705384) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 8486367067296275890234) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 1130517866685792292) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506559) (lf 972858889278324756) (lf 3506559) (lf 3506559)))) (node (node (node (lf 80999653353768227677749252) (lf 1080976068271767563) (lf 1044926379994693664) (lf 80999653353768227677749252)) (node (lf 128654404575394) (lf 11543543852) (lf 128654404575394) (lf 128654404575394)) (node (lf 121510330785989) (lf 8456536136) (lf 121510330785989) (lf 121510330785989)) (node (lf 1900760) (lf 6124994647185017716744) (lf 1900760) (lf 1900760))) (node (node (lf 117110136283269) (lf 10201366552) (lf 7969885243834116915238) (lf 117110136283269)) (node (lf 12148162708) (lf 7822338320538517733428) (lf 12148162708) (lf 12148162708)) (node (lf 12765570287405265141786) (lf 1035947767908565082) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 7674728314962298044424) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 119857237147676) (lf 8560226107782356140102) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 1130507970007253012) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 7453232280287582666764) (lf 3277145) (lf 3277145))) (node (node (lf 99517413499013) (lf 123156577386536) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436448843) (lf 8855401027962940342330) (lf 5436448843) (lf 5436448843)) (node (lf 925741) (lf 1130511270018580522) (lf 925741) (lf 925741)) (node (lf 918820090991050763) (lf 7969930269934786052116) (lf 918820090991050763) (lf 918820090991050763)))))) (node (node (node (node (node (lf 155659) (lf 85768618082315) (lf 792716001010778134) (lf 155659)) (node (lf 810742502202318980) (lf 11275321384) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912724082829) (lf 8634058113476532584506) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 1130525563669954602) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552835717) (lf 1053958868151468043) (lf 882809985133166624) (lf 112711552835717)) (node (lf 26941055131685) (lf 7084387488397454164012) (lf 26941055131685) (lf 26941055131685)) (node (lf 990910679573217476) (lf 128651317035080) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2048220) (lf 7453160220494521352200) (lf 2048220) (lf 2048220))) (node (node (lf 7822230220957683957892) (lf 8043618169236979400728) (lf 8560199068592405823526) (lf 7822230220957683957892)) (node (lf 3557105689) (lf 8043735278220454035508) (lf 3557105689) (lf 3557105689)) (node (lf 120410684874907) (lf 8855473103149164445786) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7453376393276635529224) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 10470015004) (lf 8781650087062056714310) (lf 86322065875085)) (node (lf 112163408068740) (lf 126457528238156) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798918) (lf 1130534358286712852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539291) (lf 7010528436916257636364) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 98964502642699) (lf 7969786155846221561878) (lf 1409359877)) (node (lf 26940786663433) (lf 1008898681950765096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958097) (lf 918839883811356736) (lf 1958097) (lf 1958097)) (node (lf 7584210993) (lf 1130534361105285182) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 1080987063388209163) (lf 999913472794427424) (lf 3288473613)) (node (lf 3288719399) (lf 8855392013067104190508) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748119) (lf 1035940072937799756) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 882780298318970888) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 954846692342661144) (lf 7969849220534656024624) (lf 13745439023113)) (node (lf 1126004372998078634) (lf 8634085131775761973300) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 1080992560946430052) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 8781650052977196253192) (lf 3227961) (lf 3227961))) (node (node (lf 4228112407) (lf 8486421093999130017820) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 128657222615126) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 1130494776270176282) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391851) (lf 8560172032700990390284) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 963872580610506763) (lf 8781587010278994346006) (lf 13221666949)) (node (lf 92919941079177) (lf 8634040089182418419752) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396716473473078755344) (lf 8634112159970596012096) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974899) (lf 1130525566756962392) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 6641584554839210524696) (lf 8781532974780047196196) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 8855491092258906521644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603593) (lf 8634112170965712289876) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 6494001586253917896712) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507029) (lf 83571340247064) (lf 8781541996272953114686) (lf 119307280507029)) (node (lf 4362592289) (lf 119859250413626) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018337) (lf 1130511267736879112) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 8559955859918876213260) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 8634112140179386712092) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 16107044964) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960348811304) (lf 138001997414432) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3539315) (lf 7010438369321756573716) (lf 3539315) (lf 3539315)))) (node (node (node (lf 10201669764) (lf 105561572507659) (lf 7453340374375221149722) (lf 10201669764)) (node (lf 58827831877675) (lf 7822230229749414133804) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 117656200593480) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 6051198663690790535176) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108257235091) (lf 7527082313574408159256) (lf 7305766428382346068006) (lf 117108257235091)) (node (lf 12148170915) (lf 864790089333997620) (lf 12148170915) (lf 12148170915)) (node (lf 15101272277) (lf 1080981565830103126) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 7969786148149640167432) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 98966515908636) (lf 8191291225207982391364) (lf 102814874558611)) (node (lf 13624729795) (lf 131954281152576) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 1130512367516958732) (lf 15772475619) (lf 15772475619)) (node (lf 3375445) (lf 7674539165976971395084) (lf 3375445) (lf 3375445))) (node (node (lf 55528357437477) (lf 7822230227550390878248) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758980291) (lf 102261292859450) (lf 13758980291) (lf 13758980291)) (node (lf 1126030764498763978) (lf 1130507971215212582) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 864774695634010123) (lf 7969786154746709934100) (lf 864774695634010123) (lf 864774695634010123))))) (node (node (node (node (lf 548883) (lf 11543085067) (lf 936831191234117654) (lf 548883)) (node (lf 10847144907794660253702) (lf 864783492264230952) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301381) (lf 1035930175722520634) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 1130512369932877872) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112161729912964) (lf 1053959967663112203) (lf 999903577189629984) (lf 112161729912964)) (node (lf 3288703013) (lf 8633941012189639344172) (lf 3288703013) (lf 3288703013)) (node (lf 990910679573102740) (lf 8043744298613848326220) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1720444884563509310) (lf 8559964864919107715080) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256524826167014998022) (lf 963853888912949272) (lf 8560289140584953397286) (lf 10256524826167014998022)) (node (lf 171527303921688) (lf 8043744285419708792884) (lf 171527303921688) (lf 171527303921688)) (node (lf 9224371956382669815962) (lf 1080983765792981082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 8560181037701221892104) (lf 3178801) (lf 3178801))) (node (node (lf 86321998758028) (lf 837755299309240348) (lf 8191327260602071187536) (lf 86321998758028)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 1130494776001740822) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 8191120057635816423436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 13690830859) (lf 7305793441184017317910) (lf 2483134469)) (node (lf 57727112241161) (lf 1080956277062434856) (lf 57727112241161) (lf 57727112241161)) (node (lf 1827015) (lf 8855401031261475225664) (lf 1827015) (lf 1827015)) (node (lf 7584161873) (lf 1130514570432561222) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957257) (lf 8456536075) (lf 1071978764487606304) (lf 5435957257)) (node (lf 4228243499) (lf 963864886713696300) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415255) (lf 8265105231896812109908) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 999873890375434248) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233367) (lf 963853891597418520) (lf 7969930285327948841008) (lf 48930482233367)) (node (lf 1564735) (lf 1080962874132430900) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 1080990362862747750) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391803) (lf 666609712812425228) (lf 3391803) (lf 3391803))) (node (node (lf 35736342732825) (lf 8855392004271011168284) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 14630551642) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 1130511268944838682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162479) (lf 8191246158425383026700) (lf 3162479) (lf 3162479)))) (node (node (node (lf 188423) (lf 1080966172666970123) (lf 765696601867157530) (lf 188423)) (node (lf 128104447402121) (lf 8634058103580927934504) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353741) (lf 112156897542216) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 7822176175558769311768) (lf 7969930278730879074340) (lf 12013756563)) (node (lf 132503030833321) (lf 12080185396) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106505241) (lf 1080980467258097748) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293463) (lf 7674593206973476683784) (lf 3293463) (lf 3293463))) (node (node (lf 118757524684948) (lf 92369446043676) (lf 8781587032269226901566) (lf 118757524684948)) (node (lf 12953567408) (lf 128655343566906) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315872) (lf 1130525561388253192) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408201) (lf 7305586270103599759372) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 1053928083168247836) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 15436071014) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257833) (lf 138004682096672) (lf 15638257833) (lf 15638257833)) (node (lf 3219847) (lf 7305604288900155785236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92369178402948) (lf 8456306699) (lf 8191291202118238208026) (lf 92369178402948)) (node (lf 90068884532267570048622602) (lf 105564659515436) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 123152013983816) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 7674512142180183867400) (lf 2023639) (lf 2023639))) (node (node (lf 99516339658901) (lf 105563317338136) (lf 7305793449980110340134) (lf 99516339658901)) (node (lf 1482805) (lf 8486367063997741006900) (lf 1482805) (lf 1482805)) (node (lf 1008925627905638552) (lf 8855491115348650704982) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293473) (lf 7674701293364533772296) (lf 3293473) (lf 3293473))) (node (node (lf 119859250954395) (lf 8633886960198017777692) (lf 8781623064364780814404) (lf 119859250954395)) (node (lf 15235375299) (lf 14362001480) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 1130534357749841932) (lf 15772442787) (lf 15772442787)) (node (lf 3490133) (lf 747674506507845644) (lf 3490133) (lf 3490133))) (node (node (lf 88255274378863047984037892) (lf 102265856147496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314784459) (lf 8486421110491804434490) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444022773874507946) (lf 1130517866820010022) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 1008889885857349639) (lf 7969876226739257507860) (lf 1008889885857349639) (lf 1008889885857349639))))) (node (node (node (node (lf 1335429) (lf 94566456066059) (lf 7305649325995941199894) (lf 1335429)) (node (lf 126455112851618) (lf 8265006128515753967656) (lf 126455112851618) (lf 126455112851618)) (node (lf 990906280989769924) (lf 8634112156672061128762) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584177088541573166) (lf 1130534360165761072) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 385041) (lf 119853479051275) (lf 972885277557686304) (lf 385041)) (node (lf 95119232770189) (lf 7896125292435443646508) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 8634058123372137234508) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7305604282303086018568) (lf 3227907) (lf 3227907))) (node (node (lf 10256777031044682629126) (lf 1080947480969412632) (lf 7969849217236121141290) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 963869284760207412) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 123153758847072) (lf 14832853149) (lf 14832853149)) (node (lf 3326257) (lf 8560199052099731406856) (lf 3326257) (lf 3326257))) (node (node (lf 120956816359564) (lf 864776897073512476) (lf 8781650092559614853200) (lf 120956816359564)) (node (lf 12027664485213765386246) (lf 126458065109076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805324288199) (lf 1130512368188047382) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375461) (lf 7305766414088694906892) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 819211) (lf 8560172038198548529174) (lf 9463472261)) (node (lf 2751766537) (lf 918826689671823400) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 981890280339488832) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 1130534361642156102) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 6198808653873847435288) (lf 8191102056431446442020) (lf 1204243)) (node (lf 7449600047) (lf 8634085127377715462188) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 8634058127770183745620) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 6493992579054663139336) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 8855419023669752184856) (lf 7674728344649111994430) (lf 48930482233365)) (node (lf 96114251527134608856825886) (lf 8855491096656953032756) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913153249393756520478) (lf 1130485978969063432) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3244351) (lf 6493920523659648335884) (lf 3244351) (lf 3244351))) (node (node (lf 53328528744465) (lf 8486484144393913319452) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933166964745) (lf 14630764634) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 1130525562596212762) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342703) (lf 7969903243938975268876) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926016521) (lf 963875879145439243) (lf 972862187813208090) (lf 40134926016521)) (node (lf 128104984289417) (lf 1053934678895788072) (lf 128104984289417) (lf 128104984289417)) (node (lf 6107603027) (lf 963886874261880904) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 7231754255613330292744) (lf 2056419) (lf 2056419))) (node (node (lf 29139004497941) (lf 94568200896536) (lf 7305676356389798494246) (lf 29139004497941)) (node (lf 1080969475564863656) (lf 119858847760436) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332287234073) (lf 8855419057754612645974) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244315) (lf 8781397851398063046664) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 8633832917002489233436) (lf 7674737355146901635140) (lf 50029725442067)) (node (lf 1597507) (lf 112163071557696) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 1130485979237498892) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244363) (lf 8781325796003048243212) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 7527046293573482151976) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7896071256936496496698) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1130507971080994852) (lf 7449960523) (lf 7449960523)) (node (lf 3408255) (lf 855765297221861396) (lf 3408255) (lf 3408255)))) (node (node (node (lf 614411) (lf 1008918473160097803) (lf 1044925280483049504) (lf 614411)) (node (lf 129205167038635) (lf 117659287601196) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522401300) (lf 126450683117640) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2015464) (lf 5682272789415183171592) (lf 2015464) (lf 2015464))) (node (node (lf 117110136316053) (lf 117657945423896) (lf 8560172046994641551398) (lf 117110136316053)) (node (lf 1387137825643986964) (lf 954862082686779444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 8634085152666482901082) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309861) (lf 8781505937789120135176) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236565) (lf 10469572636) (lf 8560199086184591867974) (lf 18143888236565)) (node (lf 55530505183301) (lf 15704342600) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134550210374361710628) (lf 1130494775867523092) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424599) (lf 936825693675978764) (lf 3424599) (lf 3424599))) (node (node (lf 99517413531813) (lf 116559507521576) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053962173263995074) (lf 8634031091878768312378) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 876589) (lf 1130534359494672422) (lf 876589) (lf 876589)) (node (lf 810733698323546123) (lf 7969885233938512265236) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1597603) (lf 954862082686615563) (lf 7674593214670058078230) (lf 1597603)) (node (lf 26940786663461) (lf 864783495888109608) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989720716) (lf 1053944575842664506) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175194347) (lf 1130517868430622782) (lf 16175194347) (lf 16175194347))) (node (node (lf 385055) (lf 1080983764853276683) (lf 972886377069330464) (lf 385055)) (node (lf 96768634470540) (lf 8855355984270085161004) (lf 96768634470540) (lf 96768634470540)) (node (lf 103367511432038939215151126) (lf 1053954470105088076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 8191047997842755108872) (lf 3350935) (lf 3350935))) (node (node (lf 14362542231) (lf 7896161310237346398232) (lf 8560181056392919564330) (lf 14362542231)) (node (lf 1414162721943142426) (lf 8634058110177997701172) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 1080987064327864416) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 8781587002582412951560) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 85768618442780) (lf 6375612447) (lf 6375612447)) (node (lf 14430036163) (lf 119861129461846) (lf 14430036163) (lf 14430036163)) (node (lf 127008828350631) (lf 1130531059885998102) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424615) (lf 7305793435686459179020) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 1032203) (lf 8781541974282720559126) (lf 10000375941)) (node (lf 7046832169) (lf 8486457129393218813992) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192777) (lf 1035933474257403968) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124957360) (lf 1130534361910591562) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 82814444134824463330082835) (lf 702645109585575960) (lf 7305793448880598712356) (lf 82814444134824463330082835)) (node (lf 62126769446957) (lf 1080958476085919788) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 1035944469373681748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 7969732104954111623176) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233353) (lf 1008889887871205400) (lf 7674737351848366751806) (lf 48930482233353)) (node (lf 1573055) (lf 12482838586) (lf 1573055) (lf 1573055)) (node (lf 123710025195735) (lf 1130494775062216712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 7453151215494289850380) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820312) (lf 1035913683048103964) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 44535120437257) (lf 131956428636256) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 137999849668640) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391859) (lf 8191291194421656813580) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605864921497911300) (lf 1053947873035026439) (lf 8191120065332397817882) (lf 79791760605864921497911300)) (node (lf 1044931881915957384) (lf 1035920281728499752) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14295916739) (lf 981902372551442504) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 8559919828922833928200) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 774702705502683160) (lf 7969786164642314584102) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 128654940913716) (lf 1466419) (lf 1466419)) (node (lf 119311441764505) (lf 8634085150467459645526) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391773) (lf 7674611221371986198536) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 7895981168451274506268) (lf 8781541999571487998020) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 123158187999296) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844560) (lf 1130494775330652172) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211601) (lf 7010456379322219577356) (lf 3211601) (lf 3211601))) (node (node (lf 15235113123) (lf 8486276985408123666472) (lf 15235113123) (lf 15235113123)) (node (lf 12175256454401242972170) (lf 8633941019886220738618) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 13355938164155175485482) (lf 1130525563267301412) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539327) (lf 1044916484389994516) (lf 3539327) (lf 3539327)))) (node (node (node (lf 81000833945388945089052676) (lf 112158642372619) (lf 855777391849848864) (lf 81000833945388945089052676)) (node (lf 128655344107691) (lf 126455380754476) (lf 128655344107691) (lf 128655344107691)) (node (lf 121510599237829) (lf 1053968763756265544) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056427) (lf 6493929528659879837704) (lf 2056427) (lf 2056427))) (node (node (lf 6641530511650192507012) (lf 126454038577176) (lf 8191246172719034187814) (lf 6641530511650192507012)) (node (lf 99517749035156) (lf 918833286741590068) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610379350171) (lf 1053962166686482522) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 7969876220142187741192) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635348) (lf 123155772080156) (lf 8191327255104513048646) (lf 1279039888305635348)) (node (lf 117111747289283) (lf 117661435084876) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 1130512368053829652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 7674593209172499939340) (lf 3359067) (lf 3359067))) (node (node (lf 810742502202319010) (lf 11275108392) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388921869) (lf 963872583295090746) (lf 44535388921869) (lf 44535388921869)) (node (lf 827469) (lf 1130512369530224682) (lf 827469) (lf 827469)) (node (lf 954848888546885643) (lf 8191291198819703324692) (lf 954848888546885643) (lf 954848888546885643)))))))
set_option maxRecDepth 524288 in
private def p34555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c5a74265868a2f7a089c6690a5a1a3a06fd241262a36b490e93151b5a48f46ca804f050a081c6fd8265262e379c91d87010f161b3c17180df0e6a1cfc3ef80b7018635f4094810f022606a4334868ea62f19fc98b8e0d069e2d941a58dc4a62f196c33f82451bae0bec56f81eb1789037e06f9315865e0b8c19886c48d8f093433b46c58cfe0d445b246c384a619da171c67f17a5037e18d831d05c60b8413286c5248236b46a2923d1b2a4c546b293111afa3714092923d1b2a37140cd93111afa013c08786c70d9a1f343d986c30dfe037c91d80331bce091c6eb531585160a246eb82511c191b169208dad1b8a48f46ca80ab02564c4c026805b0d461a943e687cf0df21b1491d8de701be359414582891bae091470640df8d021a0c9888d7d01be05d40b753118d021a0c98853138d021a0c01280271aca35f4988c0c3030e05c2987c12b024e35ca986cda90bba36ca985c2251bd94c261128da6a60f46c469c530585724882981c35d00254c0601c806aa5ff030c90e4d71a5fe35c46aa81771ab135c60be81791ae14bfe6b98da302f6356a6bacd75024a3632941c67f0c46189494152fd9b8206640cd8da9247a3642943d28700a24bc635d80a08e0b1f3438252e1a5e24b846b051d98076476297dce01085237fa97cc1cd0b06084297bc7c90df94bd66c88d791a824bce093810ea5e30a341448dd2a5df1bac353c7c90d4d4bb66a584291a914b76028822725b94bae2ee8deca5d3013c050928d022d4b9e05a80a0a5cb1f543964e358afa160c71a4ceb893633aa971c0b1015a34ea388c7070e220b12970c2871ab94b7e33f8bd317a218345e552dd804e016a96dcded0b0638ba96cc7cf0d614b5e91882c4a5ab369c6d98583085236c2923ce31085e39023cbc64d248e1e5a969c04101154b4692b92c2a59f1f3c383528ba5161bf2966c05125594b2e3048d08a5931ad43e686aea58f010c04752c5814e0a3416252c3806e022a4b6c96312da07ac4df52c18d0619fc60d8609182d4afe34186811a0e30640ac89c8a4af1a1492b87438d0a00dc01c81948d27009434e805f04161a8c00886930e860e62940c74d0d3f028434f86be8d3b1be438086930d3a1a8c3a59280a57b1ae4050527da4fa0aac341868124fe36a46ff8e031a8218b46838c1902b61a6605086b50d721a4c34c86a30e8e4a06940805ea5770d6495cc0a107321ae495bc7c90e8d4ad614b827ea5671c043c5874aa56301440298deaa55f071c14152ad839a082a955c0b31b854aa60558dc2a54f048c03352a586ba126c1ce52a380360a0a950ce110852383a94fc4291c654a7602d8001021d4a6e01d91b4a50b02d49425283a506028294cc6b10e231f3c3885297a51a0282944d28901414a563e486caa52719fc6268c4b0c223122948c0b1069648ca947c34b1b994a36365928b8f921ae2944c6bb250f472c0875285814218b4941c6bd058e1c5634e8714a50300141cc527f80e601d46d4527d816a02b46a6527b8f9a1b1a93cc05b014248de91b86a28db31ecc36c52778d0619fc93ac1d705050b0e8e882c2a4e70b340345271843a0852925d24b0df149be0d0810ea4db091c034526b8f9a1be2910c683244149a63e786d4a4cf0a8c932c1d1050549861fc84290816101c71b8e2d1c8a0d641d392610856392a931c7cd0e85498602981a501421ad435c86930d321d743a384430a520e5a92fc683067a0d0c92ec1bb24b7028492cd2370dcd495e0c8814500cd495601b8068a4a71a0c340816ea4a30824927c6cd0f661bfa926c10f00b61b1c925c7cd0d45492637487cf0d89491e3ea87bca48b1a7438047a78fa21e9a921c0b3037549063418340a47f1c04050869d0d7948f634186812471081e341867f04fd07fe0ff8017040d48ee0e68208a47303240b952378f9a1ad291ac0b524670b0c918c70f245f1a4c35a80a0a45b094c1aa522b82ea05dc0bc8d871ade48a601f808aa44f38dc2148e3ea44b073c10a52238c9e19da3dcc48302091a8635087b8a4430d5419e521f807a01a290ec6830d0205ca90dc51f090d486626e8678a42f07640ed8662a42b173c33b52138362153a908c15902fd1c6e3e8871aa41f174416a520d8cd60e4c24e520ba3fe153a904c76b08e5481e33784e50cf14816077920385ca0bf2900c54d23ff1da43e8878ea3fb116c26f852101e212228fdc2e523f303dc17e51f788ae11ca3e0c7c10c9947d6370876b8f961daa3bfc77f0faa1b728f9c5cb23e319b433b51ef8f0a1e5439951ed8ece47ae3ea877e8ceb172c33a51e9893a479e3b387738faa1dca38ec7cb0e39479626391e388aa11c28f0cfa5051a44aa8efc32d23bb074413e51db84a201928ecc25500d5475e8eb909f076242928ebc3c7076a42728ead1d51e320ec478551d5a39e3c741da8f08a3a703fc00d8202a3a31be43e6870e865b1a0c19651cf878e0ebc78751cd8e92472e3d986cca3930b9417d41d383a6075433151c78856353a8e2c66f0a81470e28d841aa38319b433d51bf818204028dec51b083d46ee2e991b98cda19e28dbc25100d146d612a8068a36703940fa8020a363352c2798d4ea35f148c34351ad83ae09ea8d5c51b0d0d46a62d191a28fa71f543e951a781a205b28d2c45f08c200828d1c1d704354686294919f88b213d28cec393079d) (ReplayFast.packedGroup 6 0x30362a48c0ca78b4f1413553c789e638e4057815d1c7e0694039804d0d0610d41c793df1c020ac405086bb0f661ce49e384f31c7e0c5c0d282b10d120ce29efc15d09e638fc0d28073009a19fc3419277050637b40e381d1056a376c05082230d721f2437e820882bb10b4213815ca6ff02b49bf53bf809a0d749df53dd809a4efe1d9839882bb4efc71d8e4102ba4f6e9208e2282bb4efc2188e3307660d74057815d00e6013433f81a32776381c15780a10d6a1adc35c87cd0f9e1f243ae87070e8e0e642bc86230c4a11141fc83db07f60ffc1378e2b1ada4b1e14292c6a777013433f868324ee0a0c6f981d105664eec6ef53b9a77202829e9c75d08894f36113923ea78b17dc13853bfa77e13cc21693c4a77f109c21693bf055e4f4c27981a502ba01cc02693a91c7202f405780a10d6a1adc35c87cd0f9e1f24351875d0daa1c1c3a3815f1c7202bc2188e2f07664e249e6826aa7a7109c9e953d99ad20a7c9ebc289150d4f4e0ae93bf055e10b49e953d5815e01341d984490a520e6a9e9c07309e638e405781a5009a028435c87c90e8e1adc3e787070daa1ad43e6875d0d4610c471783b3271209ac9e6815f016e003c000839700ba4f4624893cf8246046a9c4c04d038e004400181cd0732017c9c48deca79b05d43428285279a022c0488043082d4f3671c86850d06106c6b4807b17e614ac22153c182ea05dc0bc8d81245235a29dfc4f3034a01cc2169303a77a4f020aec15b02ba4efc341930327954efe21693bf09e64f129e5c3411c454c0e039867f0d060c5c7039277085a0a0c6f98e3b038e07441598ddf00524c0c9e4c4271c814c0e02680af01421adc3e784310d2a4c0c71953c786824e8a9e2c68327870d0470e53bf89e64efc21693c1886238ba9dfc31702b6109c2798073085a4ef6026867f0d0637247008e39015649dc14183b31bda07441598ddb27770284111802927731ae4353805ea76f392c24d8da0a76b1964327838f09821a046fd8d911c0e382c24d868919b14ece2108e4097ff1a0c5ff53b1884239129d7ce071c0613cc2108e00a75b1a242eb8d0c8d7f1afc05053ab862e4e0e2ee938127054ea66ce84f31b314e9e72584f3244d4e963e48696a73f4d3c9cf53a39c36388c21484f31c394e8697d84f31c0d4e7e6fd82b11c4d4c8693f86810d064e7c6058165017a4c829cfd341062e36447038689093614f29cec24d0c794e6e6e081771af14e661d9812700b94e5e1fc8442a72b049c0885393809a04ac088539180be15e410e8218a70f013400b8023270d4e3e132930d1b754e366b48d6f09e64e2e2ee83e4a69f0abc9a75389843a4d2a9c3c05f043a085a9c2c2af1b814e0e137860307c14e061578317001e00440b283dd04e12ffe24d868917fd4dfe12083b90d33013434c537d89364ba2995c12b26552a1e1a48317150d4dee9a882a91bf54de605092d70d6a1f34387934d1bf60a1c6eb537781421ad43e6870f06960b229bad27f1b52073491f537382f215244aa5371a6e20ad415b8de6a6e337dc1598e26a53f4a7c71d536f869230da9b6c6811bf6380434484f31a114da62ee9368a6d71774603523fa47e082a9b4c26d0c060f8a9b3c22b04154d96098924c8f7f1f443df864ca6c70cc44f75361839a0c5c142826aa6bf18ec16e535d8d022d729adc04d044600a402d5359862e0cd29abc4910a8615029aace0b266a3782991d3231b554d4e342864f0cb201d403b8dc11c024bec2148421093613042ad8e030a9222329a8c2af054a38329a7c2b71c154d361a482c8a69715e410b529d8a921122926c04d253a1e2c3808209001a000c926529d809a1aac367929ca5174a2c10753498d021a0c5db8331168d4966050925903854d1e14282d48d871b0c5ef470b8f161c2a9a2c6370c45499633f86831baa49946fc5341a68236ea99ac1d126694d0e254811aa6830c5c705533f8406074414f474d8e7a1d3299ec67f0d060a5413f533ba592028299cc7cf0d6e028299bcdf9062e383299ac67f0d060a4c1405333a5de06ea2d6c6570c9e16b2998c04d014601f402e932f8d4e1aca996c4590a5213da397c7d70fa21cba995c04d0156066c0dd810f26534a543755327807201a2992c02500523564991cda505320b52969c29925a51a7e34f87648d371e2c34d53219b3a1a246d0531f876648de050923700b94c7600a8037032e05c2132c2650d862a3c362c32f06a1099692082650d894c6e9208350a63313dc3eb87818fa21e02132c2650d060d0c19d86810c9e19fc1848bd31766240433c84e509da2e9c2a085331c454c5e35e80a0a62b36b491e8d948ed31dec3ca87dc8e5b1f443b442658cfe280c06fc0df05c61cb4132923d262a36546e2819b009e3834340868302e6006c98b8dfb054a01d494853178cfe1a0c1415315a62a1b0e1a1867f0d061b0c5a75315869e2a3e33f868326292a2e33f868315162b241988a8ea62b1b0c5ef426585c61cb41a782e31b561cb46d6867f0d06099439686c31b591f7e028867f0d0648ec10492af1b511cb691082e3a4820b8a361c67f17a60cc45b242e386a219fc5b282e30cfe1b0c1988bd28d87193c17186c30d0219fc5d9865b0c9e0bec6eb8adf05ea0bc4182831b12021cb433c84eb0faa130c5cc876723ed16b62d484310b59037e06f82e38cfe)) (q (ReplayFast.packedGroup 6 0x4f742bc857b24c239229b9c2b10d0219fc1ab801107ee09c41fc93f30c12111295fce4b056238cc02692f91be534b6091811e981b020c19c80731c0e34b49208e2303463032696cd2d0671189e21486271c6530362148e332776189e21083b31c810ce604183390156373230bcdf31c96195c327867f0d0638cc20fc5b107b3160c60b4339810638ec34193cb02ba020c7258073009a068c15b80a10d6e1f3c36a87070eaa0ce493b93ab1c0d0ce60ae80831c9601cc0d1804d056e028435b87cf0e0e37cc19c8e070bba0c5c0e682708673020c6f9815d1c9601cc0d1804d056e028419c8e15044e189c147c2b70cfe1a0c96b8285050207441478dde86731adc3e786950d6a1f34357808300e6013433f8683267a09fc1418d6d050a071c0128337a7de01f41ec815782ae004a041d3c727ee020a0e0c41f0c5a306c30b408382ba01cc0d28083278e0ce419b8e270562013405086b90f921d1c35a87cd0eba1b9c341842103824fb4210867f08521a1434193ff183e303460dc04d0d0219fc1d9861b0c0e306a30dc3b3009a1a0433f93968383108403981a50562013405086b50f9a1b9c34181590382387c19e937306864fea0e0c04d01421ad43e686e708524afc02680a10d6a1f34373875d0d721f243a381c10d0219fc1d9861b17d6306e22484450a520fe41cb835707ed2fae33f8a0d8c0e321a30dc04d01421ad43e686e70eba1ae43e4874703821af43c587b50c35070621086830a564ffc70f833d26e60d0c0e04337834a01cc18b8429066e02b405793b108421a247098beb015e10842148e31015a384c34185790af6390c1268217141a073c11b8ddc97d7195c32786831836169c1268a0d00ae2faa19bc2af009a028435a86b90d761f343e487b30eba1d1c39c939d27aa1a2419b93df08420d1470953df8cfe1a0c60f86810852013421b86411842181c3168e0f07664e5e9ee839b06ae14a49cb83f6a7ab0abc02680a10d761ecc39c86b90f921d1c35a87cd0eba10a471b8e172762107c9ef539d809a028435e878b0f6a1aec3d987390cfe10a4341842127aa1a2460f833706864f9c2bc860704324e7461053e78c3218949f353d58842013405086bb0f661ce435c87c90e8e1ad43e6875d0d4610a471b8e45083e0ecc19b834327aa15e410d8219039e08746f0802900bd4f561d9804d01421ae43e487470d6a1f343ae93d50d324fe6312821d05b90ce69e3833927ef02ac05793738842372a19cc15d00e6069404183391c4e0ac402680a10d721f243a386b50f9a1d74373864f0cfe4f1c21486570b621a14341842127ee4ffc9fc8c1b183e181c9b98c0d9b8e156c60653f980e60694158804d01421ad43e686e702b24fe49fe53ff88521a0c295841f1c360cf41a18dc7027a070a9fcc6b50f9a1b9c9fc92bfa57e15246e353fd8d06379c19e83431b7e4fee09e81baa7f31af43c587b50562160c30d53f78d064fb61a08e1ea57f1a0c70d833d068607046e3433982ba193c9e384290cae16c404181a500e61a0c18b82af257e1a2460d8421067202bc9fc43398d12013405086bb0f661ce419c53738b060ecc94e8dbea57f4afc05793b0a57f0abc02680a10d6a1ae435d87cd0f921ecc3ae87470e7210a471b83392762107e02683b30d0219fc299852b072e110c1ab83f907ed020e3418083083e272e93b83411bf5107e4e5815d0106389c9e381550d0a19fc3418d2d04fe0a0c0e88421083e4dc415582b5067a37946e88def059a4cf46af855b032636fc11b9372883f1a0433f86830506007c1fb83f90842074413f82850c9e10a432b85b1034a01cc02680a10d6a1f34357875d27de4fb4205933d0112190420f852b27ee4afc22393f99bde160c71853f78cfe182430692c102b2271a713d2411c4d272e04192411bf5107e342867f0d06107c32080891396056460f8c1b0c0e30824e5c67f13954fd60268df71c6e385c716822700560eb402f4083a78e0574696808324ee4e8421093f0a7e71a0c5f553f1a4ee380c1d98073034a01349a780a10d7a1e2c3da86b50f9a1d7470586890cfe186c2bc857b1c1249843208df90c5a34c49f5c5f50889498612682188c374fac30d4d2d815a028c05793af0842384c99e8d6a8107057419793710c9e19fc34093c70852195c2d881a500e6013434180a10d6a1f3435792610d1234b413f8283050a007c0e883f708420fe40418159183e306c3038c210c824cf49f693ef804a0202041c3f9050a013405086b50f9a1abc32786570b6219fc04193ed267a022432089cb93a2273c30389caa7db35ac6af8d671aba0ecc2c182230d3134b6344815d00e606941979371009a028435e878b0f6a193c33f93c70852195c2d893a11bc6160c69693eb8be21862930c0730d0219fc3418e0b04fe0a0c142801f03a20fdc6f083f924c200a40408d6ea7bf0d1419b53c782ba13cc71f93df1c020ac40d28073009a4f1c05080ab1b914f1e0ae84f327be38049e3868327864fa635e878b0f6a1aec3d987391c7e0ac40d283170d120cdc1a193e9068a38429f4c42327ca38bc71f93e70c4a18ec30c857b1c794f9e33f8683183e195c32782dd1842093430385a718354f9671f86570c9e1a0c9f253df89e64f7c05680a31c224cf46b453e58b624b6c60d53e39c7e0c5c34493e19c721a14341855b1b92) (ReplayFast.packedGroup 6 0xce46f98de31b7e4cf42a4841b1abe0ffc6494c21885a0ecc041804d0cfe1adc35c87cf0f921b543a38157072e4f7424885790c4618dc6068c19983215fc6f9849b1b1d3066724849b1b3d303609081a300e619fc341801b016e0304141816502c20c5c9cd41578346020c039800f06ba059418b83388107020c0ab80ab015e10946e54bf381424a340884bf18d0606641a08dc494c7136c1c24a5d94ba29843088a6282af1a0c6068083085e055c1a08e1a82af1a0c6068083084a055c9f64bef87fa11125f5c6b90f921d1c35a87cd0eba0ecc026868106ba4efc1cb8583092237942a0862d2705055e606808308561a0c9e18beb181a020c2198e2702ae0ecc5f74beb810610ac6068683278601cc60680830866389c0ab82b1009a056c05086b90f921d1c35a87cd0eba0ecc340835d277e0e5c24885410a8611243068bea97df19fc34185dd17d1055e606815717de49dc9108dfa97df020c219842502ae19041d98c0d1c4e10ac21781550cae193c33f86830b621ac413f8285066e056c4e58583184237924e5c6832582306219bc9cb00e6013419b8e111bda089c31692d693970aac15a8de48d63013402a8df91bc6089c2c1927c82af303434189cb181a020c2198e27085610bc2128073009a195c32785b10d622fc45f78157267a378c15a939d25fa4a020abc1570332356a5f7c68500f20ffc20d8bee97e319fc3418e0125b6387413f92c1067a0b4460c4bef8cfe1a0c5f88bf30c222fba358cc0d010610cc7138073009a056c0ac93970d62055c99e8dfb1bc60ad46e0813d24bd055e60680830866389c2158d6102ae357a9cbcc0d010610cc713842b1c0237b40abc2b502ad1ac6012835d07fe01fc35986b10f921f3c3a3875f1aed30360418c0d015e4e5c9e553cd8bba2d3a9e5c425085e38c29cbc08308564e5a20fce391c8a177420f53c79b824cf46ad53c19ad64cf470153bd9c164cf46b75397981a02bc05180ad010619fc34184250866374471c8e131ad64cf470183170bba107c5f480ad015e384c33f868300ae0ee4505824d1c8537c636a87070eaa37c220fc38f0cae193c33f8683083e37ba606c083085630329c4c5f704d537a61a48bde981b303415781a3010601cc02680a10d6e1f3c36a87070eaa37a49c48df1085e38ba9c4cde926ae020a0aec1a300e605729abc42f086638da6f4cc0d055e01cc0d1804d01421adc3e786d50e0e1d546f48df126ae1ae43e487470d6a1f343ae86a3062e020c2128e3907664e24138826b050a4e5c708862d27d54e5e03981a3009a028435c87c90e8e1adc3e786d5272e4f742bc857b0432093471e539780e6003c0af93c11b914e0e2a18448a6af37a41c78c0d055e01cc0d1804d01421adc3e787550e0e1b546f88ded25b60734115923e9be30c5c15781a300e64e0a6f4c0831bd237c460682af00e6068c02680a10d721f243a386b70f9e1c1c36a86b50f9a1d74351831701064e046e883b3277e35dc2bc83f907b60ffc9c3826f050a10cc0478d6e9bd3020c6f48df1886638fa6f4cc0d055e01cc0d1804d01421ae43e487470d6e1f3c38386d50d6a1f343ae831701064e046e88d7707b609c40e684331bed374621284331c8935de026868107660e5c9ab8442981b020c2159397056e068c0418073009a028435a86b90f9a1f243ae8747181a49dc70093ab1abb49dc026868106ba10946ae8e031bf218b41d9844926ae0e5a6aed277084a380c9df85790af649847044c0da72e0adc0d180832762055c6068083034601cc6ae842f1bd5357615b804d014219fc341827f05060a140e381d1085e1ad43e6870f0de60adc7078dd9044e00a40f785f90589303615b80730346013405086b90f921bf433f8683071e0cdc6f692db181a384219bc073009a02841ae83371bca1ee635b87cf0d2a1ad43e686f30d4601cc026867f0d0609fc1418285002e006c0e381d11ba200a4119801300b607b402f80bb02460bbc1db83ad1aee37c43dc8de8866f013405086b90f921d1c33f86830b064efc21282831c26071c9e6415780e6013405080830cfe1a0c99a933d04fe0a0c14281c702ae10bc71786b70f9e1a5435a87cd0d5e01cc0268dd91ace00a419b415780e6013405086b70f9e1a5435a87cd0d5e357401493b31bda357c1ae8156a76701342c18223247d357635b87cf0d2a1ad43e686af00e601346ed8d5d06ba00940abc15700f94ec615b80730346013405086b90f921d1c7008de3273a4eae2178dfea73b160c9df84251c054e5e04184331c1649dc6fb832f26e2068c039804d01421ad43e686a326e6385c11392b5085e38da95ad2b50766109472252b5809a19fc341805f004a00a46b792b51bc14dce35c87c90dfa382c93b8df7065e4dc402693550446072410452bf85520acc6f24e2b809a19fc3418deb1bfe383c606c283044e071c1054339884e4ef20aec0bd25d1020e0ae8083067230349ed86279c5601cc0d183170c4d38ae05793b28c4f392c1588627085238cc02680a10d721f2437e92bf26e6385471593b3184319fc34184370c5a19046108611183938ae02680a10d721f243a386b70f9e1c1c34c8399043a08cc00883591bbe09ac71581cf00920a1410053738852189c7258e330562013405086b50f9a1ae43e487470dfa4afc35b87cf0e0e1d742108e4126e6))) (q (q (ReplayFast.packedGroup 6 0x365424d8cd50736184466c528b8766020c34086831b3e10dc9f8815c94a3057493b80830d0219fc3418433085a10c47248a5124fb386c6ff92c11c5d39260d181a51c452946219815d24ee01cc0268a51014249f4039804d14a20284219815d24ee020c9458269886e1a142a4855b04d129461d9842d0866057493b808300e6013433f86b50d6e055c3e687cf0af21a8c3ae86d50c464e1c3128637088a11245288e231c0e392418b824302ca000402f4a5187f219fc21681570af2188c31b86b90f921d1c1d98083009a1a0495792fd1c3a38941ae83ff04860e5c6b2852d14a14bf604186810d06308418b852d18154abe1fc867f085a055c2bc86230c6e0ecc21b808300e61a046fd93031c1230841ff82430a5a3584528ca51059e023a945d3851b8949f671182af1c0d09a6340867f0d06300467d8cf704d20ccc6fd41578d721f243a386b70f9e1b549df93dd02ae38720aec68306820572619d28b01411bce156923a82bb05743798e1f186637662128e22986706940ae86f31c3e379c0418073009a1a0432b864f0cfe108421184271c3a386c2d893711c4e0d742c180a11a0a342435c86090f92341c3a3863b07320ee471246f382ba1bcc04186810cae193c33f8683084a10bc219842b1ba24f2c6f78e390b62160c6828c051a1217741988609276230cc68382d104fd1bce0d1815d010601cc02686810cfe1a0c93e937101421ad43e686af0d461bcc9578dd9084639046f78e450d12302c18b8e0327824cd4141827f004a377400b801b038e0a14111935b03da01f409182ef01ae05d407f8d82a55f068c039804d01421aec3d9878901061a0432b864f071e16c49578df31bee1a249c18d09072631b2957c1a300e6013405086b90f921bf404186810cfe1a0c97e8583180a342418b86891c0e4abc10852fd834601cc02680a101061a0433f86831c9639149b9842127d24b0618b85db180d49f60d1815d010601cc026842d084e10c471c8e411bde38c41ae82b301421adc35c87cf0f921b543a38c99254a0e746cd8e478922303264cc67f0af215fc31186371c85057664c8de702ba020c039842f086610ac70d8e271c3a160c1ae93bf0a7238a63a28d778f9e1d5264cc1a302ba020c039804d085e10cc215937101421ad435b86b90f9a1f3c3e4875d0eaa1d1c64c8deb1bda37dc1ae927d1aed326603981a3009a028435b87cf0eaa1c1c35a87cd0d5e10ac21780830cfe1a0c64c83b326ae38bc71483e307be177400292fc993301cc0d1804d01421adc3e787550e0e1b5435a87cd0d46193c2198657085e16c42158083193238bc71492c107bd326603981a3009a028435c87c90e8e1adc3e786d50d6a1f3435180830d021a0c64c831702ca301405b800f000202f42c1839700ba4f446d04c9980e6068c02680a10d721f243a393732762160c99a8699277e088c6ed4161809a028435a87cd0d46017c001923e82bb05840418073009a05747118e1b034a10a42188e1d26e2389c05086b50d6e1f343e786af0e0e1d5429c8005002232649b48dfa993319fc341933d04fe359414283ff010114e69c583df1bf60ffc99e8d6482bb05840418073009a1a0434181a326424dc405086b70d761f3c3d987550f123764214939726c238b40ae8539062e4e2c60586891c7514e621b86850d02391c344853908720f7c64c92fb267a106a723ce3b1c0e0f7c99e83ff1ad905760b0804d01064c8403981a326e202847168dd90d6e1f3c36a86bb0f661e24214939726c20f2435c87c90dfa0d5c008815d09220e942bc936682bb068c0ae93831b3a391c2568c0c9c5b1adc3e787070daa068c039922726e64e0471653978d0219fc6f98ded275a37da9b0c68108521adc3e7875501064d8471693970d1231b29cbc1a3010601cc9cb4e2d8d6e1f3c3aa86d50346020c039922726e60f7c18b83f907f60ffc0b18e2d1ade05d49cdc04301194e5e9dd8e3b2716381a9c1c6890a794d8635a87cd0d460134002822b00bd376604186810cae193c33f86831c6637ac71b85b10d12302c6868d09062e181c6ff8d0f266a09fc1678dd904462942990c1a300e619fc341842d086238bc6f582b301421ad435b87cd0f9e1abc36a87070eaa38a41ef800527024bf66ff933d04fe359c14280809c530acc03983f907f60ffc7148d67267a010c6ff9361011d4b060d18073009a00149c0805f1bfe088c99a8dd8a4fb4e2c1ff925f9bc64cf46af4d9f862e2f92649c6891a1105861d9838f010601cc02686810cae193c33f81611c46379c0d28c931c4e4dc42d885830142342468286b50d7218243e687c90eba1d1c224852d0735324e0418073009a19fc2168e1d06ba324c9df85790afe188c31b8e2499271d143a387cf0f921d5435c83df01420ffc15683399aca4cf46fd416187660e3c21b8073009a068c19c9371086a028435b87cf0daa05842488c9301063032649c0730346013405086bb0f661e2435b87cf0daa020c0aa867f0d064c849db93bb266a0a0c24d8d8d038e4ecc6c741618d721f243a386b70f9e1b5435a87cd0eba1a8c0d183b3010601cc02686810cfe0e5c1cd8357000a003c1fb805d02ca05841fc831708864dcc0d885831b7d308602686b70d721f3c3e486d50e8e055c1cb4339885a068c21b808300e6013434286810ab6308405082af0566) (ReplayFast.packedGroup 6 0x4dc4039804d0d060cdc7138de71c3a18b41138d0b25ae177414292cb84fe37ea19bc08302ae38ac21b815d0c82367c217867f0d060cdc13f8285258e37dc9328df2a58f01cc0268083044e4d24919433780e6013405086b70f9e1d5438386d5086e0574715864102ae020c0aa86810d064c0c93292271c164d049c0833724fb302421d83dea4cb1a0431686891a1d367e32b864f1c6e16c46cf4bf1886e0574715864102ae020c7068e0f1c2e2fc40ae92771bca098c15b81a3010601cc02686810cfe1a0c217828324ca38540e382230d1248fc68686071a1d38ae341834102ae020c340867f0d0638ac93b842d086249f2715c157258e05740418073009a19fc21984311c9237ac70d82b3044e028435a86b90f9a1f2438786fd1c5615e4311862526920b22715cdeb009a4ab471552c782ba10c470752b5a59634126cfc62d081535761c7864f0cae16c43408e0d1bca385c70a89cb8d12160c684433781061a043418be482af10dc0ae80830d0219fc19b927702ae48843208bf11396068c7248e271bf610ac3168c219c3a177468549cb8106057419b927702ae488421b864117e24e7c1d98073009a1a0433f80a10d6a1adc35c87cd0f9e1f2435186d50e0e1d1c4e58c0d062e389c31685d91a1530360418073009a1a04341816518120004006805f057a09aa5f8c6810cfe1a0c99b8e17180e302c5f5c6091811272e21b86410d0219fc6fd8df91c1618b46878d0b0d12184470393bf085638020abc68308662fc4341834102ad0ff670a849b1b25055e2168433066e0ecc0ae808300e6013433f83fd26a2028435a86b702ae1f343e785790d461d7436a8623270e1894224844507f2272c71d8e2307fe0c5c6b6816302ea02324e5c6b90f921d1c1d98083009a1a0497e8e1d06ba30341cb43fd885a10cc19b9277076605740418073009a1a0433f8dfb1c0e37e41548c20866f0e3c21b815d0106195c32783fd0c8216c419b81a31c4e102c31692411c19102e340867f1a1e342c3088d06866f0574910815d07fa102c19b826300e60134050838f0c9e195c2d884370c820ecc0418d9f256a35746f98de71bee10ac18b8beb25b6272a95ac38f0c9e195c2d886810d06379499b8e170b0630126cfc26302ba102c04186b11aba379c9b48df69abb01cc02680a10d6e1f3c36a86b50f9a1a8c0418155044e058402f85830002389c9a081648d6338349b48e16881749049b8433782ba19fc3418155086e0ecc1fe86b104fe0a0c0e882a3050a007c1c78073009a028435a87cd0d461d746ae840b086a0cdc6fb82272569102e1d9838f0d0219fc1fb83f90816111431693f48d630e3c32786570b6219043588e0a9abb37949328e1703924eca1fec68308660ff45f8c3411c910ff6341834108660ecc04180730d021a0c1fe8e232776367a1fec42d07660574039804d0cfe1a0c5f883fd050607446ae8de71c1a375c153822700524ee26aec3b302ba020c039804d0d0219fc95f8c2181421ad40ab8c210f9a15e43ae86230c4a1124606c52d18d92fc621683b302ba01cc026867f26a2028435a81570f9a15e43ae86230c4a112422292fd07f2379c70e8e0d07fe0fec11392d71aca4b1c70c43fd885a05740418073009a37e46fd82a901421adc61087cf0922126c36a8c0d1b2105765f88683068235741fe815d24ee020c960d3cb25824d849b3936b26d24c0a9b5ce1f0846386a9b4c6810d060c5c3448c0aa6cf4b0472284231c6d4d8670184231bfd4b0621384311c61357634183411ab937660508d770d6d35761fe815d24ee01cc02692c126424e7c0508d5d1bb2387a6aec6b70f9e1d541fe932102ba49dc04180731aba189c212842b1ba2335471c532188664f22960c3fd02ba49dc0418073009a4b049cf80a10d6e1f3c3aa93211bf64ca670f8e270842335470e532180e6013405086b70f9e1c1c36a80830d0219fc3419321062e301c0b2800d27114c861fe815d24ee020c340867f26e6380c34484211a1a175c70052c18d0219fc341842d084e38e470f92c11c054c0e340867f0d0638cc7038e4b08520c5c9b58e3a8c4f020c0398e4b1c0e189c66a8e3a9b3f367c70343fd8d060d041fe4e2da652070a66ac35d271529466868cf70a5a335229cc6810d06302c600852d17f10ff629c83fd034639242178e1a87fb14e40ae927714a24e7c0418073009a028435b87cf0eaa38b46fd8e1b1c4e10a470e85dd07fa0f8a716c15d24ee29449cf8073009a028429c843701061a0433f86831c5a4a2c9578317180e302c2ee86090c223024602863d0b3638cc2158e2ea55f4eac703528ba4ee1a0433f86830d12302c68683170bae4bea29cc53917e3068c5f8453982ba49dc528939f010601cc02680a125161adc3e78755255e388c713842b1c3a0d7429c52af82ba49dc528939f00e6013405086b90f921d1c35b87cf0daa1ad43e686a325160ecc0418d5d062e0594007800127224f726aed2771c0e10ac35c87c90e8e1ad43e6875d24ee4dcc6ae8e00a5170ecc528815d010601cc02680a10d6a1ae43e687c90d461d1c9458e27255e4c0c2bc857b1c4a093410b81cf1bae00a411b805ea607013405086b90f921d1c35a87cd0d460ecc34c93dd046e0d5c00283591bae017470c81cf009204e401080c11af94abe293838f0d02193c33f86590982)) (q (ReplayFast.packedGroup 6 0x303402686810d0638ac91e8173003602dc061821b0af24efc0418749055e1ecc7038d911af21b3495ac49b272938ae03b8c1924ee0ecc02b84330d8e109c60682b9009a19fc6d482af02ae020c05083f907f60ffc2bc86b51b5e356431187cd0086023c31b86a3059e0b446dc9325264608ec02f4c1980ae10cc363842d084e30343408683183237b45f58db31c760acc03a8d069833015c21986c70d0219fc3418e2b247a05cc00d828318320abc954c2b31bc530661ae80770766109c606804d0cfe020c05085790d72188c3e486370e8e30641cb4e2b80ae10cc3638427181a19fc6d382b3010615e42bf8623193318dc6dc4a09884e30345048e1f00ae4c546d686810d0605cc0618d7d024e4c4c132804d085a10cc2188e1d1c4638ac70d4a09884e2824606c0ab015e372a504c05708661b1c218842d181a0abc03a8427009a1a0434180a10d6a1ae43e687c90d461b2c64c92a9141236d4990923d02e6366c05b80c3255b126c9ca8d82a553015c02686810d0636c491e81731b2e006c0618d7f2517009c0939281a4e2016a504c057009a1a043418a091b6638ec91e81731b3202dc061849b272a360264ccc0d00ea0abc02b84330d8e013405086b70f9e1a54218842d084e4a0493e8def193238e2940c07500ae099402686810d0636c46f58e2f02e607341ee80b70186004c0138d7ea4fb015c21986c7085a1a043418a091b6638ec683d23d02e6366405b937c981b109c6838c0d24ee380c02b8da9247a3644340868302e6030c6bc8127004e0994026842d086610c45f58e071a0a38ae1ee8d9f8766126c02e83971ad7498c3514d5d80ae1a0433f86831b5a2f946fd4c0d9a0e015c2168433086230346828beb0d8e0acc64c4d07814602bc9e04c9980ee015c02680a10d721f243a38a091b6a4c8464c923d254a366a682c0570d0219fc3418db117ca37fa606c0570d0219fc3418da717ca378a5f5c0570d0219fc3418db31c022f9695181729413015c13283db02ad1b1e0d381ab1b3a48f46db415780ee0ecc026867f010602842bc86b50c461f3431293d28107013403b9281277d015e9208157015a02ac6e1815700ae02ac6e2405797d60c5c04186c70d061a0432780568d8f2fac0418157015a028c0578a0917ca1b1c71384211c3a17742118bf19bce389c34086570c9e19fc2d88e1b0b063412363c0830d8e2fae0ab80ad2552055c05180ab278d2f96340867f0d06384c70f8e4527820c5c9b48c071c8217742158e389413109c0ab80af014602b40418e131c3e4f04363c3170f71015e02b86c71411015e0ab80830d021a0c02b8be48f731a043418b468d630d245ec462786a605769a4935c82af0574910815701061ee493b92c11a0e2fc40ab8c0d00e60134358815d0f7249dc9bd80a10d6e1f3c3aa80832652341c5f88157181a01cc02686b102ba1ee493b937b01421adc3e787550e0e1b54041831702ca058c007800d017605d4135828505120a1c5f586830d02020c18b8c0b00e610942108627271a1a240458d87008a37825f5c6830d02302c33f8c070c822fac7224d0797e23034039804d0d6205743dc927726f6028435a87cd0e1e020c7058dfb26f61a0433f834f068a08f461a8c370c120b225f8c157181a01cc02686b102ba1ee493b937b01421adc3e787070daa2fc468384271c3d341e0ab808300e60c5c0b28163001a02ec0ba826b050a0a2414384271b0635ac6ee804501152fc693b84271c051ee63dc8bf10106055c13192c098134bac6fb4bf18f72055c9b587b902ae2fc46f584231bdd2fc66068c0926e22fc43dc8c090d62057404186811c164bec1eb93b126061a241a9936f1b812fc6358867f0d062fc23dccc0d00e60134604937101421ae43e486fd0d6e1f3c38386d50d6a1f3435186b1071e1ee468383171bce389c11385832559341e32786570b62057404180730d0219fc3418c07181605940b18c05001a02ec0ba861104d6361c9fa82850512011c0458d6e8f73193c6048657071e16c49b88c0d0d62020c039804d0d0219fc34187b91bce37ec71382270b06341491f8d09038e1824610c281050a4b5a3dcc08302ba055c6048c21181a01cc026937101421ac46838de308421ee41ae8dec9a0f020c0ae8157181230843278657071e16c46068073009a4dc405086b70f9e1d54358867f0d0610942108d0717e32fc413f4d079c16189c2c1936c9843193c32b838f0b621a0433f8def0c8239142c192b51a0d30360d181991b893026604842702ba055c04186810d06387c18b834f26922f62604c4270d62055c33f86831bde380c70f82b304fe068c5f8c285258d1ac6358815d24411ac60ab815d1c261ac42118e0e8d63057470681a300e601345f88e17056e028435b87cf0eaa055c7098083181249dc6fc86b1084a189a604ce13084a35725f8c15d02ae109c7094337862e2d1a0abc15d24422fc421b815d1c5619040ab8083066e49dc9cf8c0d03463022606c6810cfe389c70d8dfb0c5a10a46104c0980e6013405086b70f9e1d5438386d50d6a1f343519277086e0574715864102ae020c0aa86810d06302421793032516489c7059341270249f46064c098d021a0c71b8dff0c5a0c5c604433797e210dc0ae8e2b0c82055c0418d9f085e392433f86810106055c715843702ba19045f88d9f0852) (q (ReplayFast.packedGroup 6 0x1a043418173018648f49a7804d1b3e2fac7008d991b0201d4013812701421ad43e686a317f201725f5d34f009a01dc05086b50f9a1b9c351805704ca48f460c86810d0605cc061925302ea10945f585dd261e373c6d2c3490375367e45886810d0605cc06180b7247a015c132804d1b3e01dc05086b90f921b2c60c8da50bba4edc9ca8d869b4b01346bc92b51c0d306660c8da09b3f01347008d991b0238ec03a812709362fca6cece111bf2177470b45d982ae0ccc9b885d9247a3364199815726e2176460dc6810d0605cc06180b7003648f4606867f0d060a0c60d45d980ae36ec6d98da70bb2160c03b80571b56089c056804d1865360e02b804d0cfe1a0c14181c7247e082c363869d17f30ecc5fc4d7f9b2e360c6bf4d859b52176c1324d83824e493266cc1a7033a362a606c0ab015a370a2ecc19d1b45055e1998057009a1a0433f8683084e10cc2188c0d0d8e055c91e81730036030c1418d070bb2383c7178d971afe01dc013812701421ad43e686a325ba016c9388dea8bb30ccc341867f0d02055c0b9801b0506341c061923d00ae10cc36384270bb2086c2bc859519b1341e9a8937b1bf133666838e431c06384c03a937e97d730340268d791b22380c01393988bb31a0c33f86810666055c0b9801b0506030c05b923d00ae10cc3638427181a013495f8beb00ea028435a87cd0d4617646068def1b36360c709812725b9176619992bf00ae10cc3638427181a1a0c33f868102ae05cc00d8283247a02dc0618beb00ea49f4313415780ae10cc3638427181a10c40268dab1b6636d46d882a900ee055c04183f907f60ffc2bc8daf1ab2010c0478285068a4a0a199c05704ca01343408683066617646d693151c4e05cc98980c31afa049c66c80750562177470e84291c3610842158c0d1c3e388c1d981a9246d33662ec8d5c9163015c9c745d980ae09942ec88b124ee33649b393610bba367471784231c71336619992771b0a1a0434181730036086c32b864f071e33626c2c05704ca36d46dd8421261922c602b85d917f21b1c19982650d0219fc341937111624d9c682923d02e6006c05b80c305064d842ee8d851b3b10a42108e309b0b306c60684231c5d34166da84231b612fe602b82650d0219fc34184251ba210ac6da8e3902e6177400d82831c0522c632783330cae0e3c2d885d900ae196445884211c8a36d46f78e410b0648f43448d9b0982126c67648b180ae1b1c199937104ca1a0433f868317f248f40b9801b016e030c1418c1b015622c46e785dd1b9122c63278657071e16c47038a0911612fe602b82650cfe1a0c6dd8da71b664c3403b9335267a0a0c6d28d59038e028c9d945d98666015c34086570c9e1a0c2ec8d050d8e2fe493b934f1b0a48f40b9801b0186086c6ce842919b136762bc9277269e015c36380af086e099402684350b36367403a80a10d6a1af43e6878b0d461ed46cf85dd253e38f434486290c31367e057804d1b42361c7268027024e0f2c02e4d9d886e18f47058e071c121a2431483cb19112fe602b85d91a0a1b1c199937117f1341602b826526ae10bc2158d050bba38ba5fcc0af009a1a0433f86831b0a48f40b9801b016e030c1418c1b07ae10a497d8deb1b2e2fe46bf4c1b80ae09940268beb00ea028435c87c90d96306c2ee8d9925e6360260dc04d18352fae026805517d601dc050928d25e93616057805704ca013433f86831b6236ec214930d1b664cd499e827f00ee36946ac8285014200a41ff92c90101341e1d980af009a020c5f58d991b0201d40138127246d176632783330bb2186c340868302e6006c32b838f043633662d38c09849a085230dc6830cfe1a040b9801b0506030c05b923d00ae099430d842b1812324e0d38da11b3230662ee8d9098134d3c057805704ca013460c8a0900ea028435c87c90d9630240268583183736849798d86983302bc02680831bda2fac6cc8bf91b01186e91e864f071e195c2d886830cfe1a040b9801b05064d3c06180b7003a0ecc057843700ae099402686590d8e10d426083f707f2306430d93b500ea028435a87cd0eba111422185491836181c6e74c1b8d0234242968cd29833015c363934f009a381c6f98d9d1b0a2fe603a8127250d186e9a783b3015e015c132804d0c36282403a80a10d6a1ae43e687c90eba1d1c2218c1b0a524ba46d04a099c16160c6f1461b871e193c32b85b1269e02bc02688b100ea186a458ce0b0d271a245e745d980ae09946dd869324ee17646d4469380ae36ec15b83b3071e02bc13286810cae193c2d88da70b061a4c986842b1b6e1b34649469380ae013499a933d1b4a356411186928d9b015c6dd8da70b060e3c32786570b620adc0578437009a1b1c21a8db70d1222c430dc0a10d6a1ae43e687c90eba1d1c30d4333884e30341998e1f00ae4c546d686810d0605cc0618d7d024e4c4c026842d086610c470e8e231c360d746cf43339412109c60680570d02193c3418659085a10cc21886c718321b346da93211c7248f40b980771b36130405b849b19b22fe419992e89833015c21986c70862109c606804d0d021a0c6828db100ea0abc91e81730142365c05b80c30d7235fc3e481270d96043a366c05708661b1c2168427181a1a0434186cd17d636cc71d8075055e341a366cc1924ee015c21986c7084e) (ReplayFast.packedGroup 6 0x2ee05d81279b0a36ca05dc0bb0c2e10c4327833324fe1a0432c84330982070470e8e1b1c46049c6ca41c18866109c18b92b10d0a156c3dc93a90d9a02f47178e3b03824df2366c68309e64ea46e69321017a02cc5a480a10d6e1ae43e787c90daa1b2c0af81b1021d0cde02b86810d06351498383368c2f38042188d910d02193c32c84331bfe13047038127893613cc5cf40bb824e02ec9c7453d9c46371434286810cfe156c70f854919ed06de7258685036d14e618b867f0d0614e42ee8c1f0d12185a29cc64f0cae16c43428e371c9613cc29c83fd036f156c3a38e44817714f409381b7066649fc366842f084a4ac405d8ded1c5e070471f80a10d721f2437e92f88177193c093865724fe14f40db86cd085e16c42128527066619fc34180bb1bce386c71385830bba2fc460b815924ae271a05dc3170176107c92340bb862e193c32b85b1256219fc34180bb0bba37c460b87cf0d6e02840598dbf0b06371a05dcdf71b9e073405980a10d6e1f3c36a870704d60a14915815f016e02ec6c3814502311b36366838f084622c470e93e31c7522c6342855b066622c47118df31c963734720805101664ce46f848b18d0219fc27992c10e8e371471385490bba33da3a3c6810d060c5c9b48c010a92373a366c6570c9e16c421a843707fa1b3470e8e3b1c7e0c5c34493e48d9b1b347118e4b062e177430b46cd8c9e195c2d884f3258214e45f885dd1c4d14e63408683062e4da46028df70afe39321fec25707b318ec2e941b780ae1a0432b864f0cfe1a0c69f8d451a96354c18b85dd180e4c1c21785b107b23522093c4270666049c6da83fd1b45049e213853d066649fc2198431024e186c0e081b71b9a02cc99041c19c7202cc6e441b7862e16b495886850ab61a0432786830cb213cc0e08c0b180214e43e7852d09761d140a48907036e371c6e5835d08820e5a30dce1f016637120e0c7070daa0c5c0e093c48b5b015c69d80b31a9914f62d68da924fe37047008e0b1bc6014419986570c9e14f405080b31c064d8421284231412381c2d8936c8a7b382c6f1805100ae350435c87c90e8e14f470392af084a0d745048e0307320e9c1d883af1bfa3824702803d04ae01be0a4806e8a7b1aec3d987890d6e1f3c36a8dfb0d1213cc723853c8b5b109c70183331b820ff6059812686670ccc15782ad1bcd0cce9548dfa824f10c49588433084e49fc050812706a210c495880a10d721f2437e83331b4e36c43ef81cd042208742bf8c9905b90cce21892b101421ae43e486fd0d6e1f3c38386d508660ccc10e923b1bce37b46f984f302b90cce21892b108660b7416a8637050a0ccc18b8de71c3638940e6857f04210cce13581c1801a07340b28ded09e637ca0abc5ad0c45049e35d87b30f121adc3e786d51bf638046d48e031c0e370427985491c8e14da02bd24100ae0134340867f0d060ccc0ab8dad1c1a4c5491e8173181a006c00e80b70186049c70e842907ee386c216842108560fe46ae8283273e389c7118075035222c4050412780ae055c98a8dad0d021a0c0b980c31afa049c00d8333181a4c4c03b81c11bce49dc68383fd0bb3013460d41c180ae055c98a81c107fb066c6e241c18666055c7068057262a36b4340868302e6030c6be8127181a4b7435187cd0d6a0a9c03b804d0141055e199805702ae176493b8d07085a07040ce8cd9247a368a0e0c67f0d0210a41eb8057009a193c34186590382489c9508db125f602b491e817300ea00741fb842108560fe40508e310c824a7c26086b50c5a499434487cd19e21d742948446838319fc3408429009a193c34186590c3607049298173181a007405b80c307ee108421583f909820ff436688b1014201d46c893531c0d22c602686b50d721f343e4875d0d9622c46cd92ad1c8122c61d988998c5a1112366c04d1c1636846c38e4500ea009c093931e87fb05d402b82651c2a364c1fe8d7b1bf2385c709868917fe009c09380750766099c9988aaf0112358a0e0c057009a070230dc057009a48f40e0cdab24fe02b405086b50d721af43e687c90f161d743a387b500ae36ec6d580ad084210ac6da86411b6e070493245d982ae015c2ec842b0d8d176619992bf0d02055c21483d700ae1a0c2ec92a11b6237ac056923d02e6089c0618d7e8bb30ccc0ab842d0852193c32c85d9247a186c210842b1b36391472084c10d12126c5d545d9a57e10b41eb8057009a36ec6d58da725aa02b4113937500ae36ec1eb92d51b4e1a04214864f0cae16c4210842b1b0636d4366889882af015c132815717f249dc458923d1926055c5fc927711621a0434181730186006c1998c0d247a4d3c02685d91b3236047008027024e01d460dc0a1009a1ad43e686a3250117660ab8bf924ee22c4340868302e6030c05b801d00360ccc606923d00ae09946ce934f0bb2013403b80a100ae099493b8c19009a1ad43e686a3183617749458d7898371ae43e486cb0d6a1f34351804d1b0e38dc013812700b6044412084911c9a166c1d24bf98bb2055c199937117f248f466c815726e20ccc2ec8c1b17f3015c6dd88b11b5636cc6d88da700ee2fe421786c697f3089c056805704ca013433f868301421ae43e486fd1866082430381c718412fae09181188bb3055c199805704ca176493b88b1247a30346ce8c931162))))) (q (q (q (ReplayFast.packedGroup 6 0x18942718dcd1bbe02c410f934c955f1a1434086831b86385427984270ab6384c2a48c3118020cc467d4a899b7e4f5c6af46278c4e1aca504c5cd00d1272e05d83531bc6189c3a343fd81761a0c1fe8e111c020c5c1a783451679058e340868317b22f8c02b8d4b0d0a38ec299852b17ae2f6c0b185588e733804708868327b10ff621383fc8c4f014405d92bf034601cc4e58a090c4e13cc6e683490162028435d87b30e724d62504c4e31c29272e21b93af0c4d1b563428683053e064c36a8317139628242798dcd27ae35b2504c6810d062f6454483490512356a4e5c6810d06370c6b18e1502f213cc4c546d58d0237e46b08dc11c0e05e41a484f313251ac602b86810d0635046a18d3b260e0c5c35846b389c637ca1fec3fd1bc60c5c05d8de50d021a0c1a98dbf06922f6427984331be5138e279862687fb02ec35992bf06a60ff4219815e82c7138c033415f80a2068c0398747062e07344d386b70f9e1b54383826b050a4b0c968817502c6057c05e93a8934f22c47098dcb01620282458c0a1016a4aaa3a3c6850ab61a046fc8dc11c0e380c363c34909e6152461843fd81760d4c342841b032610cc14f86850d021a0c2ad86c7062e0ff4279898b17da30045ec8a8900f606d46ad46c78d0a156c6fc8d611b82381c70183ff0692152461246b380ae350418b8433066d1a5670f8e1d0d0a19fc6b2841b03260ffc0bc89a88d27005c03446178bba1b0a0dbc4f326d206da1fec6831ada3734720817907fe262219bc6850ab6015c3408683260e353c6a68d3b0383152460040bb80ae1a1433f868301764cf41418017066e07046d68db31a72369c6dd8d5907fa0e3c21784230e8e1acc6828db7083636e41ff86890afa329a1fec0bb03820cdc6dd8da71b6636b499e86850cae193c2d88db10b061a4c5e7841b0d1210946db41c1866e1a0c05d867f0506005c02b81c11a8a389c1fe838f085e108c3a386b327464dac31e8e250c52102a1fec0bb04c6070419c93351bae00bc6f38051066e387403993710d0619fc14181c71c360d741fe8d95017a068400986950f9e1adc05080a51b890ff66f383371c4e386c2c1864f0cae16c402b8d450176098c19c8e1d0d0619fc141801b267a1a1436384250232106c70f814507fe06546b889a6838301cc19b8683017619fc141801704fe0a1499e933504c6068c0e0838f085e108c1fe86b30e8e18f430b8e3d1bda38fc71c929f0c5215f43448d2e8c2f18f4342841b0c2e1a4c96f86110c0e2f523a3c0170d991ace32b864f0e8d185e3408e45277a4e9c50443fd80ae352c02b8d3f00a2185a0e0c1a300e60cdc05d867f267a1a1432b864f0b6222c40e0842508360ff471f92db179617d45c343fd8d0a4cf420d867f0d0609fc14282830c9e195c2d892b1038e098c1fe933d04c619fc34989cb24be1acc6f746938d0219fc3498bb0939719fc2c18e311ace1ace1ff8b890c222e32349cbcb07b62e1a1fec0731b4239149de93551c6e02f435941c18c9e0cdc32b85b1038238fc96d86931c75070634180bb0cfe4cd499e827f050a0cdc03981a31396193c32b85b1086a0ff4458864f0cae16c434081c11bee37ac6f98df509e615ec5d841c18cb2193c260868103822ec45cf8e35276e38da0e0c67f09e6392c71a81c093974ac402b8d4b0c2e10944e548b1a5621a0c05d867f0506006c13f8285267a4cd43428aaf084a22c408c8145032a0d446b8868312e7261c4b9833112e92abe19b8683017619fc14186c71397193c32b85b100ae1a0469f8d531a924c1c4e58d4e866f1a0c05d867f05064cf402b86850c9e1964213841b086610c419b8db71b6236cc69c8db51ab21b1c1ff8d890982126c5bf4337817610c42198685267a109c20d86830cfe0a0c13180570d02193c32c83371a8a387470f83391c46386c36383ff09e63654260849b191d0cde0398337084e19fc05d868304fe0a14141933d266a4ac421988b10d8e2abc6f68d991c5e38e46b48e3b056602f424d80a925d12abe21992b100e64cf421386830cfe0a0c0e3801704fe0a1499a8aaf017a2d04279927302b92d067208e331bbe35b4359c35d005e0ffc054808100264e943594aaf8d0a106c34093a91b36355c504c3ff170122c602b86171a951b1e00d864f0cb2046409081490975185e02b8d3f1a9a34f469982b3005e0ffc0548539a676020205dc6570c9e19fc34180bb066e4e3c0d18e491c3a379c6fd8e27085e17742d88e1b17e2160c0ad8c16866f0cdc6d684330d8d0cde2198e48817702ec9c78617066e14e470e8e270bba22c2483c0571a8a0e3c340867f274601a401c80370e8635c44dc48b1871e1a0433f8bb3085e4e8a3dcc21d00d114e634183170a7238fc5a98689085e38ea29cc38f062e1a0433f8683168e2d3c27985dd26ae392a19bc6170176193c32b867f0b620cdc70e8de71c36389c2c185dd17950cde32780bb0cae16c430b938f0d060c5c19b8e3f25b62d3219bc61701764e3c19b8425062e14e43408683168e193c32b85b10d0a19fc3418b4f169a17741ed8df71c6e2d042bf841b1c9a00dc366c25700d114e602b867f0d064f346a943378a720cda30bc0bb271e37ec7008e0b0c2e0e3c21786cc8e8f01a412b85a88d9b1a0470393a10d122eda30bce0b0cae193c33f8dff0b6228240e0c5d71795) (ReplayFast.packedGroup 6 0x8440e381cd0506350205dc0570cfe15e43118637086235442bf8d4880df02ec93b806f024d068e00f838a82c719fc2ca934480df02ec93b80570cfe01bc0b18d451c3a38346fd81a31c4e17740db8069007200ec01b8743053a4b846b88964836f389c93b8dfb1c1a015c6a2867f049e091c31f8e251bae0a743158287158d068e21392771bf610cc71184f30bb614f20b1c06f06a602ec93b80570cfe1a0c0d18d4b1c223724700873906920c5c01b8be317be058c2198e3f0c1218445f08bdd141218fa0d1c06f06a602ec93b8683036e07040d1831704e201a4123829d0d860a3c6e78de1050e2a1a1fec1cf0401068e0d1835324ee341c93f8df91c163704058834907fa00dc034821d049e091c31f8e090c56218c9bc43fd9b821a1433f81930c4e35820e0c42703810cde05880a51ac509c634286810cfe1a0c01c80370e8600f46b8841d131626441ed8988838302ec0378353036e49dc683927f08661b543a38aaf006e1a142ad927708620cdc0d18069043a091c0ae83fd038213cc05a8287251e48ca0dbd27700ae350c3588433036d01be03784250816387405d92771bf609c471385dd00ae35141258dc524aa1a52205c06f084a102c02b8d4b017609c420f440b80de109420544e38d26085a205c0bb04e2102c20fc41f0c7a092c10c8a09002e085220fc24b06a20b72205c0571aa6015c93b8d4106a20a3a138c43300dd09a612586930429057e02b8d410b5a35346a48d51055e014c1ae83b1257101be05d927724fe015c340867f1c92057c6a28e1d1bf63714711824b09e601bc713939f0bba226c4838e1b19aa1d543e786b70142029492a8d6480df388c02b8d450496371493b84270862387c30d8e1b04d21524029835d01421adc35d87cf0f661d543c483df0a6e0fec24d84931c323654710803d00dd057e05d92770d06057c6e48e3b1c020c5c1388e3f0d120d441a38be284e3015c6a5824b1c76372434286810c9e1a0c32c84270862156c71c93e10a9230042998bfb097613040a48065007200dc3a18d711319057e05d927702be0d442058dcd1c0e0c5c1a38270881713cc205831726d209c41a38dce88171a047058dc10d120d1c61b415f817649dc327842702be092c1a882dd0c6e19da1fec6810d06372c7208e0309e60c5c1a38bd8866f1a142ad868300a637fc7198e311b8e0c5c2a4884a83831a043418dd31bbe36f418b84f30381057e02b8d41062e0cda05dc0bb02be36ac6d180b11b5a06746d380511b6601dc95f80a10d721f2437e93090fbd0a5e01e806682bf057c6f380bb1c1a0a9c0288e1d00e637140cc80b107fa389c05086b50f9a1c3c14b834b044a0b2431684251c3d0a5e6e2819900e638340588de700a20a9c05086b50f9a1c3c71383531c3a015c6a286810cfe388c279840b25360a5c6eb81c9069648fc16486071869102e7138e0d0cae193c31f85a91c4a18ac20543fd9c1a3714058819906a6379c1538051069608941fe84331c450ff603986810cfe1a0c279923317b230d4142826725950a5e02b8d45043a087c034803b1bad0a3e33f8683062e185a138c6810cfe1a0c5ec8bdf09e61774725415f81760d4c1fe92bf034601cc0af8ded1c2238fc6e48051069202c4138828f1c760a5c135428f80ae352c6e48e3f034601cc34086830d12028461b8be30d6a05643e6899b0dce1d0c95381ba84e338446e4834900ae352c71f83530cfe1a0c7008739062e00dc5ef8be302c61824212864117c1057e05d835307fa057c138828f04d6107c1a28dcf0bae2a3a20fd2bf0692107c6fb86570c9e109421786411bde16c4363441f81620d240d18073083e0a5e028867f0d06109413f8285052e4a14919821f1bb9107e1a481a300e6014433f86831ba209fc1428297246a087c6f0428f81760d4c1fe841f11621c1c359803712b602c41a984e30692264c2118051034601cc720862d0f720a3a4c9c6570c9e19fc2d88e330b06175c623495b89c6392a458c0570d02354c69d93071a9e0d243448c36883f0d4c3428193083e1c1e2718dcc883f19fc1a4841f09c635b4313c1790bae266220fc6811c9635bc2798179132509c695f81a300e6015c6a18de51c2e138c70a826b006e014402b8d431b8619fc3418425085e0a0c7098e0f038e02cc2c187b9247d09ae33f868324ce09fa0afc0bb06a60ff495f81a300e6195c32786c302be06dc3138425085e190495885b111620c5c20f92e70d6e1f3c383826b039a37c46fb426b806e1a0c1358271050e17746f08dcf069246d45f086311c9922c67058dc11c060d24363c62d2525189e05d83fd06a61b0c3428683053e064c3138a8902be109405d83fd06a61b0c34281930c4e057c0e68051062e4afc0d18073085e1b1c3e786b71162107e20f8e308d8f0c5c03987071be209ac1448d6e8c4f0a7c33f8dc11ac20d240bc895b0bee26620dbc0570cfe1a0c6a98d411a76177418b8de882bf02ec1fe83531396189c36a86b1257e057c0db8df28d8719fc3418d9d266e1b0a1fec3fd0d0619fc14181d104fe0a1405d92bf034601cc3638ded1c22376c6e48051043e0d2405892328d8f02ec1fe867f0d060a0c0e881c708660d4c3428681155e109c218855b2562269c6f78dbf0d8e37ca4d3c07303464afc4d386b90f921bf435a87cd0e1e19fc10885790c46)) (q (ReplayFast.packedGroup 6 0x80a0dec54b03791ed61af83848f67074c10047af8936045a237d22f27a5038623780e08f57120c1c447a5896e04823d1c01b04091e86353805e8f3f0d641cc4799818204623cac6ff06171ad41854711854a1c4413647938cea493c313478b8dee1a5a3c4c35f07110d9609c805a86c70d941b186628f0b1bf42a6477d8076019a3bdd2b30731081e00c82068a7301c429c477780a248fa3b7c05118651d9601c80668d3b014c34e475b81e646ca3aac52726a51d4e154934c8ea301dc66a47478b6647523a1c04523a5057e0cd815e8e83066c9c9473f8792473a39ec0572361017e026805e80b7013402d405d809a0172030c04d00c108260288208810301c4040426d80ea09b20b2c07302c90e66029839880fb01c403e43e180ee0f821cbc053072d0e76029839c8737014c1cd420d80a20832108c0510421082e028820a841f01441074117809e045a088c04f022104560278114821f013c08743df80ee0f7a1f1c07707c501fe038807e87cb01dc1f2426f80ea09ba39dc7cb0f811ce63e5879e8e6b1f2c3bb46df8fa21b7a009c7c900251cae3e487a28e4f1f2439346918f9a1a42394c7cd0f5d1c863e68752817f1cfc05f47078e7e1cd2380c73f0e411b9639f86e48dfb1e543c946f98f2a1e1237bc7950ef51bd63ca876e8dc71e5437146f38f761eaa376c7bb0f411b563dd87508da71eec3cc46938faa1a4a365c73d0f6d1b1e39e87648d871e2c3da46c18f161e9235ec78b0e551aee3c586f68d731ecc3c446b78f661df235ac7b30e511ace3d986ec8d631f3c3a0469b8f9e1bd2326c7c70c991a5e3e2864c8d2b1f0c32646938f7a193205fc6c1017d004e34b80128d231a44009427181560134138467580a21bca313c0bd009e49ba30dc66f243117a633f85e886531a0c194450b8d02142a2f6c67f0bd91436340850c8a131a0428445eb8cfe17aa2f7c67f0bdd179e33f85e686571a0c19543278d060c9a287c6810a1d037e1eb80de8c2f015c97645d78cda19d22d6c0571a9d14f602b8d4c883f015c6a5440b80ae35221eec0571a8d0f6e02b8d428717015c6a0433980ae34ea19bc0571a6d0cce02b8d348623015c69942e380ae34e2161c0571a890a2601b806684e34ccc02d426b8ada0082133c6f90f9a1c8c1884207803e08120aec22702b9058e3c5873a82bb02b49b240dfa48200ca05dc73d0eb5028601d91da80df1f34369403380ae1a0c037815501760d3c13280331a9638747088345167a037c93b8e0104ce028414f829d006e49b206fc0331b9200cc05d8e11261637b41a7806f247a366470e83450d062cf441681a7009e0aa40aa82650162037c7008207050a4a4206fd23b04ce0b0a050c68314de29b41988a84806701dc037815501760d3c06f8163043a00cc98a8dc51c1a013c0cd80a11bce49dc1238d071bf6375c143929081430d2c0aa93150336013c03b82650d060a9c59e9291050a099c1038dfa8067058c10e806f0176037c03b815504ca0d3c0ae83db006649dc1238d07053a09c414480a11b7a37041a2828714dd02860d3804f1a0e0554132834f04d64c4405042898d06370c1c58df88143069c02780a084e301dc91e8d8b1b260ccc1a48288806701bc05d816301be00cc12a922281431a0c05883492466028459e86b904ce1f246bc86cb02bd058e03780bb01be107c03740df869e015c6a28d4305c60aa41a2816313e249dc1128d3e80670d4c03b821d02aa037c0ae83dd006509ae19b826b04e20d24970923284e3358c6ea8df9051600bc29c4033a47a09c495f83330d021a0c0b980b701860ce46df8dbd1ae60724019820900261a6c38043398d021a0c0b980c324a605d40d392bf247a09c419c80b10692028491986b5050a1f3410386e7037604946ba82871af10ce61388de51af637540e4925102bd0cce91e8d8b1b2636340ce80b1069248cc1428287040e3642171c077043a48f402b8d451a8634dc154804f034e0d4c9718d3b02c60d24103828524650a2693b867f00a6217c6cb84311831058e91e80571a864b8c69b8d3b034e0d240b18d35024a015c91e8d37009e01dc929817524b9058e02b8d411a864c44699829f0512176c545415f8172049408740bb80de055402b80bb02c60b8c125815f1a89058e037805702c6107c6a24163817601bc0aa8265042a1a4c0afc0bb24ee01bc02b8d4b1a82057c2ee8d5282bf015c69d819d00ee49dc34086830862109c0b1815f0af2086c0e0c01b02e5055e00e8015071102ee037923d04e20554132805701764c546a28e1d1bce37140cd80770382087412882571bae38940e4833304c6081c19c82cf014a055c9b88e270afa48fa199c0771bce0ccc6fd923b0bba1c04713878b084e1af430d80a08383015c6a2840b0c9e1a14340867f0d0601940e0933d0506006c0b88197029619e20e0c0571a8a102c032812300ee37140aa9315033648f41388265066637ec2ee8e27084e186c05086b90f921b2c0e0810e817701bc32780bb0a7a095c33b453d80de02ec20fc069081700e434286810d064c721c5c347167a099c53741578cfe055a147c03b236d09c602780511b1d070605b921c8177055413280570cfe1a0c69f8d4b1a760acc0ce80bb1aa617746a081b78506049e00d921c817701dc02880570cfe1a0c21385ad01421ae43e486fd0176) (q (ReplayFast.packedGroup 6 0x9403e450381a2140a7bcc1c9056608227b4c25305263d8e0e882008a7302a429c4f4d8ad600821efc35b07f60f7a774c32d068139360eb827c80fb028c03e805a9c97034428381729c9304f4055805a9c8f15b41f685e69c8b073c10d4e438ca2195c32e824d242e085a720c0430115372e2c18dca9c7f147c2464e3d874e3c6a71dc45708e11416282816c9c73155434347cb814a1f2a71bc17d02ee3da271ac1a909360442719c379098e4562718ce31077e0f148be4e31a2ae0f2c8ae4e2f8a2a106a715c2b5055a4482714c17d014a01fa713cea71d560e9c7544e25874e3a222d7c3b10b5d02061468080888f1a7c2234e23876a0f0477c4e219c4245641e6915c9c430f0c1e291809c3f0eb41dc83b722d938761db83b30772464270dc1cd0eed386615692cc883f3c3c1d48f0281bf037c20f44019e26100472e4e17a1260ecc84a4e159c2a0f241e591809c2b45e41e6917c9c271d2495b91cb257a001c08845af87563bf22d5c5af0ca216aa708cf2f03363caa707ce0f20a605ec7b94e0f82fa05dc7b14e0d8c96191c24e4e0b87de179a6b8c1a11ae1378e1bc84551bc64832545c01100062a2a704c32f1a75381622a920c9c073a0c6ffc12d1d4d37f61d983b11e4937ee33786769bf3036c23b4a6d86b229b26fbc1331cf137d60968e629be739e40948e649be304f409c81311f89045e108924f022d37be24086869bdb37ac88790ff0af644426f5cdeb230a15f48c34deb8afe160c8cd4d4b9a961e326f4c68f0f0b1e143ee4de78a2e05a40c84de585260b526f1d1e708e1378628986868f1719ac3c5920c9bbf1154906854d0ee61e326eec25700d9376e354874907660e5c002805c9baf0d1411282c89bab1a741054dd3895a052408d4dd18a2e065a6e7c35907520e5a6e6c1c91b970ad41054dc98a42121a3d0c7a10ec1371e01e806a9b8b166c6bc4dc3833a0d1c92e45038a0605ca6e0d21704291d661f086150d861d626dfc4f302c936f602781a9262d36e60d380b90252043a6dbc46512470dbc33148e98bea17cc650477f8efe23a446180db135523a606b80dd12451dfe474896b01b22c220c0c77f030136d634186869b5f14742ad4dad8326064401f808e9b570fbc20e4da38a5613d214dc1f70535368627586789b3f198417d4d9d8ece1dcc24f4d9b81b2361a6cccd991ea60fec7a64d9987fe10048194d978b9e086a6cac34106a1364e21c837522cd363e2708cd49b1b1bd42384d8b8dea1a5a6c4c5230835361e22a84c908e5361638087709b07009402d46bd8d7a1aaa6c0c28f06a913de29584f69aff41a484681791f3535f60bd8f78947b075c10b4a33839e091410b4377947a28cc1bb8a2283bb07740ef86629af71e3c2a74d79839e092410b4d7586ba0e7471483e48d2301440e486909ae70d742c1839c9ae302f45f941ed844607240f64d6f81e60c026b6c295011d35ae14981d104f5359e6b38ee90456438a6b3c23f044a08f476a4d6587fe0fec79d4d638ac615945e24a0994120e5a6b0d03d207e15f480e4a8987662a241cd47118bba1c42386c6cb0e19357e02281049abb168c10d407da65e01f2070c03501c1356e067817297e7013c5f941cb854a072c143826c9ab315ec1cc4d578c5a0b226a9c0c9024135460cd92970229353e191827a9a9b148c04481969a971f4c3454d4989da19f26a3c4250abd35163628d3a9a87115426284729a77115469d4d4188aa1314296920b08e534fe2a78d3d8dfa1f7269dc4c5022611cc3b587d89a7314742ac4d3781de0bf269ac65505f934ce28c86869a0f14642434d0588c6142a084c0c302d5040e0848015020533ee36f878e99ef1b140894cd98d02145c343438d88ba121a1c1c38300320e32203c40708a133563378678994f194c33c4c998a56153a649c51308ba122227ec53309f9323e22a872d08e1311e22e848c986f0cc418e4c338d021a1a618c67f0d0d309617282fe98430b4c31f445b88b6122a60fc2770659306e28a83ef0a113066396852d181b1e3c2a64c0b8a5613e2602c07300ee2ecc600c45717ff48243c1431f8c960c7a5fdc2d306a92fe606e818297e30b441aa435385a20d4a5f6c2770bd12f8e13b832697c30b941934bdf85a219025eec2e1063d2f6e07d830097b30b341a74bd780e601c40da81809767115c27d4b5386460d025a7c0510e964adc92292bd0012082a5a3c077245d2d0628a850c8f9706ec3e5807c955f02bc05180ad1f292a3e1ae83b915170e64544cd6b00bd2a1e027849b254a473408b46afa4f61aba1a4c5670bcd058e1548349262e058c19a4a6f8a3a065a536c02b075a0e64504cd6b00b9272e7de85831f5100de01b808c934f03240b5499b8a06469a4ccc6290af618524c9c03d0d9914fe23185110a7e14224c6c1ff04020b9c17e4711850e072c388498b8d46017a3d5c0470f552626218837092b715bc13549078a421a1a458c36b06d2198a33ac22b0ce9226e01283bf08060174997807e90bf1ab436384489097147434347df8c6e0b623eac51f0d0d1f460808109018a0bea3e7c54b08851f3606081208f974b6437447c9807601a23e3c04509060d8e1b183888f8b082c00883988f87189c927820e8f83063434347958f2a19d218cc2e106311ef631285d28f77147c24447b99f5215fc7dd47b7803e) (ReplayFast.packedGroup 6 0x1ce62b2866723991c761eb82630be603745238457182a098c1eb8a0b0b66172c6078be70aca199c3088c3b0bbd162665a89b51a06037460182e104c60f5c50585b30ba2172c5258cfd0aca199c30885df0f521c7439c82f70442162218cc26307ae0c643cb8bf7199a26b40ac8bdd0e661be46058cbb0ab7146c227855a8f2f0c6422b826307ae282c2d985d10b9626e44ab89a31382273c4c889c703d20de417085630cce1e5c2bb49b988ae03744dc8a4782b22ecc8f78bdc937326e46084a0b885a108431e49b98b6617442e58a0b182e2fa40f4856306f215dc23a86f50f350c6693a8263180e26e465b8cff1a1a03741708a470e324b9418c832f06620d4c61a4a4785ee078c0f48a4f059e174412d4747809630cc3a3440988121a1a3a3cb3716160a0c00b801f089a10b431e86410b960a541688389067a46f43a391b115f617cc5238ae516362cac198852b0c22454a346c65d0ca212ea1b2c6670c22177c1b286f3065e1a321b2c4570aca199c2ef87a90f5a1cec37c82df06ca2eca4e6d1a123da350a1b2c1550651012e2108c3300961a0c1eb86870a3610241b289cc8ae313446008570939b27347b48b37236617cc61191d2939b38a459b91cf1aa2273462d8c630ae2115c3c1876b08e617e42688c7898c717e467f49cd939a312c6938c852132342a1b2c42d084230cc025836498771ea43b5873908ea11cc1d4858695e714cc5794aeb8cce183434543658d061a1c28d83d706ca2bac8f38f692366308e2f885f31a0231ec4e1857108ae134491b4aeb8be217cc5974a478be62cc21b2c6830d0e102428d827308520d948f88b37043635448e78a47199632dc62e8cc70a5610fc6f5910a948f473c52380d50206481c1a88e091845291e63b91ce86cb1a0c343851b166e102461d85cf1aa2473c523836519522bac6318e2118b7037462d4a47a39e38a463b80d50206481c1a8832f1a76291c672907518c931de5758c5b01ba318e2fc8c7919fe10fc2958ffe98b726e44e089a30a5610fc1bc91669877174c615c2cd06a9308e67785f919c92ce633685a695d7349c6428ccb1a162bac91a4b25867e0ca2579c393230d2bc666a84e5133d2bae4e680dd19952ba61818a0695cf18243088c80943b14ac2968cac921f134c487499f86da007433781190981012e619921d089a0f9c2168db50a3610342048641009618f22b8c4571b45012e1678293085a09cc21483d70b9615c40258aeb143a48fc2f9899f18b626ac65a8cc5197e32c45748cb8933f17cc57984c31772267c5d78ae708ae14ac6d18af10f061e04334876b0e6a1e3c58fc471093a0e9c2a64af395e631bc66d8cf31a222c7c68b4af3933e13445738af10a5a45fc8c783a722d52bc666889b119c614ac5784ae79a0627146748d250a522b9a4cfcc6318ee267c63e852d15e318448574a1da47630ec6158c41143a41d46114aeb96161d1c57d8b390be62c6c598896b164a2c4c5958ae98a562b9e0da83932141012e341866f19aa1394081806d00960084176846788ce198a3a3cae915e22bb45758ae715e62bbc29583790c2245ca39fc7470e7d337622b8cdd176546666d18cdda3da11c259cc5f315f12c9e2998cdc963f131c299861123312bee58f896f164e2cb459c8afb213314ac0da8379213148fe2f98b60a4770c0c501507586f207a486290750a924302237c0b508dd48de06e8bfea46b14ac1bc8ff0a4571014343521d85a24872913c40d0d0d48762269219885a1902905c30314ad307660e85f9182138de71b8150a39b47342ef4cb18be632c2904c3930b0d177e2b286110bbd2ff61988bfca3cf17cc8e951db81ba350a8eac37923c931fe63f8c848d1b1f6c34651d38be234aa8e7cd290bf234c28e6c73b0f51354668985f91a3926f60278d50937726ec2fc89bca38f27042fc89cca36f32c42658c5aa15f06d48574fd581ba06d47ea83451fad46d60618106921f1344262890e9867145461951b38be217cc68a51b1964a17cc59350538e5e1a327b4c5f10be6330a714cccb1c4317e46604b0b961217cc5854b37966e2cb42f88b2e966f17e42f98b369bb702bc6ed4dd78552375a70fc22b26c9355e05a8d56951302bc5444a8783522a1a0aec2a702b9020e0578082990710dc6414081805e02022d7c3b90b5d36fe70f8e209b5706946df489b8a2a36aa0f6c02903d913f622c84fc815302a444d4dbb81664a723aac10b0ea91d4e05887529b67014c9524db180923da2016c02d1c51057e027815e9b53015c8e34da780e601dc6d984291b6201d46d492771b4e10b46dd86570c9e414a721c5911c85466e2c18dd4a24305a428586610659415e039807517b9414e2c185b110713f1606d8d869f7719a434546cf8b9e47c21b2c01b002a080a05cc1cf042d009e098822b0172009c1b2810f013e0254107924b00b50d96013822b0d9e472c92286a9041e025c1b24e7185ca0ca2731c245244938de08f87cd02a537565458dd48413072411082089953011408348e991d232a42fd85f9193d32a64748d270bfe32a2474c5f111d135f671b8d7d20ad38566f88e8b025239c209dc519091104ce6f881330276398a641c3b31c61283663f8a0d190531fe306860918fd1d1e70a87469c3b0cb414991de8e7f385478e873f1e45385670e8e149f2b0dec1bc8a2080fb)))) (q (q (ReplayFast.packedGroup 6 0x335a61acc3505f5322e2328db706e132168f090c28d1719a4620868a990319a4299845926321a2a63ec4ed0cf131e628e8db498ef14842444c6f8ce2198c631c5691e99316e1bf848c98af01241c38c53803e0802620c769093d1bc636386f098771cb42b84c3583e607ec01044759b1611d2611c4dd0cf5307633484590a664c643474c179a7e1a3a3cbc7970be217dc2f98abe982b352c2a74c138a5614b466b4c1184b2365c1304bf58a5614b44944a6b94d60c1418188c897bf0c6457d4b2388aa367248fc91f18ae13344864b039606318426489108ae31e3c3eb85709607131c26a892a923f132c26b891e95e3134460c91e495cb19dc33e866f09dd2b261ba843909a2480471d45718cd214b42b84ac786ea479255ec017034513de22b84f6826704cc70a4ab7887a10fc57a4ab385ca03ec17e4ab195622c8c2948b16956314b42958b0e9547354c0a64a9d953a452c2a5908e953b151c2a2908a952742348a4854922a10bb617582ed004129ae477830713e1282e47d830516bd273e275867c8e03148438049c78a663eea4e0c15509f51c062758700936b13944d4c5cf2381269622b9198931f14b4909496586c20fda3cbc7970bfa17e455e47979a4e1804563436f8a3236d2025c04b12ca26d44b2842d0842012c1b78bdf14960b3c5c485ff18251c768b3917b075a3c6a380c0f1091d18460d8817e86df012c4b28a9c8097012c1b7851909ce263a1b7c04b0e0210a43d483f7085a0db41b78361148e1c74210842d0be62f243cb8747134a18448b99187232e17d41d38c4e934b17d464e499f978214a45d5479798de336c688879719e51d1e29587468e3b137438e496f8a4236d24b2c7a9009525861e383c1076a455a3d3c53319b51e6e32f83268e03012c2898db486cb144c22e8049008a1232025c04b17320d9402585f715450d961b2804b0bea17cc64545899b1a1e6a206c36d133d0d96341840d0d0d0c860c582a08097012c3d3842106ca0c84214870115ca16246d783f712de25944e089a9085a292c00f801906de0d840f5837b05a608541028a47217e431c8598583138d1c063d38365064236d4206851d0e011e9e0258365064229ac4e78961063210843d3496192ca18044e047a788520fdc5728a4b003e00641b082d3040a01a43d389b512c2269450585330a562bc466f49cf939e0c645814a6b80960d942148db5081a0fdc2108a4b003e00641b68361059e080c0348b030f4e26d44b089a5141614cc2958cdf0cde267e4cf84e50975282e862916722b63c040f483b3145926961bd837918a525866898c9f18f214ac6c947a799fe17fc64b4701941627022b8c68b17ea15322b2c4d106f211c21b2c32106ca1c0418c85f312c10d96190804b1b6a10341b2851d13491036291840c86cb10a41eb83f7085a0dbc5238c110be617d464a8c9b193a14ac33383650fae0caa1b2c56508ae1e043d387bf17662ac42ef432b8c22199c345432186420d940258a6b01ba0cac54e85890ae218041eb8a928ae3344c67f83d70ae231e2549cab3156e15c4549432b9a5218045644321809605d420683f7003a10842168bdf06560d9400c810702da0d8458189b501ba292c1678b250642304c5c4837b1fea3fc43448fe89827482c6204b039a5217fc6554ab184c62c0a2c4c51b1b690d960ba8365081a16240258683182646ac06e85f307ae17dc5588ab50ae22a42609c17506ca10342f985f715810d96380804b07ee0dbc00e842d084205d421483d717be0cac13185f3148e30442fa8c9506ca3272608c5f30bea328a607c66f0cc5155e28d85569607055416f832c865705b4195458982ea16242068b0286570cfc1954c078a5a1a2a601c5650c224822551c5f315450d3e169834e963f1bf437b86f50cd211542968b1e965b194c33b49a389ca19bc33d48bf81b622fa4b0c5f712c1012e4d1804a94d729ac3008b2c8aaf113c2ab4c01889e18f2581c5f316052fde0f58a7697eb10dc5f4c6050c792f9e02080929673195433b492386da248a59bc1550a152c2e2e88676960717dc534404b80962bee3808a9d95f618042ff8a9c95f72af43018c9e95e714443434ae5884210b4525879da41e18f2380c5f50be617dc54c464b8f361e7438086f505ee192c23a4a4f8be62b6a525c4212431012e525804b0be617fc5c44a4b978a012c2fa8b84948f172c59c4a0b8bfe26a24dcc2cf0c8926d659685ff160526962f985f5134916262fa85f315fd012e28a804b2242103602589a3136a36d4206829f05420b3c19f832706560bac2c48202936b1a0c1689227053d26b606e8c04935722cc2f988ac934714546da49918cda16c24c7c4210aad1ea628f8db48f2f184457947478a5a33422c4c01502d9012e619804b0a4602242c492a302e6064a39cc01d00320412398c01904051bce64285f918f1162602583198a4636d2025cc330096098c1eb87470632162437985f30be2330c4e18a4718251bce2f985f11a011626619804b0e8e0c642c491c706321bca38ec66f09751bce13183d7183a05645ee87330df22ecc71445899866012c3a3831918c6342a18cc42d24ea10a413183d7063217cc2c4871d17ea33144d5815917ba1cc437985df0f2e32fa38ec31907ae098c2f98589085a49d421484570e3a27144c782e10e7226fc3cbc5cb0b55) (ReplayFast.packedGroup 6 0x1c5436382c50c062262945c2ab0c5a087405a824f04aa3ccc79885831b9a4bdc389928985920d2c7975287a50e047c08c84a9002a3d0c1db80671c9d4a1e9438e4f02923d0c1d79284a50f0ecc942c4251e814a0e147928184423cc285cc4231e8140462c18359073937de6fb8eff076645926fbc3a7075a3c62533c0450201257646f89598c06246a46cc5ff11b1236e5b08331169523565b18331169912d625584a50cc512c625884b5242d232e46589048287050c75681312021050e0a18df6917322e446a895d01b6256246ac0d701b2299a45cc8db1172037446a4df5827a04c480547a1815e1e844634deb847228a25ffc54b075e11223afc3fb118e17743af8d7707c1285e0238106918f0fec22248b7918e233c06e88b692ab28f451982a092a30d841c448d191a242e41218eb491a308dc11c8ed4919737ac47741b98372232a27ac45717fe13d20dcc8d1037206c44a848d1942e06bc4aa48cb91a2232c0da88b69be7109493e4df19be237d46f94c3b88aa30ec238527f87660e9c781527d8c3e18f293bc3bd22f149ce27684e50a8149c600b801f07113f4633f8af29afb35f47e8526fa3de13ea7e7c6550cbe169a718c5b3077238c27b7c57f1e2105ee0bd8f6e9c1f383c7e74d359a6a19da2bacf310aea3cea936c3ab1d913b1676285dd1dad499e0fb8cc696830074234816b1681499604682a0a4bf47249018045244d49765d185f91751495e6738601155949465dc924d8bf22efa923c5fd14f9016e02d81c4a47f1804532523b852a4b0a91bc549033e070a91ac5f915b548ce47188f501ba22f2473c5ff11cd1ede02487b7071148c612b8354882310449cd4cbb8436096248fc91f197624fa8e1c0b52385489e13b82790401487628f8c30a43337042d8410982122d02864cebd076e4322909c2e705f5483e219842b0691482e026804f00a63a12904c1a1033239e26f0c6811bc1310622a8669022614b42628c40a3db13a424751e98a2214740b651e7808e121a8f2d1e321c711548f4468f8ace1a3a85dc521091941460be81771eb53f762bf91969fb73f6c11f8239045a42c27edcfdb044208c48714fdba176089485c4fd38ba219f25fecc2f17fa33c27b8cfd302f605dc7b84fd39ec205f48284fcf9f9e3cf27e5cfcb1e653f467a18fd102f23f727e6cfcd02f23f627e7cfdb02f23f3a7e5cfcb02f23f4a3bdcf3b1e663cf40e481e786b20ea43bd41e583ce2b6c0f28a7c83cf07a40f38a64a39b00a48e64e8b825a04f40a08e8aa3c3006c07f51d38b2a085a8e7c1dd04f5016e977805aa39b08cc02d42e3a4a60b8a548c5fd0bf22a428e3c0cd0241470600a91c09beb04d46f88df49ebb01d40398f5ca3870aac9188d56a38300741c34e2d833604b4716810ea36701d41528287246546c615282c8805f00bc03f49a1934216fc4e441bd816606f2549ca9d152546660eb821491770bd409a817d1175041601c8104a32f2d3c1cc9187801600443bb47cf875e1f3a8b9c5fd0bee18528b7c28904b144861f78b40a18f030408e50c581ee0c02861c5290a9d068e02481a304092ce659c82faa1672fd401080e505f926ee3308655097926564aa899517f626ea525ca4b0c3e179a857c61f0bd11f6e37687daa1430fd42845099809236724f6c9ed15c60c0c5b44899816a2262847c04d2771421612392248f5f0d741cb41df84fe09ec0ef85e68d5f06a43d7402d805a1abc0af4bdda10a420424d90068e9f1cb43a742638bd2098c5ee508b82b24cb283acb3702fd414e22a849c9feb0eb48b4498b81ba11da349c2e10d251a46014869113151e6e5f682770f35384e6da83409aaf0aac6ab4a1f8cde3fd2053c089143d02060538080871b144c1c64ddb809e4a220b1c19d02c528260278e128ef7160c3bd8dca80071bfc354805b0006082a3a0c12b1bb60ecc8e58741001e0004504502f859e07dc1304ff589c219ea7f4c1f705f50e1602383849f770ba417e4f6989d204ea7a6c1f723913a0e22b80d908e647d49084e29836a153a710c283054138562f491ad0b6136266df8eff1b123c8a704c6530caa034a659ccb3224e0d2c8464aa39546063a2d0c5a10cc537f60a5825e9bd70cc44764d5f832e064c0618d5e9b6f11941b843dba60a0f6a347c61d0bd1191e323868e88cf19c42334daf9b5e44e20e0c1c104f50c6e198831a9b5f45ac344916e850307441404da3819204626cec361004104460888007245d365e2ee826c9b27198417e4d8d83161a1a6b8c49b1ae1362e5ae852b16bd36261d58f0a9447288c69d8a269acf1914213863e9aa30cc459f4d4b86be2fd269fd36313e134a606686629a4f46146fe91949a1b09ec2f64d0b81d200825fac2e705d2008250ece8f09363c3a397ca1d17e90c76198868f0e5e0c7266fc4590a66483266bc14b031d33360448d88998f03bc1804cbf8662414c18e4b4586622d12659c345068e420a5faccaf0a6632ca48fcbf5126214cc495490f921e247a65dc939197314a44974a418a5a14ac5204c73997a33842638c72996f359c121823f045a3b1a658ca6b13c52ba606280c70cc5287e291841c93db27b45748a1e995b19fc8d74cab8a562b22654c42b2385328e8198e83076640ba64fc119097d06466a981909937195433c4c9786be0e9212dc25f0efa096a64ac45708aa)) (q (ReplayFast.packedGroup 6 0x1dec0e38f3303ae166c79a8f4700ea0ac431493170d8618542ee8d2c838f1dec0e38d9780ee34b62148f3e838f0ad40279303038e4af497b82108ef7066c797462f843a09343178f46876b0a4c2e2400f9e66072479e8dcb0dfe1c0c97b924523961d3400783b51e8a124c24d92b2876b3ccc79e81c91b961bfc8e592f7056a048c0288f2f084a3d04981839b1e8605243e792d51e550e6e9818f331e7a07246e587030d8e3cbc3bd8bff0c5a18a479b89931e8d003e15a858300a23cbc808839d07363cec005800f007a0ed47a284251e824c0c1d793170f9e3d0a1dac1231e5e067c71a92bd1e5602c40a480691e6e3d0c12b83b51e8d079e12b806d084e3d244c98f3b25363cc41348f330392079c3a8c4231e79079e2128f452502079c6e58f430e0605243a68f2b09364042360c257049616aa02ed29d07664c0c02982b100ea48bc351875100ba160c7998a331e6200a4360805e80bb01d4158805326061afc3a6922f0d460ecc02e475180a64c0c35f874d245e1a8c1d9857900bb4f74975839b000a3cac2488d2d00b909be981805313263cbc79d819f074e4aea0adc34326063cbc0cf925b246d020e12682d9050a1814721838f1aaa10ac1368f3f277e1d149678d771b2e16649618f35056217743a8808304de0c540ad8f2d0a064862961c42b1e7e4efc3a686ad07664c0c1498f3100524c326cbca3d042e1c2679a81c70d4f0ac46cb426da60615e49858e4f07664b0c799824d146628f410b82d91e623cd4219842b038e0a140148f491e7e0ac42ee826d0e121a9c986c23700bd4b0e2c192c2a6173cbc984c2c7260f10ac79f5305895a3caa981c0b31e5d09f60e8829304f94bf600c8066a5f702ac79752f983ba0a0a30cc2ab0c314bd67248f2ea5e7166c10b52ef8262393a09fcf43027e3cba976c13d1e5d4bae24d839aa5cf0a4c16c46198c560b22298c2b5045e10bc21184290c323d147a08f3f079602bc0b0853108914b8e2198f44812f4b8c79a80970846109c2108f3d1e923cfc2bd92e71c9e4664731821d255e3cc2973c24b23314b8e15892e1884e3d225f7c21500360472360ca330b8b08dc798444580520f2c8b986ad0d8e1aac36080af0c5e3d24314857b088a17fc2e2462f80520f2c8b986ad0d8e02bc2168f3f0c5e2fba91bc0af027a48da557c21d086e093c12682491c9e3cdc5578f31005210c479e83b322e61aa435984331e5e3d1409e819f069615240e152df8496093c79b87131e8d4b7611082311e664b6e1348f36a5af1bfc97b91cb25ab4af4003810ea5a31f2479852cd8afe15f479e811788623d22004c0070012045a237c62d08dd34a609080cb1a514b2e091812b02323caa956c49109364ab2964c5d505054b1e1dd8a20a50308743e492808ebb00ec94041118ec21d7494a8110a56b087494d8f311132088479948998b36138a305c54918c114160ce82a9245d0ff62828f2c858f014c03b80b30c160e9c1d792c11e763d0c7a2803d13263cdc8e987cf245e1b9c3878899257e10fc1a582c9058e089411882851e660ff479847cf833606647958f2d029212a4064811a8c1702cc02980770c163cdc8e992b50ec24af40cf819b03323d147958f2d01921f3c5ff88c79e8605249a147cf8c5a4b0a305c0b3132635946ee860b033606647958f2d02923d0c3e78761256e1ebc2488d528c174b1c7a289931aca3cec059835d00a601dc96483990e8a4adc6bb8761257a0f84463860b25854b2621b83d7132610646b282570af24a6c0348a211e62005c11082171e654b1e4c98d65016615242218761256e1ebc24d84931e563d0c0a48ddca56b4adc059805300ee474c9638f45033e1524917875d25694b1e95b87af09224b1c0cd81991e56354c79652c7a58e4a6c79852c780a601dc1a5823123864b0a44cc42f1e7a01b444c92c388663d22960c07707623d1c1d38f3b13263cdc8e98f2f0166014c0cf8549245e1b9c96051d3854a0a9c1558f351e663d240eb824f23a54b0614b92bf82464ae61a581c2a56b110c3d78d650936124c14b92b39e564ac60a48f42850f0e642bf8f46816b3cdc11980b505564a343168a3d058a0a1c79a4d599ab21122957c029151d4ab60908f2aa51710b479f421f843e40442c1874b248a37328b9c0af00bd35d605a86310891226694588991c9d35661d993dd277e0e6c8b98f3f0a5e4a423abc57b06ba17743a88d750eae126c24992b71e563d0c6ac83ab07723cec7278149052d1c36158826d0e1a1852955c12d1e5d386e03a8e1aa553067c953c4251e894a9603b84211e7d08a6114821f044e3d1c798929b1c9d474611291d0a547160c95b92f7073200446e551d1856a160c797834b1aae4744107519b8766466a950c0b11e5d4a7e7a2929d833e3cba0b0c07702c105760ae8f2aa52f3554343529383323cba8b9c35d1e7e002c15580b500a61afc36392910c5a1ec66dd8f2e8e2708fc31682ab016a1c4c162857b25261ec48b952938c5a0aac05a8713058a15ec1d8872b0c0217121fec24707f91c4e2bd83b1055618b405a87130e1e1c5c95b87290d8e35641cd861908920d742968f3f252310ac7a2528d9e6e18b410e80b5076622647a3928d251f1d2c3558d59000a017a946c57b0b8f1b042e34899855602d410e83b323363ccc31682491e6200a402f86ab0d5a) (q (ReplayFast.packedGroup 6 0x3d24069857b0af23d1c12682168343025c79e80b700de3cac35786d10e9a002479981a90936004c00d92e900160e742bc821a8013025c79e81a11e92160c0378f2b0352126c00980b701a6002497441a1835a068479741ad80ee4a2a0d0c4b500de3cac0d480971e7a126c00980b7025a2fca09fc58304522d3c8c3839c815b02b47a484b5015a3d240378f2b034201cc04b8f3d009e004c2168433084e1afc79f8f451e821d341ae849b055e0e5a056c0971e7a02b4799858301a604fa0b1d3bf1e7d04fe04b8f3d00de3cac0d0801300e6013c35f874d262e49140568f330b0602dc6ed876f042208a400881c91e6e0e647988059050d034e04b8f3d00de3cac05b93031e8210942108f45150e3cfa056c0ad0036086a056c01b015a0852064d2ab1bb502b60d68f3702aa058c0378f2b034201cc04b8f3d009e004c05680c9027e0924727922f1e621a8c09891cc815b12c410e81ad1e6e0554069816300de3cac0d08073012e3cf40278013015a4c5c7a487150b2a3d1c31882c906860cfa0d6c15502c601bc79581a100e6025c79e8013003606b47a082151cc602b41258f311e9218bc72741ad82aa058c03980971e7a01bc7958013084a109c7a280c91ae2079c6f84163812e01bc00d92a1096a3cdc60480c881a7006c0698f4702c64a840d6416381a63d1c00d8163035b302479b416380de3cac79c80971e7a06840098073016e4ba424d8f45035a3cd40b18315241e49d20b1c06f1e5601cc0278162835b01bc7958073009e0c5c0b1c1631e5d034e037809702aa16cc06484b51e560684039804f002602dc066d2f123961112064ce091f9e169c32e80d281772d4c7964097885e3d140378f2b0352108c7a09303016e004c2148f3f00ee376c091801500ce4bba037c06f1e6605940378f33019a025c79a805101923cb40398013035a3cf4217842908623d1479f8f49034a13cc2ee86bf01760f8a0d6c1ad1e8201bc79980cd012e3cd402880c91e5a01cc00985311e9210cc2168f451e7e0694279835d0d7e02ec2ed83e48a6307340648f2d002600546e585830e06386c3a681a50a7e3d141ae9306835b033404b8f3500de3ccc0648f2d0026108c21384251e7a3d247a28583034a386a066c06f1e6603240669303096a3d0421284210a1e05940d68409a5f6393a0d6cf2d26063d042108f3f084a3d1427984231e923cbc0c780b11e6e06b40f385aa835b3cbc0588f371e664c0c7a084231e7a160c4db8a4d035a094449a800f1e6105961148f3704564a0c727409781923cb4949806f1e6601440648f2d00e6004c00a8d5525e24c5c95e86bf0db2491436192b70176025c7a48531085210ac2108f3d1e8a3d042c1853f00220d646e58f3b043a08a479b81650baa266430a8f470c4a264c16e815b1c9d059605b801d00360a0c18a816509e210241fb453f87324f741d78e4f2562019a298c0c91e5a01cc009806f1e66014497886d90d7e02ec04b8f49257a4adc05b801b1e7e14c414183151b563d142178f3d0b060d7494383988a633cfc7a480730026014435f80bb257a4adc98b86c30baa0f8c2798f45085e109479e8f410b060d7430a839908760f821f1c01d002a0f941f1835b07f20e1c79d4097816e006c2188433085a3cf47a28f3f09e636ac1ae8096896b4c0c258c4271e810a1e1478e4e815b087496f8e4f251a0ecc12686990af63d1a037c0cd0196006c6aa821b00de3cf42cf85a50cc501be6aa80cd0196006c10d809b1e9215e410a80c91e5a004c1c7813f1c9e02b403781a51e8a10ac2128f3f1e820a1c94640ad816e006c98180ad1e823cdc2108425049a3cfc7a28f4706ba13cc1dc83990eae1d1479a92691aee36ac04bc3e5062a4b22037cd55013604fc7278053043a15e4039806f012d04fe7a48053071e087403986c1049e3cbc79b8f4703320d2c05893170e2a186204bc69924f20ee40148f4704923cc2037cd550af201cc091811f0ce2198c2c88f4707721a640d28f45095204fa009c06f012e3d2400d80130c42086a222d2ab021d0a1e79e821b042a398c2bc821d0d8209347988e4f255e3d1a04bc2ab1e6e18141438f3d0026006c10d82151cc60874360824d1e62393c7a3809707bf11147a042879a5a0f5c03780130036086c6ae834880df004c05b801b050e3d2415b82b105563ce479a8f3724ea3934191831505263cb47988215043a09341258f471c9e025c0148f41079611148b98f3d0d4610bc214806f1e8a36ac79f42878026006c143821a855f0ecc9608e4e850f10c479e842d1e7e0d742198f45084e3d0400980b7003a00546aa85790b2a3d1c1d883990e8a49a4143831505da36ac04d80d11e590a1e00d82831e6a0abc1a08f38813b398c798409b8b3a1682009cf3305663ce41a082b51e9210b479f84311e7a0d742198f4503b63d041568f35054e3cdc1598f39013a026c05b801d002a0c5417683231e5a13cc6d586d70db64adc05d83e507be175479d8e1d1e62072400980291c9e264c960828683b70ad497041d98a6235542588f4503b2076c25a8f4303ae005c7a48f35056201d498184291e7e17bc2ee85351c9e093c03445358a8a01341e48c710a7e28346438c6b089214d434f4531803e0e92105c57d056a08bc10587030d8e1b2c29841c78036071c79583a30241071e9818579009e) (ReplayFast.packedGroup 6 0x4a840058f471e5e4a942138f490c560aac097870f255248ba027c21d1e5e0434799834b02223cac0cd812d009e068479e404f80163d1c31892a11e5e013c0e186ef0e2a46c430c8f3523523d22027cf2f0a92013a0d0cf2f02223cac096819b06964a840058f470e263d240d0854925c506861d881c30de235d2088c0090232072c797810d1e660d2c1238f3100163d1c31892a1043a048c0a48f43078e044479e8bff0ec21d8c393872b0e2a0c4c2e481eb059504460058f471e860f1c21b8f2f085e3d142ae819f086221b443591c31e9104360058f470c6208747978009054e043479581cb02223cf409787170d8e374c7a183c71b761e947a24141895a046a097d2a12511044615383b10afe35d43b092b725ee1f12086c2a7254208740058f471e5e066c0868f3d07623f72086cf2f03360a9c028800b1e8e18c4950821d1b2e4dda027c42f1e89002e797800b1e56013c0cd81411e824c0c0868257049e095479b8f331e6204b48e981e6821b04347a4811108623cf2088c10d1e9205047a08f2f058e4a2a086c1a11e6e474c0a08f4126063cbc0058f2b0336013c31681d71e7a04347a1812f17fe125c088410d9e7a05047a0810d0199075e0a08f4103423cdc8e993031e5e002c795819b009e04b41a5842f1e8a15240ee86ef0dce1c549178d5700ea089479a91991e65068679781411e824c0c0058f2b0336013c0d08f49051e01b40968f31029e075c79e88991e660ad40f3d2d70411075e0a08f41071e043496e800e834305047a08f2f086210b479e82c71e7d05060a081e71e6d050621191d32542109c7a4800b1e563cbc09684251e8a066c79e81d70936005c01e8a091e7640441ac8f33073a093c9a5400b834212440058f412536109c7988f4902823d0c0a484ad1bba01b414b8f3d1e6e093c79d821f1e6505060058f4108463cbc0d0800b1e8210947a285470282124479e81d7007a3cec6e783a90e921adc26c41dda5424ae20ebc4271e924a6c798806700d20874127800e82bb4aa4797400b83423cbc005819f1e8a12dc9848f3c80170574005929082bb06847978f3f058e3cf4256815d1e85002e293800b1e6e264c79d8257039610dc0d0842d1e92075c25686cd1e86157444c83bb144e1d7479941d78a4e002c79b89931e76095c0e59303086e06842488f3d074e0d641cb8749256e1ae43b0853b08921834307806d04de05242ae886c83430024090415d9e7e10dc0058f3704ae264c79d84191aca4ad4963400b8396474c7979303086e00240058f3d069605740a4842f0aba04847978d550696048c0e186e723a60ae425c84b3034248bc0288f33049e37020d0c07500e6216c79a8f2d16a60d320aecf2f260610dc004811b095a12dc7a1855d02821fc43f7925880173cbc1638f3f0012057479d803d1b3a014c9818d550696002c1d78f43029247646e3811b1e62087425784a72366077479a400b9e5e0d2c02981cb23a64c0c00481a1001648bc3738beb0385072e79780090a92152c4638f4483433cbc1a582c71e7e00240ae8f3b007a0d8402991d303424adc1cb81ad892204820d0d30300121bac3b092bd0386110c436812302820fe408d8a631e850576004815d029204620aec3a71e5e0b1c79f93031e86152c0a0834b02ba070c79986eb044a4a8c2168f4882bb0e9c797834b0572093c0ae8231210a3cc20aec355141d043696f810d256e487c79d815d0af2138a0aec3a70f3d04360868f2f058e3cfc96d86eb1e5e0524795819b0246014c981800905560d2c95f92bd03761524039817507fa3d12086d2df00d9033679e8f33054e014c981800923a23d2421684331e7e3d1403b835d055e0332069cf49085a3cfc2198f45055e0d7403b8053260600240eb8f35054a033694e92bd256e4ab41cb40c99e6e18c4950843108523d2479f821b039e075c7988f35046a1c4205bc3cb009a01dc155846f211e3594011835f004102b62178f45260635545198f31005210c42148f491e7e02b47a383cb047618a402f87a10d5a3cec363835f089215147a183a5094a12ac90b821a815b09340ec92f28137090c11b8f471e621654519409786d6179a037c15d1c9d004e382860500de3cd42ee80131e7a166c6e28f3103963cdc126821703b242e2037c06f1e6e09348cc406fa542468c93180771aaa15e42cd85910b323cf4029835d073a48bc2488d291c21004e38285dd0026072c79882492449004e390835d0bba0f843948f3724c215e42fd86148023067c5a3400980123d14069806f1e561dec0378f2b002602dc0088f49035a0322008c09b1e6600247a280971e7a01bc795804f002602dc2c183e3257a376c3b792b725ee048c11482111e6e00440e4842507323cc47a083b30142393a04dc0ad1e5a0344067801b1aaa026c06681a100123d1406980971e7a01bc79584451c9e1d0479740cd834201bc7958287019a3d2422292ee819b01bc7958287021a00247a280d3009e004c05b81ad01990a1e0d080ad1e5a0344067801b1aaa0a1c727844501373d2404d821a888b025c79e801b25be0852143c0971e7a01bc79581a100123d14069801300360f8c3bd828687c700247a28077260d0a1e02786bf0bb21d34002821b0af24f720d0c009250a3d12069d303250900260048f33012e3cf400d81a126064a847a08f37084e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cdc02e800b1c9e0134217842908623d1479f8f490d4e056c9a340bf813a017c7a08f3700ba01447a3800b1c9e4b9c6d884290c4a3cec79f802b80560efc3d0408380be3d0479b805d001e020a04ec05f1e823cdc02e800f00a23d1c10e8253049a3cc4799808381061a8c9358dcd022d020e0058e4f00524c0c004917326b60f24091813102223d0a02fcf370846017679e800f00a23d1c02f929702c2020c097935f05ba3d247a0862500ba3ccc7218a4712a90176142800b1c9e0ad405f82231e620a4c79a805d039a0502041c00f0016393c1a180831e663cbc0b18f4102ca3d24219809d1e8a04343a441658016393c15a822b017d058e0058e4f1e5e02ac0268009084e109421081db1e923d1479f819f00ee4af495b92ad1ae502fe0058e4f2606466a04ec00b1c9e109c21681631e81020e0b082d100a2003c02f8f4712aa16547a4809d01063d04797800b1c9e02ac09e8a6d1e76103c22880bb8a320e0a041c16100a23d1c0058e4f01063d1402e83b51e6902760288f470b2a3d240b082d1050a003c02f800b1c9e02747a080831e8a017405d409d88423cfc04e80be82c30144007805f1e8e002c72787df05b23d24312863b1e824c0c1d981610d3a2a2c6e58f331cc63cc4014809b0d461ab493186c7277e112479f842b1e8a152479741618016393c0b28f331cc617120a0c70d1e8a1774983410d8d6648da05fc0bf0d461c1410a91990e1102fe00592f51c9d017e7a3800b1c9e0874129824d1e623ccc014805f1e92373493586a325e9026e1d9917280bf002c72780290012109c2198f411e8a4ab4544400f80be3ccc05f809b1e82003c79e800b1c9e0134217842908623d1479f8f4900ee0ad40ad400f80a2017c799800f01363d0416983430016393c7a382531e6200a410e83b304da45cc7a286a90d6648dc79740bf8016393c0288f47001e094c7988029043a017c799809b1e824c0c0a082db050a058479e85830b0a16041d9826d1e9245cc0868f45085a1a8c3528f3f24c61c8434d807706ba1ebc0f686910932126c178864d017e17cc27983e482c33d04981800b1c9e00a421784311e8a3d2415a81a11e864a740b08e1f1e55068601483c9034217e4086416188523cfc03b842f1e8a002c727804d00124a7425693cf24f10506981800b1c9e094c7988029043a013400486250c6e3d2415a85831e7a10a42178f3f1e8a01dc0d08f43253a49e470f812302230504795400f80be3ccc0288f47022204bc7a485831e7a42e40288f47022204bc7a4805f1e66160c79e84291e7e01dc15a800b1c9e0134004930302c20b5421782931e8a3cc41118029253a003c93c41a18792151442f917282c34c0c0288f47022204bc7a4805f1e66160c79e857908523cfc03b82b50016393c79a81cd0bba058479d835f074a10bc16a8f45050a17ac35385350e163d0c6de930482c30efc1ad87bd0ebd04be31b82dc8223017c79980511e8e044431b863b1e923d0415a85831e7a002c727804d085210bc79f8f4500ee056a088c0510af2174c7a3410d84460724014917303de027e35d86aa8137109c7a485830ea1017e2bc80511e8e093402f83d91e81017e2bc80511e8e093451e8f3500be3d2404f8f3d0016393c72183b300ba3d1421585ed1e7e17740058e4f14663cc412682371459017e12689550fbd01460058e4f00a215e402f809b1e6628cc798809f1e7a15ec7a4842707bd027e005812f1c9d026e96680518016393c12180511e92026c04f8f328137026c0288f490016393c0868f3d1cc63cc497d8110821b002421183a11e82043401181c7004104360058e4f08463d041e5862922e6171c355409b8016393c0868f3314663cc404d81111e7a04be21180ad1e8104460058e4f00522a3c79f842107bd04360288f49013f0ad40058e4f0136027c79e8423085e10a47a08f451e7e18a41e58161041606940d581cd1e5a3ce479a83231ad60724798409f8772375204dc00b0811017e0058e4f045e08ec7998a331e6101462138f410016393c2168f3f08623cf49df874d0d5a0f2c98180511e66027404d805e813b002c7278029013901460058e4f001208bc030800fa5963cba005c0511e7a003c005809f1e8d02ee8cc8f3480a3045c0058f4700a23cf4007809fa43e3cec1d5800f243e002c7a387c91e6215d46f54051801e002c7a3842308523d0479f80511e6e0a3c90f8f3b083235942ba83bd189d01462148f3f00ee3cbc2178f45033e108c7a0854900163d1c31493030c0a003c15c82ab0c8601444058447243e3592028c00f00163d1c11a92d0801f01449818f410846003a027cdd102e5003e79e821d009e3cdc1288f3104963ccc0058f4700a24c0c7a084271e9215f46e687030e9a002421084251e7e3d146b98db309223cac007811a80a3013c79b824b1e66002c7a38f2f0012014404f81db056a0acc1568f411e923ce479a8431085a10cc9668f3d1e7e3d141d8835d0a920e643a486b9255a14dc27980ba80a3002c7a3804f1e6e092c799821d1e5e01447a48427086210cc7a08f3d1e8a0ec42bf819f232d01460058f47009e3cdc1258f3300a20944798821d1e5e15f46e692f7021a4af40cf8f45084a1f3c2178f4107363d0a086cf471e6615f4302807710723cfc21485aa809f013c7a084231e7a013c7a0821d00a6) (ReplayFast.packedGroup 6 0xd9478e8ff522f91696147814c8b47436c1158ee28b4347e432a8da08b3f473c2f6436599060d9478742238ac6170411141ad835a2c241ba8afe8b3b179c47444b1956212c458c45998d1245222cac07b000916161d592768b0345b48c083a7232115d64c580dd0769152e03880771ec902f605e80b1069638b21bec6c90d620df22a3d1790c5a44b22a2c07500e201dc7c5453f8a7e126c24a91408a7f450c24b91508a770e5c2454537868e0d2c81245358d02198c235c46b08d200820e5cd9903963d4420190408a6308dc72444f7983e3872111c6d30daa1bb42bb83d30446162a271c061085a2fb226ccd1519ce14b469544bf943a3c9225cd2091d26066c73b44b783ee0c0225acc51191a0de464e44b396e62eec1c98ba0881b158c0f4840c89632ca42998b10895f1e9c68b44ad8a5614a463344ab8ada15bc1cb44a7a2ea44742ee9162894b038c0c74499a4060cea248c0cd118a0374475446f88de063a027c04f031d11be6e89238889301d40388f88888f02ac0518f72888b146c227841a8887124c24a90288837106c7208416881b16e42bb440989961164294878a87fb06c42698e8287d747bc605431b8bf22e52040c08125324b120fcc7870df21c1c3ee831a83e307c40fc802087d3028c6c1431b8c8e0c6a1f1c44f0c890f7e5e385f317a10f6648d85f912390ed66c282f68747236c5e440cb819604821cec6550cb6198497c416b82d61432067c0cf02e10e6e22c853309390e6664885ff19d10e5e07380f500410dde2638b1e839f17440e7436b8cd2301a1b2c3b124fd0d761f58b408477146411d41438a36050a1adc51f18b50b2e33f884a85930b4414e4145828a1e62163c0711eb90b161b3840c855f0d7c1b4848c8557317c636852d18d10a9621885e6850f146c2af40138186062400940ad815a37dc1db83af07523bf2056c0ad050e0f0c1dd8f08850f455c1e48ef8815b02b48ac426f8ca2197c32b816484db14b46f442498cde308a123c15909ed09061bc91e48477139c2444235a38e1f3424442338a3a351a114c51b089e157a056c0ad22f1089e340845d06ca1eca10fc0dd02fd084e1108db9249e3de2108c5670ad60a0a084c3ef021211ac0808047007e226a105c90f1606316449084cf195d030625f80c1193d078613c81e084130b8417b41ef99360bea0f3c4e70cf907762318c1a83b70cc4089415da67e07fa0adc15d02b507660c9819725fe1a1a095c12b033609c20ebc5b7072646120e7c2cf0c7d073677e83ff1df5072e6cc9030834b06940d48a36838f23c41848b54837b005c00d8100835b2be40d5caf506f62bda0d4c377034a0dd451441a59f2a0dda070c137037a492407041a1818605b2046c03f01190646174811c82cb22c41d24163968a2d6a0b0c52b1829057611688d082b7234411582211d85050e32786868283007c13d413f82961d92035c01b002a080201dc03b00d504be13b82a0822303e4088411997ea0bfa08bc3811c7d04460fe8c24821b14642af40d3803a006407f40cd819a036406d8970819b26bc06b8b0c819303247e481391d11032609481311cdd03162948cf0817f334c2968cf4816f33e46098d0e816b02d480981311d5d02d609e812d1d1902b66fb83bf1e150276745814281372ee4041c60114f501be0c8814c80c309dc2f6405f87de17b202ec1fd01fa0bfa028c2fb0602031401f818d011a147c080402388521062007c623001710b42f6400987d20d22002c0091e7a0014217929e800b002c727804d001e4a840028f33054e002479e84291e7e089c5a3870f00463d042188f490c5a0b241a18051067e3ce2028c00f000a3ccc15392a10016393c02680091e7a10a479f8b470e1e008c7a084311e9218b46eb40238ea200260118f4102ba002402881ad00463d0400780051e660a9c950813f25c1014600780051e66002c0374023871e003c00280cc802713fc0b64005801e002c72780051e82108479f80231e7a08f40094023800a42e2009c0051e824a9c0028f41001e002c727801307723d1c2138f49253a0aac1ae80772542002c727804d00124af495b8023255a0e72011c2ab2542002c727804d168e1a8c2bc8d791e624bb48e6401380ee00147a0800f2542002c72780231e8e109c7a482ab00261a648478579005235e479840138016393c00481a91e56004c08c86a302460182011c00f2542002c72784271e9215ec31585c7251d001600782b9000a3d1c01180c91e7a1c4c069821a8047002c7278f470796003c3188241086e4a8415c800900463cf42d1842f08520e8c7a486431e8a3cfc51782130242020c05b40238af2002c72783cb001e18c43898f49086610b47a28f3f277e4adc3b087b0800b003c15c800b1c9e014479e805d0af216547a4928d055618b402f823d2542002c727809b0046001401493dd1e621d2c0e7871504020a14162405f8c5a002c72783b325421a8c35692630d8e356202ec0511e7a003c15c800b1c9e35e479880290466026c3558715016a0174069821680bb014479e800f057235e4798800b1c9e08cc014809b0d561c5405a8aaf1e9101462cd843103b2086a007c00b1c9e3cdc0288f4700ba017c7a0800f1e66166c056408383523caa007c00b1c9e08ac79b800f01063cc405f8f351c321bec96781cd055a01d404e805f1e82)) (q (ReplayFast.packedGroup 6 0xd5420a82f9118e4b9c16c81f503fa14e42c692410cc614d48d38ee88a730d54463841501ca29b417c85388d6317c452b453985b207f40fa866d244a14e432b86b101bd14e633688b08063482c51284b915ea2bfc54881cd074e00c471585389163008463188b114b1105617e80cb02990a7e1c18687082a0a7a536c8c70ba528c6115864d8c9a0efc1d990ee8c9b193487d4a259cae39741d38e58944728c45118a24941b28345364aff9d8a3b3212fc21b04bd2be661981a095e70c0401c87d08b5f2a3457a83ab15e50d962d7836495eb3b6478285dd1df52afe0988abf19452bce7838f110bba3b6a573cdff19452afe1df83ad20752a2e18986b50d5239241f48a8a838712e4189872324f62a2454a80a503852ac6023804906012abe1f48aaf077e0f2c7d34aaf9f820f147d14aad83de052c1804a959ca2189e3138e5295233c7c78985dd1dbd289e5138a8f87960ee47d54a27944e0ecc7e04a8d9e2e3b8c2ee8f28918f231c3cb4a8b9eee0ecc7b94a899cf2189c749441f9b7e107a513d18922ee177488f49718a7a0f741d3840a917f1df403380fd060115ae241837f12e115a645f8c3480774c0401d8300818b0b949018569144d02de06280b68ad3197c2b4856a950f38741aa4a818cd2300a536cae71911299e1aa84ed03de0a3c71b4a6381aa480a530c52d13a102de6708d1f0a6602da062cc13018a02da52cc5b12432398c6cf4a578be62962526c2fb05fa01148df4a4598ca31746438d3b18e128f66158796945f34746778ccb1a7634c2516c121029928a6903843f0bf223a46608ce51866350c67f872d0a523032202c451084610141b84a09887628223d5c0470f5600740804a2788f6198a468c8d10601288663f8c86943b050c33b4a0986ea03641ea874f08ed155e2278ca90aad27063008a74814f47dc71d80d5014d26de92a8993054504660fa8118933306841964971917e0bf24b4ca570bf229824aacbf505f5252615d8aac857b0af4546492588722c12361c8fd092317fc47940cd89220334492429d859e0a7235cc6b90d8625a2487c5f317950a7614e82a3234645ba1b4c3a506d2121a45fc661117d1a6e172869a873719a41cd474181561d02475c44f237914c601485308a9701cc2a5435b88be0d6a005c00b0bd12396026927880b702ac02d41a987f206a2282c0b10a090b1633782c491b70f7c2fc85f11789235607d82fd0cb6241a468c0470fa123368638fbb023909667a682cd04b1231e7f48f4d03ee0b341ce829c918b17e45e446a7a28a3bd41d6913a810f07dc25b8fe905ce0a6c3e880871c410a6e14186a684b307dc14e92751fd207dc12c8289073a0a6a461c65f0caa19841b8842d0b611d761bc8b7c8ad715ac3ae48bf85ce0e5c08b8bf490d72fd4435489988be30d2047c437199901be0378523011d029e1b980a6811f023c551486ba166006c61a474d8e9a217e14c808e90171f54474469b8d36480a3f7c1fb1add1f7e8f189b28aa306c42a847cf8c1234923e2c747095d1c2e172870b24051ef646a8bce82f73f2c828817b209902fe05f852b164d10068e482e508011ece169826184c2391412f47b18f5e07ec0f986908f5f0bec18080f917e91a465fa869105f91e9e3d38a7d0be62a023d3c5f70c022f123d2c33f05ca47248ee83268f430bec17e879f80d6299a0dec2e7037916be71885af1df20ef4784477b81862c923b1cd030a5233a23b0cbf50ebb0e5c17e47578cb6212a2d4cc630b511d4657481008e9b01040228196839723340e58a208e972bc452247499186246c03d88de8e8b17cc4a44445980210b4222472b868e153a2f5c01f00320802257c4af19e5077e0ef85ea8e53053c99381508e43113457d410d89d2043238bc45d0a2605ac061850c8e231c54010448f991e1f5a1cbc0fd0e210e0628f83810912121c1bf83968703147c22f91a5072e0e0424746c1853a1b0414f404f802a02140274715a3ce12220b8c0c302e11c4e0858c408e2303ac010470d8bfa2aea1dac45501ba0ed4239470b8eb60bea384c46518dd1ade061810082230b940888c1f02ce1ada382c68115e51c0e2ff8b6a8de30aac295853318c11bbe044852303251b6e33f91aa8db317e45ba4233846634e2053c523014d1b5e5aa8d5116f51b4624082fc8d83010410144018d82477a0c0c18109f50fee09881291ce9072e0e58131039b073420083fb0806396a365c307159d010e02181968d932b3c18288f08d8f019c12e46c38d7222fa0dec1bd05fd1b060b681a100d6309235fcb750bf22de235dc5ff12151ae606e80d911c91ade4ad8bec8d6310a42d846af847a3b220cac60114e1029e04480a7032a0f5c4e046ad8ace3852355c6ab0bf2180454a46ab952231ea353c08905411a7634e8c550bf2313a34fd17122c613cc836469d8bf617fc63d446b88d64284010469b81ca30d2305c49b0c151a661bf921a82df0c8c0b7469181f2342a0e6c1cd1cad19c691685d28c9b0eb48784647805204aa321ce8f027a4052318c131025a3ac20e2d1c91b2906fe11b822b216d02560e28095037d18be1d6909c8c57198409d46198a26311a30ad15521da15fc8a3453f8a7e40b2307c0fb1b2642ea2edc2251d6d17666fa8e028b93126c82545c78a7e40aa2e2c279065916e622e91a68b4f2afc3018ca086cb) (q (ReplayFast.packedGroup 6 0x1bac1f08a8903863c542a48f12837717541b2842908620c4c2f787250e461c9c35a8d4f1aee49ec37586a9155e2a240e68a95097202941f081bb02f23a622c9c451084e391a25fd22d006100ee01d8ecf078643c201dc3c907763b22018c031007622c401841eda1fa43cc1d3910880630d540f682d10b2612fc01845a595ca168e71c867c8b2712fc2d181bd03da000c5f8835505f6472431b827b0b25168e25f81ed00062fc41aa86370f3e480c17e8d6b0b27197c2f444bf83da12fc00186770ca2187c2a245679e4a08ac88745458c7a10842f344bf800612fc0f6453987ea149225fc4bf05f6472432f82e706aa2fc431b827b0bd112fe1aa841517e218dc02280e51ec60e12156c9130bf2245a0f6c2ad05f6195433b85d3055a0bec32a86770cbe000c0f684290b26179a0f6c2ad05f60b9c10a86550cbe000c31085b0813f027c0f644ad84423b4a156c2ad000636541729203008a0404061922706590ab66ca800324060114072895b055a47c492f84a7801e17a2156cd9505ca000c33f85d30ace19b4901925f0cc601143a882ad05b20d52226cf011c7a3c32223c75d170910061b286aa870b256c2f4436d8bda0fb45fa42ad8ace1d6c1b685ec845f45b48b283cb1dfd068675f90cf0766432a051c0470711000e00181c480471aec489400380060d4490183408007008c5fd800305f22fc43d04003804614e42008b390046100469a8bfb080219f4533814700460d44197835525a62fc48ee80d50802048c8f88a330006288c52281a10c7a10c4219842d0a8a028c121822d1d463b2c73e8ecf0c163b4a051c0a304564434880910f20fa408c24d8740834318e421085a28007008c1aa840123e228cc9698bf123ba0114091834305de170c00185c1086218f2051ced51dc63ac472f8e8f097e0ab405289bc80f72964545831300020094391927b151e349c7aa8e351f61000e0d084f1086e18e42128423089a1084905807b06e60e141ab8003014608bc116830b07cb15f47b7430b94a628fc3a58a5e845f2a3425f8ba681473b547698ecb1dae39f457f857b19d5000e05183e5077208bc7158447061608bc354800307d215f47d943e584560c4c39186b524d61aa41f486751f21028e2a280a30772407483c910321f2435c223819b07c9028e2a28f85221e41f488390db2226028c0cf83e58bba0f941588dd880f7129c2d78631173212b42d281a51472255c4f0807b1cad12b67818f0f1e520dd425646319daa49b476544a78c6208ac0d284a707721e5488d44a7894e45748ba858314b518c631883b9078a43ba318d0f7075a44022e1c02306a22fc48ee82f91dd1170613283648b4b17042de8d208803008c20085399b020c0401c8bfb00d1100601185d1080112d625a8ed08a03103c1c144b5a1e60efc884440188020712256c583096910062008e36847b08f4112822b1dcd08f6768823d21bd10061aa84ad080201ac2d244018ce612b402282f906a208040ea83410d0636d48ef84010a02198a256cbf10047008c29c84ad0cee19543be82fa895b14e401184ad04aa2bca29cc8b1004512b601186291b02008a1b1c6310c850d7e3268538804728f401191bb0cf9008e1a88023095900c633b86550f41008e01180310f420a7e358835080630d4401181fd06820b94901810101862a1a011c02306020354018829f09da0d441978a44853f0d44197803109da03542618a2f0bf228a4689426598a60e22011c0310de6008c558838906be0e0c132803109da19dc619922524e6193c32a868705fa103c06a814706a20cbc51785f912d233942e18a59097d09960118ab10062174c1c18389003e0074100870b1866099432d82f90506169414f426587120d84276866d06c60994939873d14a216b2011c8c7006213b433b865505fa03541a88355065e4b4c5128a4506ca008c47448c78f2e174c6ca870b8cda07f4341920305ca03943858c630cc60d5423491a71c39169609085a48d7b46ac1c14629a64e0c02018c8c7132200c431483550cee195417d82fd008a04040618e1d1b29168e2d18a6c8c530d0c4638991006219dc32a82fb05fa011406a91f10172188c0918a6706a20d5419792d3144a1af45138a57192e254413e8a6d151a2a441d88f110c522972536ca8d045a2bfa52bc36508524b9c5468a91077a2bd2513c623141a288c794822d1dad1af6197804501aa188c1778a57144e477435e4a59848608ac88083b32219289e17782930d7b1af464b838906c2289c2d1802515151af61b284290b462abc35e83128b47090c11585a3222617748834a578c46283451182430456444a512c45106822be470e4991807622c66c08aac8de308f411b822b2161195e75d8ebd074e3ae229cc5391d9d00c601881c4895b47241a042ab8de20aac2568c74806300c41aa458d85fa14d632d868680630d444638a6d0a6a00c416c858d0cda07f432b86b185ca0d0232bc2fd02024904574403186a20b64018865705fa032c6f885f1122d195e0fe82f90202030c70e8340806319b433c84ef00620bf432d80cb235637c42f8891d0b1f17fc4a24031852607f4142866d244a4b4c17c8101149a00740618389006210a42c780df15d100c6336867909de264432b86871c7246ac28883f7006228c435845358a6a0d4229ccec9074e3b2a29aca6d0cda) (ReplayFast.packedGroup 6 0x32f427a8cf886db197c1b643c7878e02da1f6c3ed0bd90f9630387ce87c30f842fe85fb0bf22a621f0c5a70bfe180454f43c7878e02fc2da87470ec502fe05f8d090a5233b21e3c29f0b6a12ba14fc0bf1a3501ae2fe86011289000e035800281f31df40338039060101ae32d806b1b020bea001c06b0006264403580f91b02331a07cc7b10032019c035400380d63604035800306020bec01c86550cbe481c30d875080d74c6c07c8bf100d6000c07c8dfb07c20f1c00e801908ca174c14f8c6e87c31ebc0fa81fd0d210f1e03587b103ee0b3400f8c10838b10fc5c540f986aa07141e382d300d60f8417e80f91ec60d4434381891dd10f860018dfb078e01ac17286610caa473c32f8637235e17a457d43c7838a0f1c16c43dd82f60f6e48183cd8bf223f21e3c00304a637ea0bdcabf02f50f0649b85f912650e5e5da85f9175d0d5e2fc8bb880d707141ab806b06a90e162fc89fe80d7000c30d92071b2a0b9490180450202030c27b806a86af0714001866f245a19da152c4c1028e12ea01dc03b09690a662ff8b8c84cb2f7c1948189186101260248264850313cc78b422fa1520ecc85141d383a608bc1e683c1078e3bf2100cd891b7e388c20f40278402009c1d683bf227d080689b8eeb076644d2049c0931d1d076623387090041074e11781d307860eec78e41d39e060f248b440038006074c6c083008007074c00180ef01f2019a0e9c00303a60a04152820106ae13bc1a7835503b20a6416c825306b319dc327884a83b3000c152852303b10d5e2b5860e854b000c152835706aa1474180874d14dd0d5e00180f9054a0d5428e834f10be07621a7c75705f50a9600182010502235427742818cfa07bc0e991b90ce109661bc8af0845f08bc12c83bd077e3c8a12ccf19078a46420e9c1d31c260d420e9c0030402148428e84ef03a50806077841483a719f47e980cf03de000c28e85230a2e148434280e901f20d545f886370c7617ac7b1820108da0e140e983f7072e165c1d242278c3a1ab2062c917121610f44884093a08a0efc81b40279dda0e9c77740038006168445f8027018900c6018893d08762462013c0270cfe000c0498227060105be214816e812748b4049802700060c0433f82279bde07ba049c027000630c4049848508fe033e64d82fc8127000c0138c31012602a633b80a90cf9024e00185a1004e19fc0498d3306ae37848f988cd17e217ac1d280cf0cf202b48e282ab016a23c2067c67f186219cc23c848124060bf432f91cf215d024e04980c5804e000c33f8677019e19f2049c003004e174c33f866d237203146ca4051890230c2013c00301261464013853505f5009e049800304b2009c1a782d30549009e01382590006024c11380510092315c0458556844f096404980270006089c14042a587b634ca140c5eb11d60a046f083f68503037c6994227a5a60d52049c09305f6196c00187d5004e2bea0e5c2fb0602196c6f7417b9c4e2b9c0968e251d09024e12c91f3012602be2e887b2812709648f98625004e000c2d0817b0cfa19e43278655119a02e42f587d505fa0e9407e838701263d8c1c691c507ee0d5c05682ab015e072a0bdc003044e05ea12fc36304be0a92113c25923e6009c2f583a504b2009c1ab800300a219cc11383dd0a820aac2d683e10bd616b43ea83f723e6189410080fd008202e4901828113e602be057863706a902be0578ed3039a3c34793858318a102be11590ff21ea442c882911121b20d64057875e87c3005c0e9847b13190f7633982270bd601444b887d507ee0d5431b83978a8210d21abc63b06a90966013879680a30124241898c804f000c0138050842b28c432b405185f60b9c8e48e2105f6196c2d080510d0d009e5f880270006168412c85d3042a19f2189ca0d14410856001817ba44619dc067c6870153195436840278006009c05481fd03ea1d841b091a509ce341a054c027000607d40fe876106c20d5416881f503fa469421485a104b202a430c82fd1c7e085446183f6815307d421485a104b20e5c21683e708a202a48dd8e630b5502a61eb84810d0e378430b83dd0a7a10ac1d382ab0b5900c621c843f1239009e1aa80030cda19e4013848308fe1632013d2d300060b442d082590cda19e427380311bc215e40fa821501be1a1c062848105fa033c00185a1119a15046f8891f004e02a40bd822b140617cc469417b8832073474f8eaf1ce605dc46040a982f63b4c87a80a91f05009e8858fff1e36009c821403188a2147c2b5841c8007000c33f803106260bec18086550cbe00e445887508627360401841c387da21aa0dec4271c8e21aa03dc38906c200742b685ed04f60404901403186aa00c403d800305a60b340e181bd05f6472432f827b0d9e129a0e1c0310d9e07ec03d82530cee195417e8101003a0e940018ae50db60e0c16682d303861002152c3e51d9615ec76b425f86c604f4098900d0afe40120e1c03104a601ec001867f0b4901ee0e2803103e601ec16985d1038501ee01881f3097e01ec0e1c6cf04bd06ee21482a482df10c42f7407b806207dc355800314ce00c43f784bf10d6164c33e86770caa0bf40a3835106ae1944367824525a607dc0f98123043a17541a182ef03760e0c4a88c9707f2391c61985ed086605bc03d83130e4a1c8c3938d7724f6)))) (q (q (ReplayFast.packedGroup 6 0xf9c3d840f3804603cc07dcfd31616195469b82fd01f6031a079c42d00460f847f481f701e62f6c1c140bd8c1e13bc07982fb05fa07cc0fd80e902c602f43d8416384d6188a079c6610cbe0dc43d840e585b6098203dc163175501e6056825501c9008e079807b00f2008c34d8f4d0006007417284670a2a11a428484331c8e1e9205fc0bf053d06f666785fd155103ce03d807900463d343f7800303861e9203dc023037a097403d40e581e625840729169075e45720dec07900461a6c8fd8f4d000601ec58585d10ca619441c187a5186214942a283f5131103ce079858082032df42ff8b9481e716148b283b122b103961dd83a922f902f63378c8a80f701ec03cc0e503ee07bc0728fe90caa2c2c05e80790c46008c3f7829d10d612dc17381f7055a089c86282df0cb6000c19d84c309ca052c93986870622040416f84c30622188c32f8661067603cc6a5842305c60f7c2fc83e5178903ce0798361081e10d2079c405004d01e605e80230fde039414e886b096e3fa417381f7055a089c86280030caa2c2c06a865f0cc2173c4d489b507ce0e74261814b24e60a8403c83a11f9e0dc4213837301e606f452282a58be62dd20dec33b062602dc0de85bf06b506f677a914d07664512079c9730746042423b87710dca17e42f98185068e312a05ec0230fde039414e886b096e3fa417381f7055a089c0b890c500061954585865f05be198419d83ed037a391c36780f30f1210cc15287cd06ba19ec0a8899306da2a4c05e8c7317260dbc2638b7286df17e466d436d8746042436b831109a217e4639435d8986052c18886bf06760c4c05b85f906b71f145e443139de6450c1d9914a86230e8c08486d70f7a158c2fc80b717fa32543c5429d81ca3fa432a8b0b053a23a2171cef7227a0efc8a742ad89da07ba14ec0230fde03940fb92651fd2197c862886b070603cc1f885e684f7095c15140f38cbe19842f18988817b41a4846902b017a449a072c02301ca03cc12ec4ed1fa503ce01183e101e61e5a084cb9d16b20cc45a140e581ca1e9a080c2ab0626454a07ec21b04b9039601180e501e7042433f830105f603cc33086550cbe0402072c02301fa03940f981fb216503f607e827a81cb0c0417d80e501e60b9c010427b8ada007c68685391861089e1ae90b2821307ec0f981c31a1a15b485941018386167a07ec5a1004502a62888b36810f18044ac40518bf2252a011c0f900a2000c01182e52392480c0fd836f0ef6040203dc2e51fd20f82011c02300f607dc0f7407b804601447e986790c9e0422011c087004612dc0fb87d1003223447f4865b0152000c0288d8f0d9e431c1d2807b01f9072e1ec817b8bf6163a0a0c0eb0745008e028802305fa1954585865b021346ac1f04023810e1eac028802302121744222410980a2008c28d8c310f2d008e02886cf1b1e431c001808706760f8458585d10caa0bec0fd8be7020200741d281090dae03040114109867604240bd86a701821554618814112821d2449683931f2d05062db874481fb0cec1b640eb8bfe17e45c5408780a2021c075862b05f903ae04380510a32000c19d80eb01fa072c2438141070e0d8401986868397198444c414186fe15a2043c4e700a101ee71c817a80a301ec0a08fe905ca03e40548051010e23a20a0c07b1fd2195433c807b096e120429a8fe880f7014403d8fd30f2d01ee03d8051018e1e5a03dc05100f6000c3d2407b80f63f4c02881cb03e607ec3b0814106b62bea0a0c1cb03f6022c24080030eca1a1c19d82c305c60ce4188817912e50426465841506c501ee3cb8051800601ec7f481f7096e198432a865f05d20b9407c80a900a21f444688019007e05043cc809d055a0274465833b0caa19844d48227193e05ec105827b02121142113c3a5085e26ea0a0c003067613bc3cc8141053a089c1b6c6d701820ab214ec42508461302113c419085205ea0a0c451028206ec0bd414188a20cec36b80c112162434062891306f644da060c0c1027a04b474040c1a01204c475240a983ee0a742e6902e80a301ec7f482e50cc20b9c25b80fd0ec20f1c32a80f900060cec1748051015204742a0809d119609ec2c98a9d11f502a61cf80c080a301ec02884b680f702a420e807a818f13bc3378b0a80f7089c0fd846b02820bf40548101018e030c8908a4d03e601ec001836d164a07ec08080c700060cec0ef847904161d9423644798cde03021b6c101018e030c277866f164a077c26084250efa05ec355414185ca2fd40a0836c88d702a41f0841d8ba22b9220ac7bd0b6e0e8a0bdc33b004e05ec46541df886210a40ef42f999662d52054c67f05f21a1c2e880a885f3089c0f981fb0ec24694001841d05f20b9400e84150a2611ac2198e4707c1107e65988ee882b007423342f981f20be420f43c7803a144c1fa816a85f3007408e856d0cfe0be420a866300d619b42a080b5013a0f1c339836288db0274465827a883b089c0f981fb0839119e0b68b24883b1d8420e841f86b60f8220ec7610ada469433f82f9181d089e17d86551616089a13dc541123e4542113c22706021f4401c800305f60b9c16d8c10844f0bec18091c905ce03f432f86550cc219fc13d859f0852089c10d85d10d8d09ee17d830123920b9c07e827b06da0f82035c06b11ad10561fa87168803) (ReplayFast.packedGroup 6 0x10e496c900300fe061c7a7458d843a411c81d83b9208a094c1269019203e14c40e4924b1b9516161d983cb202e094c81e4581830e39722b6c4a90ad704843e6801500dd15a616986be8aaf13c42a044ff89fe15022aac8f1060e27ca2a8c51d1abd153e2768c7d0cfa19b42e944b589a612d229fc27705a20b2436081d509c514e6249849b209106860d090c907920ebc75d4525a1fa125480e4105824601b2061c1970326030c082439597be09fa1bed0e504563baa102d17122761a248ba420183a6108c10041d18a4a0eac1e28ea882bf074410280231ec500d622a86670a5a13141b584050d161f5c3ec87dd0e5a1cd437e8d43093a153c01a815f072a0df2256c429084612b2019c33b00650c4e18983368887110c29f450d9a7e281a15ec2bd13b6285415f8a48857b143415e8c2e8a6b008c8cc81388a4b424c1dc8ea685871a0c19d803307ae0b0c17386168a47133c03d42af855e2862286c2c1129113de97e83a482cf059c1d244f584aa0a8a26fc6890181133600d801504090b8e211843105c512de52a84b7165511360628d7d0752383a118c44d0e3908561188214889b11341d983bf22b512fe295920123ed12ee06e8466896f0c0c61f44b5993247fc8fb44af8a5a0caa1f6c4cb07d912b664b8416894f14b4247c43f08d1121e3b48aea82d714541f7816a865719a419587db18050dde3338c1683b70ddc3ee81da87db337c37b83ec890717f4560447b89a211ea1f2c37707da0f9223dc52d06ee0f946ef87dd0eea1cd4220836b02261cb43c886131a86153c06e8dc288f314b4234446d962630b41818a4288d717f455544698a9a34f457543ed8fba1cd43c883ec86bf13448db40cd917217f4066423184420d7a0dfc231037e12b2123c225226507e6198852b048e05640fc426385c219a40ac84591902422c30287830f0e1cec383856104c5119e69d83471a8110d68ea83930cd610d2178c37905e111961bb87dd19ed116e3628c1c888b475421ac2230ed90abe5098379141d08c60df8ec083e307c437885db1d6907c61188221046e3b1a0b3c0d3055d02162b6816712b607c4042812e883f248c1fb441d8bfe0de457e441986f20fc220ac43f04d91016247836a87eb1d9c39687d30f1e0fb21f8c4d10cce0e4c29691e487db14b4395811285e31db437a86d30aee0bc434b43e788722bc21f2c4d108aa14b490643df89d626a21eec3ef1136343400b808a82ef05dc99643d993d617f44e943c78cb646ba1d0c2f508ed0e7e21985e6873b007c398437f8bf22f521bdd1450b0643aa1b8c43f0aa10d26302834886df480c14e82e513310db62f98ade81ff01143d180fe86cf0b845a841e185d607821b0c22103490d762ff8ada83c315bc0f0435b88be1a62136c66904d90d3e2ff8b0486730b844f742ad84ee2fb431084a684eb0ab413a408792ba021c46c404381da010a189c12d06710c4630185fb15950be6166922085cf01ec36b83930f790b8e16a864085bf17fc3008a72855b17fc30089d6854313344c7427593ba180c51b400b84ea002a14fc4df08b50a76011925e8233046401040418082217a14dc5fb0bf2309a0fbc1f713fd09ae01182170172484a132cb9504c317e45cd425f81d62f1c2fd8b8483ef17fc4fa40bf817e07da12dc601154d09468fa8d9a83f719a43338ce2818b3dc47e68004806300c406241f79a2a17f455a417f835e05fa0f9c5f903b3180454141c39c4e385c1df862e82df368c592401380262c920b1d1dd02730cfc193412984de05ba07dc431084618f2079c4eb1fa503960728e69027a3f5a072c139026a3a9205fc6010bf22ae205ec0bd026a04b47e340bd9fae04a480440b589ce329c6834097823a04ca013d08906964492011c027012e008c0e191aa8047009c011851d186202d40fb8afa816b008c1a78026812f025c05a8fe90f2d02d601387570045025e01382cb0045009e01180270d060b9455991c924061ec47f48d3703e603545ef87990ada025c0b180bd0bce0f5c1b3892308561994079821b01ca17447e982650c7e18f4261832f04a210dc05a891f017e37a44978927139a24e205fc92109ea24c205ac25f017e02d2079c367148d02f6011802705ca3fa48e481f31a6e000c05e80fb043603ca0b1c1690a2e11a41fa850c81f726a4072802700460b9469b8ab309dd03ce16d825a81cb009c172868300461ec47f48bdf0ada039205ec02700460b947f48bdf0f6215b49018d3723922acc341800304a6095407284ef04160cfc05e40e588ca303a05ec799013a107a04bc023004e1ec41728fe917be15b48e481fb03e634dc55986830006025c05e80f301f20392079c9a903b213ba05ec023004e000c19f83190046009c559809708a247241c185cf04aa094c3d882e51fd22f7c2b692031a6e1e643418003085a10c41ee80bd1b6e082c17c402780461ec401180fb004d025e7e98b0b012e031a013c02301e6009c723801f0f2e07dc14d40978caa34da013c02301e6009c0b1809711d1089e2be857b21cd0506329865106e1009e47480f30ada179c228802700460d840a083e124ce03e20a0c3650d39009e228836100060cec1138141004e1a72113c02304aa331c07c40f3886203ca0b1c3670f6103ce001833b02c600cc01191af01e5058e0b180f28387193c58541638046)) (q (ReplayFast.packedGroup 6 0x3f120bdcad5004627e207dcb6307e22d6a074cadb060a2d82043c8fd010e17e4481408781d2240447e808711e2241401788fb049223dc2968df30cee19b447f80fb03ad03a647e808711e2241412488f7005e23ec29686770cda23fc2db832a810f2b94017c02f143a021c01781e701d22874485891b070617e40bd891c820b17e449640e981d20fe401781e7070604140bd85ff122505ee07d817b0c8a0d94167806c82f719dc32785a2820b00bc0bd40e9805e180c2ff88de805f287c01740a985a60f8a017c0a906b2079c8f88003020603a44bb898312f625e44b3839301b600bc7fd85b7130103a6054810517f603a492e417f8bf22e8a074c0a923e204145fd80e902e32f340aac5f9178503a605491f100060d640f3810301d203bc33e86770cca04145fd865309860e4c0178ffb0b762e6c5ea84551b0e1d9c3b887730dca381466f84a10a4e2ed4096851120e900be64b84f708460e94218801f023e086c064802f02620fec1de8e6a820b079c054800301de47c40748359020619dc33286530cfa130c0828add15aa278c2de839300b23fec27b8e74820b0c1c4fc8a0113ee281c6cd839308aa1d9c3b887730dca381466f84a10a4e04144fd410f93aa0c1c53240ef81b2035c56940e986b2000c08186bf021e1b2c5f889f314e20b4c3d983e3051216545b540a986b219f40f386770cda130c329866501d2008c0aa80a900b20c245ad8b5912ea2da45b180ef1b360e4c3b687670daa1bb43b983d31806414c1cd837516ca149c5ae8c1b16ad02a64fc894f140227dc50389f11b360e4c06c87670ee21dcc3729053073605fc29380a913f505560e389f281d303a43648b5481d30554182896715ba2b4c56a839301b2366c3b387710ee61b94829817f0a4e02a40744155959a2d6c5ac897516d22d8c7e2845507261d9c3b887730dca414c1cd84a10a4e2d74082c12d0a22142c0aa821e81df27c42de8b6281d32b54571853315ad030e14480c2814f47cc5858fd30ba21ecc32980c700ce1d9408b409f88ae029a032c06501d2143419f80ef1de2423409e809e81df03a4082809f919203bc19f821300ca03a428690e9013e3bc40a28237211a40ac4f8894f036a27f40d3870502e1069e8348d7f0f2648ec88b409f867e03a40d380e900ca143419f82ef042643a4846809f1f360fa435486b5061d027e9699229217a0a1404f8530846f0cfc0d340e984264c9c074824a82f317e41d140e984260cfc993824504ce01940bc80ef01d2232c04e8cd5023905e611e897304fe3b4411b813d216a232c96981511f02269c0bc905884ff08841158b3d1d7e35ac77083171d3a269c04e815111dd099e993833f042609141a3824ba0f608ac7564245a1d208ac7784065867e2f848e49203008a0194913827c80cb0cfc0d3833f00ca449c10990df0566480c18a82ef047a05146599083204e0674096833504961cda032c33f00ca08940d3ccb313e1019690191c9008a0cfc18a82ef042643a41a282a9048a0cfc10990e9204227c40d3823d066a019439b812304971c9c186424599aa1f32052cde5014908be090814e842746e410c420f94d6238a106c4c7088907362a4905283930c8c14141c38ea61414387419b8bc609fa0ccc0b11b4904e632a8c7c822b0be45ec410f8d7224344ce80d715ed03c64a989e701ae233a06fc51923d902ae0d884b4814b0b9409c40958886171a049c4cf2419016e296878506d500be049802f1cfa15f4748402f87960f14819400d802e4782000c00d04ae00049038e368003003412b82cd0ada05340788569084a10bc00081c30856037c8d78382801b00342b48425000210bc8eb802f00b60ee41d88eaa80b742741e58ea8801b15a42128001085e428c854822f075e3ac4856824b051e05240a5800d20fa41dc80a8fdf04264242000c05b000201fe12b867c80b70004017c351001b052c1a08de724e5000621783510ad2109416680010ad615b48fe80ad06820c641c14001886615a4212842b024605d410e8343029a00bc006812b00024caa006c343024610ac2b484250866053401780f1043a003478f8f091e2601dc02d8ebd00fe3b3c126836524e21b3c07e407f8336072415a85830eee1f0c05285811d35016e7848f1f043a398c1298ecf1e3a15fc15a8267041d00361a18123085615a42128433029a00bc0cd920b02ea087405992430dd61b9c94a92f700b601fc1d8800d012a09141268ec2801b04540878393001a083204aceb504a63b5203fcf111e0e3aec5a382b51cc63b2a02dc34302ea048c2158569084a10cc0a6802f0336490c37380b301e2482c166805b1e223c1c5a382b505623b2c76d824d234639341b280090705016e1a18175024610ac2b4842506a210cc0a6802f0336490c37492d90dd64a540598151098603c406a920b24820b341d887c1012a016c03f40958002043a03fc5690a4e048c0ba82d30326147428b862700fe10ec21c83ff0801016e0ba92430dce02cc0c3805b1cb6397c730824d168e0ad472a405ba4861ba496c80b300fe1f2c1fc83ff039a0a2c55e8d4f1db900be0ba821d00b63a447438e891d0a01dc05983b11d1e094c1268e7b1cfa072415a8dcb0b061ddc37d86ff09724b643598187012a394421c802e80b705d410e80ab0b1a0ecc2c280290a6209c402d86a50332) (q (ReplayFast.packedGroup 6 0x2e220cac5f316ed025e0d08195012e19f20cac67d034206545ba8cd52372325c2e8820917e22e8c177839303fe079447e84cf219506860ca8143178d06560a1819503b230ac0a18195140a0c1c10d8902832b2fc41aa8cd50cfa174411791b9192e0bbc0ff81e50c7606840ca421b8cfa33541178e368287231431286bf043619e410483e90bf22ee42fd81431709086e66a817e81eb0d546ee848b06aa03d4366401f874a007c10d4209a37208247e9823b1a4a17e4697423b99aa46e415682091fa608ec15083530bf22aec6718b7517b20cbc18a435398562b0a18ac4cb08290a8618a8d10847718041ff4209a37208243008bc2841346e410489df14aa2fc41504209855a08ec01a86790ca2193c8dc8cd5174a2f3c5e18bbb14fe07a41048b4d09c6243a104c2090e321c7c3e986f50226350c1978b9706a61f5407543ff8bfa348a18ac5f91a3105a60b48d94861f0b6433e85d100d90b6633e85d119aa0c52156c2ad23720a6416c830f1536180464e430f8bfe180c55d42d985b217fc5f88d2285b32fc465242ada37217ec2fc8c9d0533050c33c423b800646e456e422f93260d5204bc5d1012d08a610e831684472c542fc8b12820326c42fc89b2812f33541874035812e00d4080822301ba261433c865501aa0bf42fc85048447088c04b8264806b08a41118097053233541198035171e2e6c2b58b92806b08cc06a809705b208a4080829919aa036c47b803511f508a61118101012e03548dc8b9701ba036c4c182d911fd088e04b80d50cf2194c8dc87bb04462e1c2fd8bcc844719e432980d519261eec11d8c770202025c14c865119aa10141118ba9130a2e2c5da85f517a2098c5a882ad0c062a0a111c5fb07fe2dfa080c6790caa035417e809715c219e432a82fd2469025e33c865501aa0bf433291b90cfa33542e8810115aa2b744f18acf15b60e4c04b844515a5025e33e85d10cf2195417e865319aa1eec245822311ce47046e38096820319f42e880d50cf2194c66a81010f76122c8e082231b8e047409986c2844719e432987bb0916470466a822e82030a6406a86790cca193c8dc8cd504462e3c5cb8b6d172a0e4c08091af12f215b408582291726148c26584a30ad21bdc19787dd0225040608082238cfa174433c865501aa0bf4332864f23723354252822316fe17fc5d142238cfa174414c86790cca46e41118bc30bfe2e1a111c223098b1c0c5ba422381ba088c4c08b8504660cd45dc4223898e0e4c22a85630bfe0de44fa822305e61a52252c0dd235e253c4c1897b0a0a25dc1c98445898e0de422242998cf2195406a82fd0c9e194c5718bc905322e7406e85ff130e46bc5c642998f760a6216cc6790caa19f466a83511c6e0d540a7822f04ae354c00a84a505b21bbc6b68ee8806b036c06a803512060d441978713029d00d629684c50c1a0fa4234843d0bf200d22b6c6790caa035417e80ef0ada053c471456d8cf2195406a82fd01de03740a788f48ad70fa45b645698bf218045cd835314e9148e2968529173a324c5db450595b603744c044d59196148c36b44d38b6a16dc5bc44b9979a0e4c5d444b593ee0de44ff44a78612121e2fc8b6088eb281414ec90306122d9a13ecd6b053a09f215fc9d7057e2842201c403010106160c288f4844b0894772822b21b9089611286ae888717444dc4405970617fc5dc44018bfe17cc5c18cad17790fee9268bf101050a462fd80098bf200245ba843f09960a445e24009880200241fd440182aa0ffe2fc83e916e90fee2fc8b8487d3132c253417782ee430a1f3c4c50809029e1ba80a687c7008c464420f91ae0bbc04385d117e2083a152c5d1059e0f8a053c6d916f20a9448a83e71212000c47185550ba2029a1f3c6c90686008c0e388c886ef135c26a8b9281e303c406c80db1299024e22c8533090e024a1b2c00311c50a862fc8a0483a307441504199833a0662055c0d901550d660a4806c866b0dd41f340098c420022195c4d514110c5e903831589da0c3e71b80690e520054090430d89da08ca164c0d70c2102e605c91a3059105660ac926f186d027e3968781013d0c2e4fe82f996be0c0c56c42f786f2088a158c2b1134226fa158c5b70b76270a124ca6b04922b32150d0a321360eb475842918c12016a145c35b074a45fc619854084ff361c6fc826786ea2dba125c30b145507960f289e313aa07ac4ff4249861232c210fc35b0e2103a6334845508e9029e33b865105a6292a043c02f010e029c0748a0b16be2b64184802313f903a601780a701d22fc492840e9805e026c053c087014e087c07442458c022752074c0e916c2008c18489fe847b28140118ae0843f19dc3278087014e00bc2ff81d70faa2b920d3c5f916cd06165ac830913ed029e0018087043e061433b866f0c9e17e40538bf1034e2ea2053c601010e00bc08781f3014e0b7a0d3c5f917e203ac57087d5034e2e6a11bc6cb13e5061633e84c30cee19bc32791f117862e8c0018adb060e069c4ff8b9516ea0e4c2968907130206c406b82a106ee1e3c3c8832f0dbe1c6c39a8bd9030a383453e829105ed087e5e486770c9e00bc57285ff0faa2e32109c6011509071621c81c4834f134c29686691f8a069c396812d1af5079e5b4830506122b8c0118a0683af2d5c182830915a2008c4fa41a79646) (ReplayFast.packedGroup 6 0x336428a80a70fc220243fe920710020cd43fd40a78a2e144c3ff40939b6a378428a8093014e21c42ff8884814f007c261807300e203745fc86e10ed611dc6a18097812e481c05387e8812f099c4394093904e207c40e88e3240e208419a881a8123000c01d408b8006022c04885fb1866210a048c08b00e601c406b8cd901262b6404887f7240e238c40d80d9012e33ec0c1409380e601c482b87330dc62fe42fd809281af022c06b85fb01d2050e2898c3081d330cc43840d78be220ea048c82705222082045c0d7107a000c66c8bf1011637cc07491f3012220e40ef816107e6050a0b0c21905a6359a0a1c07700e21ee47be40e9965a306a045cbf119b2007c2e585d10ce620e40ef80e90a2a0fbc0a1808b0c6a106a045ce0b0116197400a816a828701dc03880751f1638bc8d6863513963df2074c1ff19b21a040398071012203a48d691cf08ba0e0c0a18f611eb60d847ac41438cba2d4c28385e70c6e0d32074c1ff00e201d40f28f7a81af03a406b410f914a17cc45140e998662fc457d40d7916617d4619887c812730cc3fe408385ca14d203cc3910eb100ee03c8123010e00ec2e885cf02e100ee01d8079140247cc1c28a0480f307b40918143060a021c04180790ba2069c091808700f217440418c2b03e501e604185630246050c182807903aa024c01d833913fa186c4fc85ff0812074a041c12300f2021c01d89ff0ba2236c33f80830faa2e1203cc093021e15e40a1803b03da05846c7807913de27dc4fc80b71b3611543b386930ac627fa03ccd8f01ae048c04385d100f20d9c5d48bd517362f1c1bc856301d101e60918087060a05d40dd80790986363c2d985f916962e8c5ca866b0726366c22a876d0ece1b543b98693094215846b18131025a30ac1e9832b1d060dcc5c283dd175d05860f68123021e05d408180930286021c0fb85d124a2035c0d881611866071404b878f0bf21b7c5a59211175d07165a88b9b07fa2ed20b0c1c508a20e0c7f68083088d024e0918143060a05840ea8d8f021e021c2d9803b03da06ec03c84c30126281c4fc89f71b361db43b386ed0ee62a0466f8a031fa227ea049c123060a07546c780870ba207645e38bc91746024c3828bae83b3048c04385b30ac617e45ea8ba91736199c6cd845505e106ee0dd808683ab021c273801f037505860a183050246021c0b081bb94d617440dd41618246021c01d81ed02c2186c0ea89fd140e27e41f48a0503b227fa0eac6830faa07520b0c123010e050c03c84c3021e07dc2e881d502c2080e1bf8bc882c3494433381b1040618342fc816118662eba101cb9b015630cc5da41f7821e00ec4fe8a0713ee02ac4fd8c3303ed07b60918087046e174435f41d58246021c2e8825e837f2d7c1fd8bb8821f048c043810f0ba2050c18281bb010e174461581bf0bf2491a0dfca830c022f1a0b4c2131791043e01d8169129e06fc4ff860117e2043a0dfc169007628140df835083a727d461989fa837f49048d785fb13e906ee2438b66828700ec4f18123010e174491a823c8077048c10e806d060e087401d835d15a232b45278ade80770c1c0918169003e259c0a18df10d96016408f84dd09c200ec56c81b11cc9050e0918169003e050c0814169824609220a1c1232602137486383131bdd00ce341803281eb146426d8558801715bc00540ef8406075400540b78cd6280204bc4d706e1020e2fd85ff178d00ee91980ef12f2036c4b3402b8e7e325c0e9401f8056000c00f8bf1006b48fc56d402b8006007c56d85f90006007c597836d003e00ac0018b2e8057000c015801f006a2cec01d8ad9069e48746a28b0c8077007c14c834e8057007c66a80031629007e00f8083012e050c33c8651237233545d48b9b16f22f1c25c84c706f217cc8ac81bb17a1007e0418097028619f433c8653237233545bc8d07071a150405b921b01ea11441188429003e00ec0b48f21231e45ac8c6822b005505a60b483c307763c6a0b4d16707923c0203cc083012e050c17786790ca646e433e8cd516f201e4683848b24360e346e480f508a202dc2a080d3074a08c203cc143010633540df814301062de404b82ef006a01e4119810303da2f1a03cc143010619f41048b79012e0bbc01a86790ca646e466a820b00f2085426c816903db3fbc1bc8b9a80f32de410e842f084a01e40568257049e0a243b28fe703da00147f78ffd1fc60a9c2014215806a19e4329900102d3040c28b81690a15082e5bc82ef016e15048008739074a12e48bf42098106050c5028307120506fe5d4890309922e6a041c09705de19e432991b90cfa33542e88083045e082410d820b09160e3407a8dc90e86034c2a083a5043207c40df863b042a0aaa10dc209043608bc0f480830cfa174404b82ef006a19e432982331a0e2fc4187810303fe3f8473383c30aa9082610d822f03d2020c33e85d1012e0bbc10480350cf2194c66a823b0466341c5f8810303fe3f8a11dc555060e23dc48287e50fc623ec2ff847b11e6486c47a422f8436076433e421b8cfa17444ff8083060e23f2041cbf105de19f42e881ff03ca020c16c820919aa2dd45d18bc904362ee2041c2d90cfa1744177820919aa2fc40ff81d9010618040f48a7114ee2a1410dc3930a5a132c865842f21a507662e88bf1048906865cc85ff0faa))))) (q (q (q (ReplayFast.packedGroup 6 0x46ac28c887080970214039807700961eb437c8097013213e429385f30bea17c4456855b10f1026604285f3112d025e0398077113a2ecc27e84f9110e223c29380f4809701dc03a80970be2177c02589aa812f001405388ab0bfe46ac43d400b800a1fe441f8085013201cc03b800b17ae1b748f58c0b1061002e042808b00e601dc038881910b2302c3c386e517f20b2442a87e709d6030c430809700160e02061c005014e022c2fa87d510a50266045882d0132022c042800500e601dc5eb86dd23d60584605889706de17cc44e4099810a022c039807700e222844338bd7036a1b740c091eb02c2114c22b845909f20b9444488930a4e19bc26e8da102de12f204bc853012717fc42e4085810a06da044c0050ff1021628a8096800f146408684e901be3da420884210ab2266c2a540058116035c0038005101e180c18c882e800f20a441f8007105a0cec019807300ee01c419890671b1a3e62003c42b000d012e8f98838800f20fc414882d000e01d404c833106764462003c00710720264002808500961a3c08740858132001c41c808500e201d48f9833b1f0e101c83f854922290216044883e800f20fc0448007012602140c3809900ea0cec83f8fe5026a481c3f24093813220fc03880750186022641683311051021604c8007000a10a4044808501a2224c04980d90891024e0c580930d0d03661c9886e81a301cc03a852d0cce211c65f88568113026419d80d900ea41fc21091150a920222061c33d1f0d0266003800519b20702003c005000e066c0028007072a00140398075013241cc044842120de034416d90650c5a22d40b88865109e145c682831d0cd2224204cc421000a01cc04c80d105b6418c82a834b1059022600280888133001c2f280050112026406180d18f3a1902061c8b502e214b428b8d051121026621e85fd1022205c705852b1025001e039807520be10b4003404b80962052044c8150c02228a003c07500e6418400388a90d120cec82d400780e601d4210800720b90216039807510b622a45a48815197e199c41c91f3009717f445340078a92413a002ccd9000a0224025800700ee01c46b491af00e201dc03a8f8b0a9605cc00d828301a2356c91c8f511f7235a419e8f99010a10c42f08fa90cc6126c33781d2810b01dc0388fb91f7a1a240d8404b800e001466c808900e210b4214833d0096036c91c8be51ab6392c33f85e50cc6049c33680851072468c04c80c28097001419e8071011201d47c980071f1e0b1c0028cd91f0e049c02540db800e022403980711ed63db47af80d98d1220fa04cc1d300e2012c7d9849b1ead02160388f9d1f2e3d2c24d888d112614ac445404b8d12074c45485291141001e66c8005011210ac8e2807700e235a42a58d5b0a06198c038807700ea3e2c219842f0422071441c400586320224025808519b2036403880770a961a0c0ba868712de06240028f75000e026403b807124e610947db8fb5070603847d040d9809601dc03880891f7201d47c5827304ee152c0e48f99036204447ba404b810a481419f81250856012c0744085867e022466c80ef085610a40388085000a1a0c092896507ee036421681b1058a063c0978325083e19b441c91a30186247c39780db240612c2097c07100ea3e4c7c786891f0d0496216879a81df02240388085000a01dc03a8f8b0a960c8c13b8f99032e3dd40d881111f7203bc27f411180ee01c43448fbd084e3ed42a488770bea2292077c0ef0fd217d43f940ef80ee01c409281371ea212a47db4085810a1a0c04480ef0a9502163418cd9011202141fb833f01de064c73885210e7103be0c48686810b10b4097827709c6044402282c7010a03ba0e9c85711260cc442341c59396468c7be41bb8bfe21d2044c089036f20bc2ff8836836321fc2ff88ae82e301cc03b807510ca22d4427889f07d630da0b0c07300ea4b940b08859114230dc4244161a5ca47ac039807700ea302c27d831f10a1049e91c84290cde392c26040e981d217ec2fa88b281d321f42f8887a812f30c404b868681b342ec30c845f07ed035e16580971095030e7c18fc30b063eba04bcda7024e1a0c14180939b4e48f403b80751b2238043aa842b1c0d024601d88e28117022c00f84ed09ce000c048851d018601d4165884b0d06369c0db838a8123022c00f800309da130c04880a70126238c3fb868701b2144460288228127029c00f84e109da130c8d580970125029e9298da6812f1c1404b87e1135a1fb204bc07300e2036c602827f10061dc43728bf8812701cc03887fd0fd221cc1288bf88123022c00f84ed09ce000c01d87ea8117022c4198003012200ec3f240918122007c275888310d2481c44584651141024600f84eb240e048c261807300ee01c404887870dca1c1c05390570126035c4408cdd17f2025c18c880081af007c275807301ae116c44440d78a521164903801f09d602443c3870720ae024c37287830e6a1dac261807300e22fe406b8839241a116c43740d7a3e61afc2b28ac7100e0c6443c40a781221e0c3b588211036207c22c85651049024e04887830ed6211442084570aca2132048c07300ee2ecc8d08880811701cc038801f0116000c048809315b21fc490384eb111a21b45c98db519b21454402887717f247d456340938122022c00180931b6a) (ReplayFast.packedGroup 6 0x12433c86550006363c04b808f043a024c0c24097843a012404b84ed1b1e38da04cceed0456439a04bc4ed0f9207ba045c049043a022c00181e7120a363c63e84ed0b422eac32a8b9d0127131c03282fc8117002c57140498016012457180491782000c0f389050b422e74268809717aa47cc5e78bc9240e0de421a8baa8093025c05c80930b4201245df8b9323e62eec3338bb9240e0de45d084b30419012605c80930b42029c04b804916ce2d645b091f306f2481c07d40498172024c2d0808b014e025c10e809917362f1c2688379013e2ea4272846300ca480c180849905fa2d4417483310be644e45e880eb009235340b540998b4247cc903809917862e945cb809f89960fd48ea4099a40e168404c835f172a0f945d140998b4230cc2ff8b7d16fe111c1f840938116029c049830911fa30cc248408b814e025c10e804b011611d404c91f30a56027c30d8541011e02ac18483ed11fd02ae10e8b6316c223bc1c985ff00b2075c28f806d095a3c3204fc04b014e022c04c852b043a061404f8cab01862d844778b570be602ac5b28cad12e9030e22b830911fa23cc2f9856512021cb433f878f235e38a445e408f91ee0c245ad408b809602e404b85a1011e2efc5c991f31776199c5dc9207174212cc03a808a811f02e42d0804b014e025c29580c316ce2e6c268845719562e2c5e383790aca269439683d70f1e1804714854d1506023c4c240c3809602e405391f30a56168490380c316b62e8c5c785f309a20de422b8cab174e11c45bf867f0e5a46bc3c78e2912f5030e265845901862f0c5b18b9707ea1592061c66909960e4c66f83ed0ef22d6417b8b608173029c005809700762b3417c88e315c247cc56e920701722b541f6804a81732b6c2ff8c3315a1029e00580970006007c01d8ad911c62b8427284eb23e62b545698add08322b6a04fc377013d025e04b8003001648d204bc00b012e129c1e6409f89a223d204cc8fb06122d7a04bd207012e19b46d0862501320d5c91a88c50bf22d845d18b9503b6119c5318b4a8133000c0424097843a086404c800315b22b8c04b8ad48133189410e85d327f232dc3e48fda812f0fa456e400b812e02640058bc917e2084a005c2ef012e027c00580a716ea17fc6198b6a814f022404b809f00ee481c04c91f3060e029c41a8ba3172a01c45e140a78112025c04f8077240e02648f9830717e2029c3008a7e814f18044068a7700e229d204fc09923e6025c18382ef043a23c447e809f11ea0de430088d705a202e403682250f6e07c204fc307010e23f404489050b6647cc47f861b11ee12bc2ff890111e619fc3d491af11da050c45e82630095026618383db040602241778097001601dc90386bf01322f1c5d18b95087e0cd45788c33088d026604b808905de002c03b92070d7e17e45d48b9b066a30cc5c5409786062d840d383030112150c10e8a6b16d2025c5aa8b611b1620ac18391f316c6481c5ad84cb072601c42ff8b5916ae13ac14540978606024e5b085ff18662d5a044c08905de0874185831714d5022e263824081130c1c1778089001623ec00f830709da23f42fc89030c02083a044c307011223ec183808b18662fc40e5408b860e1a0446b8603235623ca044c01f09da30cc202407789d6007a005c01f0246012c261800b0b66481c27584ed00ee2ee456c8b9316e62e840f4837923aa10043b6897f0da6022203bc5b300ee1afc92e8529010a022c5ca8bc7087e2b242fe854d170a29f43c7872d013e14148fb408b84c207a42fc83790be647542ff8bd10eda2e2c65686d3130a02262bb86490769021691a8ae080ef47cc03b8529010a2b4c56e8acf1bc62b6a042c08516ea18045f88a70810b47cc03b821d010a2e5c5ca856308120b845a186010be61a0c53a853f034102168f98077010a2f0c41a8071179102161bc91d50eda1804369840d17e229fa03bcb6f17462e9456a8b8f03d20de42b184570b1215da005c04b240e13b48f8927300ee087410c800a80ef267c03ac52b0a662e82005c075045a088400590d480eb443c11c8243047e42dc769828f21c1012e1cb804b00e7007c8f98bb1176e2ebc5b88003007623e490384ed09d62e7c5d68419172101c6002847a809701c447c8baf00e62eb42768c7d00962dc2039cb5d072e47cc5d8830315ae2edc03888f900e619543378b9f05fa035407b8467172101ce5d78bb71b422e445b8920706f20fc45cf404b8c9e17fc5c0804b23562eb2025c07111f219545ae830315ae34dc4be866f173e2edc2a184cb009606d48e290aa80e30c245ae404b8a5a2e7a005c567221e0a3c123400789ce007a002c005101e180441b4005810a0014045807300ee01c4005804b1142202443388a9000e22245d984570f0e060437281af17f2060c3fa882701aa04e417e40078016012c45480051012022c4338085114201cc03b80710c36224c22c84fb03021e1c0d786e50fea060c06a80068097002c41980850096225c0428005014e46ac0dd404b80960224039807700e201d404b80930bfe30c428c88851766115c3c381590dca21345fc818314c62092049c08b0125025e00280a70116025c8d58852812f01cc038807501321e1c3728707030630dc06a8005014e01cc03891ab012e210c5fc92031039026603980771766025e00280a71862)) (q (ReplayFast.packedGroup 6 0x220ddc517001106d6289800883531a04004404b8046012a0bcc00b0f2505ae0118a04816b147c10f40818076240a03cc43f014d00b621b921f011247cc21181b50c6a18ec034806d014e495400b8019007200b400f80790e0214ec14f84250cc2471c2dc833f164a11344b9809512f501e621b921f011247cc21181b50c6a18ec94d806d00d2005c01c802d042e495403c800b014e189405a83930102132c26389d91726113c0d2816a8103432c8ac90fd225a3eb40d48080816b29544ef8a3f06f2131c64240798112002c0369207016900b692a84c306b213ac27284ed0016029c1aa8079038600b41c980b4805b029c8af903f035200b205ac9db0c02290a03cc0a700f2480c19d850d016a06ec5ad8a3b02f2290a0ddc393140102d601382af226901e631289ed061602d434489f9056e153413a87a70f1e1e441fc8c330baa1e0439a8079001106d604484370376070400586770cfa1954261806d029613b43e482ff13da0c2c4fc805b0c0a071a05cc0b9039206d46b041c98af614e205cc0b91ac212548c141c785aa18fa0e1cba514be016c529402d896a424c7f5802d1f3d06ee33b865101120d5431c85450e4102265f881bb011207064d1806c8113022434181c100da052c71c92030616487c0dd81c100da47cc21182190f92022492a82a30c7210dc3418e390296480c0e18c33084a0cfc0e384eb014e002c4f681a50a5a081412585b708d9071e6f681c5801628020e1c4eb001249cc00589ed061629040e18ded1749070e05385291bda002c4f684b704b228fa0e0c1bb0cf906d629284950afa4602044c1bb086e029c03680691346006433e84ed011206d20ddc63b2536495415141b7814e01ec17381091c660e8a05ac00b016a0c2a0dac00b13da0c2c28680b5816a27e20d8c00b04e906be0e880a6805700ac05341ab8ba203420d3c4eb01a1068658580d082d705ac894419b8b6e029a058c45d00110266058809883331f7c4d741958402029a0c9c1dd0011061e30c8008830b1424004407988b20e6c9068079233d060e1ba80a6830330ac186812682f30de40a14119898e029a02ec05d023105ce21c80a682e34674053416d8ba20f820b5d0bf051a3e7a0b0ce9509e63bea078c0f1116d02b605680a682b30ac40534143a2460d2c84340bb850e02ec2af413b97ee2e8a08dd0c70236118424641398a2a002209bc2bb05822a7a09ac00b0a1904be18c8d94824f000c06840db8046030a04fc5bb014d01ce2df80a680e310ec0534009975e180453c85ff0bf200240058bb513f60a945c0400980e22ebc5db8009072e002c5d6920713f6029c5cf80f3013e2e42004cb5d003e00242768071826a23e2004c0a701b6049c03b9207175a00245838b0f00e22c8421f8b1b04b22eda038cb0723e62c6c58e837907e22eda004c009014e049c5d68073025e481c0918cd1112a34048f98cfd00e22eda004c0a7024e2eb4039812f240e2edc6688335001104be03b8cb480e717e40398bb4824f036c01d801f024e137400588c9018e0f02093c127025e2eda093c0db024d04be097852d014e007c2618135001623243678935091e24dc5f889330c02237209ac0db007504be06d803b1261049e01d892881b7008c00589fa80bf15bc00d827901b6017c0b64081854e0202092c3bb014d04461db80a6821f0f2405340fb877e029a07bc00b140903d61d980a681df0f2c05340eb8772029a070c379014f029c0ca8b74814f1afc05380e10c3e073a070c0e114e103a66a4802e81c318045ba40df807623d206dc2eb0b89036655386011985035e2e881ca800300041aa40d1801600ec46440c38016232205cc4930b9102ae04a8ba501561852013c027068a0d1c84040b5899609b2055c22706f502660ce82a903321acc04c40a7801627ca002c0050385029600288e4813300149784097800a1dba049c6bf156e2492047c5f91871022e9038364811302244aa81f5216502260fe8d6e80cb0c8c237404b814a0cea019c41d0355002e0328033001616845b680890d7e022c4bb8b7b00062d548f9920716de30cc025808f23562dcc23381f901aa480c59f408f8006193c32d82c30cf2052c17e408b878e34da044c0330989019600580330006071a024d1c904fa2f82005c03300162b3a019c0330092150c044803b0452238a019c003011601246c78097011e026401980651a661af2032c0990126012404b821d00ca029c05a88fd2392480c02282e50d6e1e842f98c1f1201029e04c808b000601246c78097011e00cc42540658132024c04b9203000601246c7808f043a0c24267806509ce0614901879900062d841bc85d88133025c10e806c8127012404b808b0006363c047809300671a04019804b0a6636a2049c003012e024c055829d0132087402484e7030a0cec35e91ab014e05e41be40ab843a000c04b804909ce0614261808b1b1e023c33491f30e0a0b0c0258e390d0e46ac35e85330aa608c41c791e5014f0dd42234099800601246c78097011e087404984e7010e19cc5f7826b23e6166c2c8829d013202ac053866105f601144258750815700cc2058337093636a2053c21d012e024c04386731b8102666c78bef1be20f32049c003067601246c78097011e087433c86530cda024c683813b192e019426784d511fe0e4c10c80988127) (q (ReplayFast.packedGroup 6 0x45c0c3803b0aae11440188039041a429c7df88bb21a1003603b82d30cee194c00f84eb000e186c08f800d030e38fc6f8855708a200c4041400d80ee30ac367805d003e000c275800d01fe03f2041c0c90072020a05ac1d91e11017e02f80ef03b607b477c405f80be3c0c0f88f0e811b023405a80bd0182075c061c2111d3503068b084f320d502f607781db02c102d605a80ef03b63c0205acf1b03ae459a046c20b0d3e03ec109405f81f603d48ae40498092017a041d167232a075c78d405d80ba241a038cedf1d9e3a240bc8e9a80bf017c7808f1b03e23c3202fc05f01f603d48ad405fa2ce07748bd405d80be148400f800309d6001c30d8659035212342ab876500b9017e290801f000613ac003861b0d0e06a42ab829700bb16b4024c03b0071011e03c80711469011601d801d8016008c024801d240e232200ec003003a0cec0228123008e03943cc80c08093023402481210f9a3eea024c0230016012446485a100be011c02e814c809301140244039807232e449f40398a6600e202fc045008e000c02f8c7d09da007419d800b0c9e168401191ab0706069489c8eeb0222043c89a8423226d017e02f801d0675017e6c780db00be0bf40c880bc80bf036c6c790c700930304023c0230f9218a2022c01d0006008c09a401d80460b9417d87c9008a007406a4045818602d200ec049003a011c34180cf0cee48ac0a091ab05ca0bec90180450092020c0058003004606e4859875b00be058a067c0cf00910356024801d008e06bc10480cf881e36d2061c0471bf5012602380cf1346011c0678a1f0092020c005801d0185033e02480b5816a033a069d03d01ea4112067c0cf0b42480c02ec0d500b9033e041800b003a011c061c2e50006008c0b780f907c606e41b182051d5603ac84e40b5808e03a2024c0470d06168c02384510092359a041d205008e021a00ec0471bf60b9417d9203008a035402380030106008c05a866d074a108c00e87c9164a00ac6da848123d2017205ac68302ca10c43bd85a8809731e418c8450808f012c02392030f32481c90181451c6e1e62025c0b505ca011c06182fa80930b9417d800300960122061d29b02a102d6023800b01f202741f14047a406035417282fb00161a0c00186730f8e02d40b780f907c6011c2ec40b589ca31f4275805c808f000c011800b13e20b9417d80f907c6011c09e812d06960d1c73f804b01810236001833e80bb002c001802305de281c4f8817b13fa119c4fb40478016000c02381e700ba07c475484311d6610bc19f84df1d5d017600180831d46008c75584231d5201745008583084e3aca02ec0230b9627fc2fc816a808f03ec0ee8131201a108c8074019803219f201ec01f067601ec5498cdb0bf2338201cc52b1255006601e851f0b42011c02e85d10cf2194c00c8039070e12141ce89b702a501768dd80470cf2194c01c84850a42147c0a98037132613d2023c1b50a32186c00f804700ba155c05a8b5f003e186c5ad81b50a32147c29481d1011a175c1718c3f03a645fa046c01f08a202348c740b58c3606d428c8557003e147c06180cf08a20b5c05a817301a6463c89881d10579034e2958310819f030c30d81b50a32155c2d0801f0a3e0b8c0ff80cf03ca4334869811103be3b0401690d0819f14ac08e40c38a32168400f830a816b2e2c00f82d7016a04dc15f40b580f217f489781d1152d02360b980791851017628f82de808f147c0b6403f804e0754659403d8a3e00f40b6803f0cf2194c245861b218e4c04023403f890a00f433c865505fa06ac28f83e0807b00fc24280cf007900fe6538038807b147c23e80190c36080424280670266035c06840398c36341c6e4848b243600f401f80230cfa26a401c803704aa09ea01fcfd308a100f690d848b1b92006401e808d0c36007c33e806926be0a8c0ae85a1218e011a01ec48b1b9200fc01e4047813a030a01fc61b007e168407c90c7013a036a01fc6790cda186c33e929b007100f60f7848b1b92006430d86790cda01a401cc0ad074a38dc06940198e2a146400b8015016a006430d801f007a122c01c8045007e011c1518423074a06542eb85cf05b900f638a803d090a005c00a80b50032017433c411d8a520e6202ec61b003e195402e8153023a04cc4718a6b1fa6072a0cac67b0cda00aa023c047008a00fc05682a308a218ec0ca42018a3e470408e40b1838202c4100422787ae26940e042258a4e14ac0c94221a3c61d3c10d421f83a6127210dc1d3013e07d210bc5cf00ed085609c81c1082d084e838919509e6462a108cf1309e63c6a0e3c1d323c900260e3842b03760022093c0230076049c615806a841b3fe47f881f11ffd049e2e8802e819b049c1068007041e008c6158bfb0199049e093820f89da007a078c003001603c2106c3512482212a105cf2505023a82104c205213a42a40758eaa840b081407a81ed1d61081675480ef214508060da818480ef01dc09341fd9892066c62141f98a5a074471440a787a2029a0fbc3d3014d07d61e780a683e70f5405341f1874e029a0f6c3b1014d07a622080a683bf0ebc05341dd875a029a02cc059014d076e1de80a683b30eac05341d7878a029a0eac3a9014d074e1c980a683a3132c05341c989a2029a0e3c4f107ed002628580088387143c00441c187de) (ReplayFast.packedGroup 6 0x55c50b8a2c80b3007c261800713161db436a87670fa6042c02c81e300ca019c02a80a7008200cc615920700be04ea033c033004a00040a6801501f901960858007003e130c4c5876d0d421b540f18041006630ac01c9207004a00042d981f303ea01540a6801519760ae402f8ba524ae17e4319860d19d1017e396878f003e130c24d854c80b3001c0208033185600e4903807924ae0d441978113009f2b2c0f58d2a808f001c00f84c313161d9c3b98041006630ac01c9207009e115402384a0809f495c2fc846a808f0094003801f0986115424f81d30a5a2b140f58d248063007c0a38149006101060198c2b006601dc01c80be806305340198c2b240e009400e8031024100e65fd8032802f007c0a592070066005c01c8bfb0cee19940198c2b000601dc012801f09860104027804706e6325c92b80591986348c26c81c680b32f5433b86650006009400f84c30a5a01640cd81ed23ca332202ccffb0c02074c561404f806630ac020804724ae2f1c33b8665006630ac001801f0986096c6a180e10ece3fcc7ec877303da0732023c03300ee2efa020c03300ee01e405f4039a46200ca00bc3550066087400b8079000e000c169803901ba2e6a01cc033043a005c0008079130900ce00e80d10016083c4fe8033001600940008007003e130c00189f7140e28044a780b70a5a074c87191da8067002c90389f8805b14b410f40258d9e47cc07b85f90d9e006e00589fe802f0334000800700060d0c5c980dd1329005600e8003002e006c083400f807624ea004c6670cd22e92000c02d06aa04bc0198041009e11440198355025e0104027828f005a002c02c9207000228140238aa3003e00740a381ff0a7a398c00e803b001605d414282930d0e0624038807d1ece3dfc7a981791f1900061aa8033051e04bc020804f00b20054903801d0076002c1a8802d02ea000c00f83430d9e0b34129800100de19dc07181470ca619440048dad06822d4c5ef8129034606bc02f800f1dfa02d478e400f80ce0192004c175003a06ec0c4802502be023400785e9040e0022012c00306862af484c87b5041200e4033806501de034c7d88025025501960328faa80cf03d40758fc100cb00940334039841600e40f680c2807300e47864059803a000c068825315c9013e00e8003041e1542019c355003a01ac16680d1006601ac1aa931b240e013c14a8687031606340a680cb065a3652027c01f06a201ac019804f028e00b4097818106aa0b340ba800b00060e0c228834300b1013e0cb818f029a0194190403386aa01ac1668351003e01b409f925500d200cc0cb804f06460c8202cca05034a011c02c406b805a04bc1f0406784e204ac0cf904280b33bf484a90330c8e430200ac015240e03b451640399e0e13cc74b402d825e2fc40164033a4aa335a016c02d0ba206c2016cbf117f647cc10c801d03fe00b40ad8274805b2fec5f8802d1b2a49f45ef40078072007402c8bfb04460074033820f15b2001c02c8bfb01261b3c001801f098600cc0358b0515fa0884580406b803a019c1078ad9006601643678003003e130c2fd8b0d166619ac0e991e50a5a2cea02cc00b000e00744f285ff13d100ce003801d000600cc0d64049803a0342003c12f0092007400391f3165e189400386cf009200e400e8b3100d601cc56c4007810601640248039003e130c00e8b1316562cc40488ad9041e30ac003408380b2012400e8bf1165d01ae107800680b3012400e80031612012401c801d000601ac1b9808b162625ac5958a69166207ec0e98bfb01062b6410780cd0a36040c02c408388aa007c261801d0a5a414c2fb87750e6a2b7c39687810f22020c239408b809200e400f84c3003a022c03b8ad916262cbc5958b31012301e423c408b803a002c1ec40838a9a05dc21b821480d70074035808315b2083c068405991c62c4c4f48b2b00da12b402c81d31cd9020e0248039003e130c00e8b1316562cc40fd805c80d7007403b806b15b101de107812680d7012403580770072007c261801d162e2cec59a8079044101de0248039003a01ce5898291165d01ae01c801d0ba202a45898b3118422b6430283e6809301245fd801d0016278a033c01d0121001e28d8006809317e400e804511c6083c56c80030072007c2618b15161a115407084710be61d9c56f87d3009230c409c8b3b138e089c1a44049803a238c1078ad900062c340708067003e130c01c8b1508aa11c43b686ed0daa1b4c02485d31666087433581d30ac647940fa81f70b0e162c2bb852f03d200a415a80a480cf000c00e8b0d00722c5400f84c323e219dc59d8b330cca017629681c6809300742d984d300e647c45994007803a000c081868700da001a01cc01d0076022a006c07908d1001e00180f10665000e00f800708fe00346188bf11016007c00184eb022a0342006c01f000e000c275829700760344006806a8063006c26680fc801b1b3c0574007803e13ac00680071bba0d52003c00d003e13ac003861b007201dc2e8803108a2147c71f811b0cb237c400f84eb0faa072a018c00d00ee174401c8187042e007c02e800309d6001c30d803102ce10a4218826f0a3e167201cc351003e120470940318aae0122006c35500ee19dc32986cf00ba007c00184eb000e186c169800d0512019c27b80a10eca)))) (q (q (ReplayFast.packedGroup 6 0x45fc2a480570bf200d2002d12d086e151c02f80050151026604c925c809b013403340ab978201e45ea40a980aa4502053c1d324b902865d4823d130a074c06e8ff6813701e41ab409983a24942049c11904c901b602c806c810b002c042408f8126023c08781df1dd9024e777913f02224522047cef101ea4502046c11903a22e4a045c08300e1014e7f791592256425c7d2805302fa0262038c071228245240f8913880e301c489f81d5226d01c609281df226901b6055806d00e202e46f6408780321a1a042ca0500f201f2035c5290a662f02032c06b01c201ba02ec06501c2060c02e4001800207f2041c001036d01f6000830a80f7000416e40778002143203ac00105a901ce000829a80e3000403d40138002004a037c001074501b600087bc80d700040844069800227c2033c00116b501960008b5880bf0004431405d8002309a02dc001132d0166000833a80af000461c405580020cfa027c00115dd011e0008aec808b000461f403d80022d9a01ac0011879005e0008b688023000416d4007800e2e542f985ff173232b45be4007800e25e2001c011000600e400b8b9d01e6080a00bc003006a004418d8b9b0886005a01ac011007213ac0798019006a197424484ab11b500d6008803901e6097c01c84eb0702004401c84eb003203cc46d803d0abe00d201ec1c1073e02c201ac011006a00e407988db09d60f7c00a861b0aae01d48c7917b022212cc78d81d1049e09540f0803c806b273c01c4011800200e400e8003001e13ac00c80110abe0c2a008c001003a0114001800f0c36003401c84eb13da074413683472149003600589f88007002c00e800313c600342218034801b00740428003801a013c001400d8d9e003401c8003008e13b408c8055179e2f24070801080ab04642fc8bc301222ee2023c00d0232000c02a8bcf008e2f2202ac11900aa45e40e98154801b000c027817f000600e46c789b5118a18942f885f917722f0c5e281c9001a089412f404f80160e12001c00b009e015c502800313f1015e02780570006110c5d1860114ed015e01c804f240e2ea2027c11908aa011401c800b009e352402b805917aa2efc33484670a5a0bcc2a6878f0e5a1efc8f18573178d016601c8d490886026c08c863d0c0a016c0b44057800200e46a4800b003a28144f6830b17d2016a027c1190b66015c50291f313fe013c50040578b6604642e885cf179a2f1c027c0e103a6478c3a781f4808f038411040458002013c01c804709ca01145ad404f80160004336921513e1011e8dc8cd50002011c0278b5b00aa45e40e98b6280ab0004218842f2326463c19f8598808f00040238c4d0bf23112027c001008e013c30d8d8f16b207240478c3c809f00045ad811916b200642af804d800207445af4047800200e4005801d23e6000c5ad80451fa6011c0e88119061604345ac404780022d6c50d81d322f2325c00a82af22c9011600084c309d62d645b080e123c61db436a8041033605c2020c00116c500e600e80d1006200ce2e88086806301141ed402385da09cc193401f800200744f640158032186c64b8368800f001c00a8b9d00022e4c5ac81f90f1a1f4c1b58605001627dc13281cf002f27045ca4015801e005412e8264802b008c06f4007800e2e52007c00b13ed001e1308b8f00070074337920703410006000803300ee000c003801f018e0074007803b1289003e0018033003e01dc00380c7000218040228c2b11c100062fc8007004a003c00080451281003e003803300ee007403c800e80030004003803300ee000c00e877f118a005400f84ef018e17c4007801f098612fc0068527008a250c0c981ca802b17e40018b948023478c3b686d50bf2086c03c8d16800f00e4003801101c22f1c003801101c201040198c2b240e120c2358025003e130c048870c802301040198c2b240e000c00a80111552180466240118006004400b4015800600cc01c8c2b01b1001e0198c2b0072000c00380d9000600cc6158007240e005400bc5fd154100560208007000600cc6158039037a00460018025003e130c04885fd1549001e0208033185600e490380250002007c2618011002a19dc3328007002e27244d9805d13a1005e0008079002e17f44af4017804a000400f84c3044217f44b140078082004400a86770cca00cc6158039240e0094003801f0986262c396878f002e01e42fe854d14ee14b4542401797aa2f3402e8ba8802b00e49038025000e007c26185b3002a03742ba864b0c9215dc5e48ba3178602445e340158b6600e49038003004a000400f84c3002a272400b8198802b0094000801f098601e42fc89bf138a11e44d84011808200cc6158039240e00940008007003e130c00e8011002a16cc4b683a1002f1db43b386d50ee6040422a866b03a607d424e807914c1005600881e3007200940008007003e130c17a847700621db403386d500aa005c0ac81f28023001c00f84c313161db436a80dd008200cc6158039240e009402c80470cca002433b801100f2013a008c5b303c6010401c803300ee0094000801f098607cc02a804d00ae017c032814d201640cc00a81b30a62114465d86a3084a0934213922b206a406c81c9031056a0042032c039240e00cc03b801f028e354c7f680c51b2a11442098db480bf481c000801d0006) (ReplayFast.packedGroup 5 0x44585866f1755004e67484e5128d004602884e50bf233c2007c001001e13ac482400f801e074c3358003001600042618bc9173a03842ff85f90be647945c68bd517a6149c03581c1161604e43298184801f00945e7400d9832478a005c001003a069c00180010986007400580d100fa003c00d84e501c200348f184550ece1dcc2fc8a0523e6007c0e280b70059000e00084ed005e000c2e8800109da00c2001c00109da0122000ccd50006000400e80d10022000418b4011801a002c03e81d100aa01a403a8cb28007000c02a8001001619e400d865517c617cc501400380aa3354000800d001646e403b800300f619f400d863b0022005464b800f0232038489c4011811e487c03840038016000403b805519aa00340088013084e10c4219842d000602546a991c7038614cc8a881df2285004e000801d01a233540098641011238da009c00b000201dc02a801d01a2153c00e8cd500020034008807d010a07442968003084a4542008c01f0003335400989a90082000400180190026019c211801103a6005c3068427009a460a00bc013002d006600080030026004422580728027015466a800100063f4c2118013007e32cc01380210032047c14b81430052125c92e40198002000c00c8425004500a629b8345200d006601080630002000c4d48423002600fc7e9801d003219e432a85010286020c194804b1aa646d40a740238002000c7e984230026009c659802324ba125c24985372025008e7e98559046a023492e40219c6e004c008811f196600040018423004e044404e8105092e14dc73c401380fe004471b811f013a0f32008cfd3003a004c04080110cfa363c5d480210126015465982571c6d008600e8fd30102004463e864f010d004600e8fd30102004c00080031352087402a84510052186c00c8015046a0d6c5d484251c6e053c04a806301ce0d1c1a2802117ba109c008825704d2008c036402988a201540408bc7179a2efc5ea8b9b01c2072446d8427084610941138e471b5e179c1c480a3081e1a3402180a080273f4c01e400199aa10dc4d48fd3003a00ec00080290aba157c33e82870cf210bc00c851d0caa02b401b925d04ae024c02a8071011632cc009805d00a500a6014809b177d00a601480ab086e01e45d481d303a214b401a805500560d1c01e4035a13e10bc855402b80e210bc5494001886e26a47e980bb0002029c014cbbb000b01e45e64001803a3f4c21b80bb1352026464b803b043a427c059800500aa45040ce8347000200ac7858253049a432c87e802905660292000c99304d2460487e80010566027c04b4005a25a0d2c00291830866)) (q (ReplayFast.packedGroup 3 0x174400084c3187500560008039000e004c070800b09ca000c01284c3002a2e848f1876d0c021b5453d8bbb0966110c0cd843703e900560008039000e004c070800f0016174427284c3187617fc5bf8013000200e400380e1001e1394261800b0ba230ec2f98ba7001e004c000803909ca00942618007001617440708c3b0c022c2c328864f044e17b48d18a77059e46bc0308dfd12f601647ea4013800e009400780010072139400480030022130c00e8ba317862ee456d81d30a5a12ec8f290531302060c37b8b850fba0c640328112800f001c008c00109d6002c019800109d600c2007c01d0076002c000800f0026) (q (ReplayFast.packedGroup 2 0x14006400b800e009400780010072139400480030022002c261801300ce00540df85d10a5a005c070805d008a074c2b890530e5a1bdc8ed87dd00b6044c18c806e802f174461d40158002130c00e8ad9009e011c29681d301c24792009c00b000e003c000803909ca000c10e801d0026038400a8ad902f6) (ReplayFast.packedGroup 1 0x200e4272800b24ba000c007800b000e0094000803909ca00249288001098614b4002809103a647940708bc6800b2f0c00084c301c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34555 : (runProg 6 (evenMask 217) (s34555,get4 s34555 0) p34555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h124 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s34555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4087,Z7167,(R u1 Z5 1)⟩,⟨(R Z913 u114 114),(R (R Z5097 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1931,Z5559,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6472,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z270,Z4555,(R Z7437 u80 80),Z270⟩,⟨(R Z1074 u69 69),(R (R Z5218 u27 27) u91 91),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2175,(R Z5699 u100 100),Z2175,Z2175⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6755,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z488,(R (R Z4809 u27 27) u91 91),Z7616,Z488⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5368,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2328,(R Z5825 u114 114),Z2328,Z2328⟩,⟨Z3505,Z6860,Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4960 u27 27) u91 91) u114 114),Z7828,(R (R Z676 u30 30) u46 46)⟩,⟨Z1756,(R (R Z5456 u27 27) u91 91),Z1756,Z1756⟩,⟨Z2629,Z6148,Z2629,Z2629⟩,⟨Z3735,Z6967,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4279,Z7223,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z972 28),(R Z5127 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5585 u127 127),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u103 Z2863 103),Z6588,(R u103 Z2863 103),(R u103 Z2863 103)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z4647 u127 127),(R Z7471 u80 80),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5268,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2213,(R Z5740 u114 114),Z2213,Z2213⟩,⟨Z3335,Z6777,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z4861,Z7672,(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨Z1484,Z5394,Z1484,Z1484⟩,⟨(R u126 Z2393 126),(R Z5853 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,Z6878,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R Z4997 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u103 Z1803 103),(R (R Z5474 u27 27) u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2657,Z6232,Z2657,Z2657⟩,⟨Z3789,Z7010,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4375 u100 100),Z7278,(R u65 Z67 65)⟩,⟨Z989,Z5157,Z989,Z989⟩,⟨Z2048,(R Z5639 u114 114),Z2048,Z2048⟩,⟨(R (R Z2928 u118 118) u128 128),Z6680,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4740,Z7541,(R u65 Z415 65)⟩,⟨Z1200,(R (R Z5302 u114 114) u127 127),Z1200,Z1200⟩,⟨Z2241,(R Z5775 u114 114),Z2241,Z2241⟩,⟨Z3410,Z6803,Z3410,Z3410⟩⟩,⟨⟨(R u28 Z565 28),(R Z4889 u114 114),Z7778,(R u28 Z565 28)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R Z5420 u27 27) u91 91),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5984,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3633,Z6896,Z3633,Z3633⟩⟩,⟨⟨Z782,(R Z5043 u114 114),Z782,Z782⟩,⟨Z1832,(R (R (R Z5493 u27 27) u91 91) u127 127),Z1832,Z1832⟩,⟨Z2682,(R Z6304 u80 80),Z2682,Z2682⟩,⟨Z3837,Z7029,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z166,Z4455,Z7342,Z166⟩,⟨(R Z1022 u92 92),Z5187,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2119 121),(R Z5673 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6730,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z462,Z4781,Z7585,Z462⟩,⟨(R u57 Z1242 57),(R (R Z5324 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2274 124),Z5799,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3454,Z6825,Z3454,Z3454⟩⟩,⟨⟨Z621,(R Z4931 u114 114),Z7803,Z621⟩,⟨(R u65 Z1692 65),(R (R (R Z5437 u27 27) u91 91) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3691,Z6924,Z3691,Z3691⟩⟩,⟨⟨Z859,Z5069,Z859,Z859⟩,⟨(R Z1894 u39 39),Z5518,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2758,Z6400,Z2758,Z2758⟩,⟨Z3975,Z7087,Z3975,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4119 u127 127),(R Z7193 u80 80),(R u1 Z13 1)⟩,⟨(R Z938 u27 27),Z5107,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1955,Z5563,Z1955,Z1955⟩,⟨Z2827,Z6488,Z2827,Z2827⟩⟩,⟨⟨Z293,(R Z4587 u127 127),(R Z7454 u80 80),Z293⟩,⟨Z1079,Z5227,Z1079,Z1079⟩,⟨(R Z2185 u122 122),(R (R Z5706 u100 100) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3231,Z6759,Z3231,Z3231⟩⟩,⟨⟨Z492,(R Z4826 u100 100),Z7623,Z492⟩,⟨(R u28 Z1411 28),(R Z5376 u114 114),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2342,(R Z5831 u127 127),Z2342,Z2342⟩,⟨Z3521,Z6864,Z3521,Z3521⟩⟩,⟨⟨Z685,Z4968,Z7832,Z685⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5460 u27 27) u91 91),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2635,Z6172,Z2635,Z2635⟩,⟨Z3754,Z6975,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4315 u27 27) u91 91),Z7258,(R u1 Z38 1)⟩,⟨Z977,(R (R Z5132 u100 100) u114 114),Z977,Z977⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5605,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2884,Z6604,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),(R Z4671 u127 127),(R Z7481 u80 80),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5276 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2222,Z5747,Z2222,Z2222⟩,⟨Z3355,(R Z6786 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u28 Z549 28),Z4868,Z7705,(R u28 Z549 28)⟩,⟨(R Z1496 u94 94),(R Z5402 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2402,(R (R Z5859 u114 114) u127 127),Z2402,Z2402⟩,⟨Z3585,Z6883,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z723 7),Z5008,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R (R Z5478 u27 27) u91 91),Z1820,Z1820⟩,⟨Z2661,Z6248,Z2661,Z2661⟩,⟨Z3805,Z7016,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4391,Z7288,(R u65 Z71 65)⟩,⟨Z1000,Z5162,Z1000,Z1000⟩,⟨(R Z2055 u39 39),Z5644,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2946 57),Z6704,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4753 u27 27) u91 91),Z7547,(R u65 Z424 65)⟩,⟨Z1207,(R Z5309 u127 127),Z1207,Z1207⟩,⟨Z2246,Z5780,Z2246,Z2246⟩,⟨Z3424,Z6810,Z3424,Z3424⟩⟩,⟨⟨Z581,Z4894,Z7787,Z581⟩,⟨Z1614,(R (R Z5424 u27 27) u91 91),Z1614,Z1614⟩,⟨Z2463,Z6004,Z2463,Z2463⟩,⟨Z3647,Z6900,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R (R (R (R Z5498 u27 27) u91 91) u114 114) u127 127),Z1836,Z1836⟩,⟨(R Z2692 u60 60),(R Z6328 u80 80),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3854,Z7048,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z4483 u100 100),Z7366,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1038,(R Z5202 u114 114),Z1038,Z1038⟩,⟨(R u121 Z2126 121),(R Z5680 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z6739,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,(R Z4793 u114 114),Z7601,Z472⟩,⟨(R u121 Z1271 121),Z5344,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2281,(R (R Z5806 u114 114) u127 127),Z2281,Z2281⟩,⟨Z3470,Z6837,Z3470,Z3470⟩⟩,⟨⟨Z635,(R Z4940 u100 100),Z7810,Z635⟩,⟨(R u65 Z1700 65),(R (R (R Z5442 u27 27) u91 91) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6080,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z6928,Z3708,Z3708⟩⟩,⟨⟨Z879,(R Z5082 u114 114),Z879,Z879⟩,⟨(R u103 Z1900 103),(R Z5528 u100 100),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R Z2767 u118 118),Z6420,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z4007,Z7137,Z4007,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4211,(R Z7198 u80 80),(R u1 Z17 1)⟩,⟨(R Z943 u27 27),Z5116,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1963,(R Z5573 u114 114),Z1963,Z1963⟩,⟨Z2836,Z6512,Z2836,Z2836⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4611,(R Z7459 u80 80),(R (R Z297 u69 69) u72 72)⟩,⟨(R u54 Z1095 54),(R (R Z5252 u100 100) u114 114),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2189,(R Z5724 u127 127),Z2189,Z2189⟩,⟨Z3317,Z6763,Z3317,Z3317⟩⟩,⟨⟨Z515,(R Z4842 u100 100),Z7631,Z515⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),Z5383,(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨(R u126 Z2377 126),(R Z5838 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,Z6868,Z3546,Z3546⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4975,Z7844,(R (R Z701 u80 80) u94 94)⟩,⟨Z1767,(R (R Z5465 u27 27) u91 91),Z1767,Z1767⟩,⟨Z2643,Z6188,Z2643,Z2643⟩,⟨Z3760,Z6980,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4339 u27 27) u91 91),Z7266,(R u1 Z42 1)⟩,⟨(R u28 Z981 28),(R (R Z5137 u100 100) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5625,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z2897,Z6636,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z342 7),(R Z4707 u127 127),Z7490,(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5286 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,(R Z5755 u114 114),Z2226,Z2226⟩,⟨Z3373,(R Z6791 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u28 Z554 28),Z4876,Z7724,(R u28 Z554 28)⟩,⟨Z1557,(R (R Z5407 u114 114) u127 127),Z1557,Z1557⟩,⟨Z2411,(R Z5870 u127 127),Z2411,Z2411⟩,⟨Z3594,Z6887,Z3594,Z3594⟩⟩,⟨⟨Z771,(R Z5023 u114 114),Z771,Z771⟩,⟨Z1824,(R (R Z5483 u27 27) u91 91),Z1824,Z1824⟩,⟨Z2665,Z6268,Z2665,Z2665⟩,⟨Z3821,Z7020,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4419 u127 127),(R Z7299 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1008,(R Z5171 u127 127),Z1008,Z1008⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5658 u100 100),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u121 Z2955 121),Z6714,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4761,Z7558,(R u65 Z431 65)⟩,⟨Z1223,(R (R Z5316 u27 27) u91 91),Z1223,Z1223⟩,⟨Z2253,(R Z5790 u114 114),Z2253,Z2253⟩,⟨Z3430,Z6814,Z3430,Z3430⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4908,Z7791,(R (R Z597 u80 80) u92 92)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5428 u27 27) u91 91),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6024,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3656,Z6911,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R Z5055 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1840,(R (R Z5503 u27 27) u91 91),Z1840,Z1840⟩,⟨(R u124 Z2710 124),Z6352,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3875,Z7064,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4515,Z7390,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R (R Z5210 u27 27) u91 91) u100 100),Z1049,Z1049⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5689 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6744,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z479,(R (R (R Z4801 u27 27) u91 91) u100 100),Z7607,Z479⟩,⟨(R u28 Z1290 28),Z5348,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2295,(R Z5815 u127 127),Z2295,Z2295⟩,⟨Z3475,Z6852,Z3475,Z3475⟩⟩,⟨⟨(R Z650 u69 69),Z4949,Z7815,(R Z650 u69 69)⟩,⟨Z1706,(R (R (R Z5446 u27 27) u91 91) u100 100),Z1706,Z1706⟩,⟨(R Z2556 u114 114),Z6108,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3715,(R Z6938 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z891,(R (R Z5089 u27 27) u91 91),Z891,Z891⟩,⟨(R u103 Z1909 103),Z5538,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6436,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4023,Z7149,Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4263,Z7210,(R u65 Z23 65)⟩,⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R Z5121 u114 114),(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨(R Z1973 u118 118),Z5578,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2850 u39 39),Z6572,(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨(R u7 Z308 7),Z4631,(R Z7465 u80 80),(R u7 Z308 7)⟩,⟨Z1114,(R Z5262 u114 114),Z1114,Z1114⟩,⟨Z2200,(R Z5731 u127 127),Z2200,Z2200⟩,⟨Z3322,Z6773,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z4852,Z7657,(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5390,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z5844,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,Z6874,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),Z4987,Z7850,(R u7 Z707 7)⟩,⟨(R Z1788 u39 39),(R (R Z5469 u27 27) u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2648,Z6212,Z2648,Z2648⟩,⟨Z3780,Z7003,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4351 u27 27) u91 91),Z7271,(R u65 Z63 65)⟩,⟨(R u28 Z985 28),Z5144,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2041,(R Z5632 u114 114),Z2041,Z2041⟩,⟨Z2914,Z6656,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z389 1),Z4734,Z7499,(R u1 Z389 1)⟩,⟨Z1182,Z5295,Z1182,Z1182⟩,⟨Z2235,(R Z5768 u114 114),Z2235,Z2235⟩,⟨Z3385,Z6798,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z560 28),(R Z4882 u127 127),Z7772,(R u28 Z560 28)⟩,⟨(R Z1579 u27 27),(R Z5414 u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2425 u39 39),Z5968,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3610,Z6892,Z3610,Z3610⟩⟩,⟨⟨Z777,Z5032,Z777,Z777⟩,⟨Z1828,(R (R (R Z5488 u27 27) u91 91) u114 114),Z1828,Z1828⟩,⟨Z2670,Z6288,Z2670,Z2670⟩,⟨Z3829,Z7024,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z161,Z4439,Z7328,Z161⟩,⟨(R Z1017 u92 92),(R Z5180 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2095 57),(R Z5665 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),Z6724,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z453,Z4773,Z7575,Z453⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R Z5320 u27 27) u91 91),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R Z2267 u60 60),(R Z5795 u127 127),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3446,Z6821,Z3446,Z3446⟩⟩,⟨⟨Z609,Z4921,Z7799,Z609⟩,⟨(R u1 Z1663 1),(R (R Z5433 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6040,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3668,Z6918,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z851 65),Z5063,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,Z5513,Z1876,Z1876⟩,⟨(R u54 Z2723 54),Z6376,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3883,(R Z7074 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z247,(R Z4531 u114 114),(R Z7416 u80 80),Z247⟩,⟨Z1067,(R (R Z5214 u27 27) u91 91),Z1067,Z1067⟩,⟨Z2163,(R (R Z5694 u100 100) u114 114),Z2163,Z2163⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z6749 u80 80),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4805 u27 27) u91 91),Z7612,Z483⟩,⟨Z1322,(R (R Z5357 u100 100) u114 114),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z5820,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z6856,Z3498,Z3498⟩⟩,⟨⟨Z654,(R (R Z4956 u27 27) u91 91),Z7823,Z654⟩,⟨Z1726,(R (R (R Z5451 u27 27) u91 91) u100 100),Z1726,Z1726⟩,⟨Z2613,Z6124,Z2613,Z2613⟩,⟨Z3721,(R Z6942 u80 80),Z3721,Z3721⟩⟩,⟨⟨Z902,(R (R Z5093 u27 27) u91 91),Z902,Z902⟩,⟨Z1924,Z5551,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6452,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R (R Z4063 u27 27) u91 91),Z7155,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4091,Z7181,(R u1 Z6 1)⟩,⟨(R Z914 u114 114),(R (R Z5098 u27 27) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1937,(R Z5560 u114 114),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6476,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z271,Z4559,(R Z7440 u80 80),Z271⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5219 u27 27) u91 91),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2177,(R (R Z5701 u100 100) u127 127),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6756,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z489,(R (R Z4810 u27 27) u91 91),Z7617,Z489⟩,⟨(R u28 Z1405 28),Z5369,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2334,(R (R Z5827 u114 114) u127 127),Z2334,Z2334⟩,⟨Z3506,Z6861,Z3506,Z3506⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4961 u27 27) u91 91),Z7829,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5457 u27 27) u91 91),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2632,Z6152,Z2632,Z2632⟩,⟨Z3737,Z6968,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4283,Z7225,Z35⟩,⟨Z973,(R Z5128 u100 100),Z973,Z973⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5594 u100 100),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6592,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4651 u114 114),(R Z7472 u80 80),(R u7 Z335 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5271 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2214,(R (R Z5742 u114 114) u127 127),Z2214,Z2214⟩,⟨Z3351,(R Z6780 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z546,(R Z4862 u114 114),Z7697,Z546⟩,⟨Z1487,(R Z5396 u127 127),Z1487,Z1487⟩,⟨(R u126 Z2394 126),(R Z5854 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,Z6879,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z719 7),(R Z4998 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u103 Z1808 103),(R (R (R Z5475 u27 27) u91 91) u114 114),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2658,(R Z6236 u80 80),Z2658,Z2658⟩,⟨Z3795,Z7011,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4379,Z7284,(R u65 Z68 65)⟩,⟨(R u28 Z990 28),(R Z5159 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2052 u39 39),(R Z5640 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2929 u128 128),Z6684,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4745 u114 114),Z7542,(R u65 Z418 65)⟩,⟨Z1203,Z5304,Z1203,Z1203⟩,⟨Z2242,(R Z5776 u114 114),Z2242,Z2242⟩,⟨Z3412,Z6804,Z3412,Z3412⟩⟩,⟨⟨(R u28 Z566 28),(R Z4890 u114 114),Z7779,(R u28 Z566 28)⟩,⟨Z1606,(R (R Z5421 u27 27) u91 91),Z1606,Z1606⟩,⟨Z2454,Z5988,Z2454,Z2454⟩,⟨Z3642,Z6897,Z3642,Z3642⟩⟩,⟨⟨Z783,(R Z5044 u114 114),Z783,Z783⟩,⟨Z1833,(R (R (R Z5494 u27 27) u91 91) u114 114),Z1833,Z1833⟩,⟨Z2685,(R Z6308 u80 80),Z2685,Z2685⟩,⟨Z3839,Z7035,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z181,Z4457,Z7348,Z181⟩,⟨Z1023,(R Z5191 u127 127),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R (R Z5674 u100 100) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6731,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z467,(R (R Z4784 u27 27) u91 91),Z7586,Z467⟩,⟨(R u57 Z1254 57),(R (R (R Z5326 u27 27) u91 91) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2275,(R Z5802 u114 114),Z2275,Z2275⟩,⟨Z3456,Z6827,Z3456,Z3456⟩⟩,⟨⟨Z623,Z4932,Z7806,Z623⟩,⟨(R u65 Z1694 65),(R (R Z5438 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3694,Z6925,Z3694,Z3694⟩⟩,⟨⟨Z864,(R (R Z5073 u27 27) u91 91),Z864,Z864⟩,⟨(R Z1895 u39 39),(R Z5520 u127 127),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2761,Z6404,Z2761,Z2761⟩,⟨(R (R Z3989 u27 27) u91 91),Z7091,(R (R Z3989 u27 27) u91 91),(R (R Z3989 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4177,(R Z7194 u80 80),(R u1 Z14 1)⟩,⟨Z940,Z5111,Z940,Z940⟩,⟨Z1957,(R Z5565 u127 127),Z1957,Z1957⟩,⟨Z2829,Z6492,Z2829,Z2829⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4591,(R Z7456 u80 80),(R (R Z294 u69 69) u72 72)⟩,⟨Z1082,Z5231,Z1082,Z1082⟩,⟨(R Z2186 u122 122),(R Z5711 u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6760,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4838 u100 100),Z7624,Z493⟩,⟨(R u28 (R Z1415 u27 27) 28),Z5378,(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨Z2344,Z5832,Z2344,Z2344⟩,⟨Z3524,Z6865,Z3524,Z3524⟩⟩,⟨⟨Z687,Z4971,Z7835,Z687⟩,⟨(R Z1763 u114 114),(R (R Z5461 u27 27) u91 91),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2637,(R Z6176 u80 80),Z2637,Z2637⟩,⟨Z3756,Z6976,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4317 u27 27) u91 91),Z7261,(R u1 Z39 1)⟩,⟨(R u28 Z978 28),(R Z5133 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5613,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z2885,Z6620,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R Z4679 u114 114),(R Z7483 u80 80),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5279 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2223,(R Z5749 u127 127),Z2223,Z2223⟩,⟨Z3357,(R Z6788 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z551,Z4869,Z7708,Z551⟩,⟨(R Z1497 u94 94),(R Z5403 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2404,(R (R Z5861 u114 114) u127 127),Z2404,Z2404⟩,⟨Z3586,Z6884,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z725 7),(R Z5015 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,(R (R (R Z5480 u27 27) u91 91) u127 127),Z1821,Z1821⟩,⟨Z2662,Z6252,Z2662,Z2662⟩,⟨Z3806,Z7017,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z87,Z4393,Z7289,Z87⟩,⟨Z1002,(R Z5166 u114 114),Z1002,Z1002⟩,⟨(R u103 Z2058 103),Z5647,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2947 57),Z6708,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4755,Z7548,(R u65 Z427 65)⟩,⟨Z1208,(R Z5311 u127 127),Z1208,Z1208⟩,⟨Z2247,Z5783,Z2247,Z2247⟩,⟨Z3425,Z6811,Z3425,Z3425⟩⟩,⟨⟨Z587,(R Z4902 u127 127),Z7788,Z587⟩,⟨(R u28 Z1623 28),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2472,Z6008,Z2472,Z2472⟩,⟨Z3649,Z6908,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R Z5050 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R (R Z5499 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u124 Z2697 124),(R Z6332 u80 80),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3861,Z7055,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z4485 u100 100),Z7372,(R (R Z191 u67 67) u100 100)⟩,⟨Z1044,Z5204,Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z5683 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z6740,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,Z4796,Z7603,Z476⟩,⟨(R u121 Z1279 121),Z5345,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2284 124),Z5807,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3471,Z6848,Z3471,Z3471⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4946 u114 114),Z7812,(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),(R (R (R Z5443 u27 27) u91 91) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6084,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,Z6929,Z3710,Z3710⟩⟩,⟨⟨Z882,Z5085,Z882,Z882⟩,⟨Z1902,(R (R Z5531 u100 100) u127 127),Z1902,Z1902⟩,⟨(R Z2769 u118 118),Z6424,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z4011,Z7145,Z4011,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4223,(R Z7199 u80 80),(R u1 Z18 1)⟩,⟨Z947,Z5117,Z947,Z947⟩,⟨Z1965,(R Z5574 u114 114),Z1965,Z1965⟩,⟨Z2843,Z6516,Z2843,Z2843⟩⟩,⟨⟨(R Z298 u69 69),(R Z4619 u127 127),(R Z7461 u80 80),(R Z298 u69 69)⟩,⟨Z1103,(R Z5254 u100 100),Z1103,Z1103⟩,⟨Z2194,Z5725,Z2194,Z2194⟩,⟨Z3318,(R Z6764 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4843 u100 100) u114 114),Z7632,(R Z517 u27 27)⟩,⟨(R (R u28 Z1420 28) u60 60),(R Z5384 u114 114),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R u126 Z2380 126),(R Z5839 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,Z6869,Z3547,Z3547⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4983,Z7845,(R (R Z702 u80 80) u94 94)⟩,⟨Z1773,(R (R Z5466 u27 27) u91 91),Z1773,Z1773⟩,⟨Z2645,Z6192,Z2645,Z2645⟩,⟨Z3762,Z6981,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4343 u27 27) u91 91),Z7267,(R u1 Z43 1)⟩,⟨Z982,Z5138,Z982,Z982⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5627,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R Z2903 u64 64),Z6644,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4711,Z7493,(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5288,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z5761,Z2230,Z2230⟩,⟨Z3375,(R Z6792 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u28 Z556 28),(R Z4877 u114 114),Z7730,(R u28 Z556 28)⟩,⟨Z1568,Z5409,Z1568,Z1568⟩,⟨Z2413,Z5956,Z2413,Z2413⟩,⟨Z3595,Z6888,Z3595,Z3595⟩⟩,⟨⟨Z773,Z5026,Z773,Z773⟩,⟨Z1825,(R (R Z5484 u27 27) u91 91),Z1825,Z1825⟩,⟨Z2666,Z6272,Z2666,Z2666⟩,⟨Z3823,Z7021,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4427,(R Z7300 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1009,Z5173,Z1009,Z1009⟩,⟨Z2083,(R Z5659 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6715,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4762 u114 114),Z7561,Z436⟩,⟨Z1226,(R (R Z5317 u27 27) u91 91),Z1226,Z1226⟩,⟨Z2255,Z5791,Z2255,Z2255⟩,⟨Z3441,Z6815,Z3441,Z3441⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4911,Z7795,(R (R Z598 u80 80) u92 92)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5430 u27 27) u91 91) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2481,Z6028,Z2481,Z2481⟩,⟨Z3661,Z6912,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),Z5057,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1842,(R (R (R Z5505 u27 27) u91 91) u127 127),Z1842,Z1842⟩,⟨(R (R Z2715 u100 100) u114 114),Z6356,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3880,(R Z7069 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4519,Z7396,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R (R Z5211 u27 27) u91 91),Z1054,Z1054⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5690 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u124 Z3105 124),Z6745,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z480,(R (R Z4802 u27 27) u91 91),Z7608,Z480⟩,⟨(R u28 Z1291 28),(R Z5351 u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2310,(R Z5817 u114 114),Z2310,Z2310⟩,⟨Z3488,Z6853,Z3488,Z3488⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4952 u27 27) u91 91),Z7816,(R (R Z651 u69 69) u79 79)⟩,⟨Z1712,(R (R (R Z5447 u27 27) u91 91) u100 100),Z1712,Z1712⟩,⟨(R u54 Z2566 54),(R Z6112 u80 80),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3716,(R Z6939 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z892,(R (R (R Z5090 u27 27) u91 91) u100 100),Z892,Z892⟩,⟨(R u103 Z1911 103),(R Z5541 u127 127),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6440,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4035,Z7150,Z4035,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4267 u100 100),Z7219,(R u65 Z31 65)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5122,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R Z1974 u118 118),(R Z5580 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2851 u39 39),Z6576,(R Z2851 u39 39),(R Z2851 u39 39)⟩⟩,⟨⟨(R u7 Z309 7),Z4633,(R Z7466 u80 80),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),Z5263,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,(R Z5732 u114 114),Z2207,Z2207⟩,⟨Z3325,Z6774,Z3325,Z3325⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4853 u114 114),Z7660,(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5391 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R Z5846 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,Z6875,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R Z4990 u127 127),Z7852,(R u7 Z710 7)⟩,⟨(R Z1790 u39 39),(R (R Z5470 u27 27) u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2649,Z6216,Z2649,Z2649⟩,⟨Z3782,Z7005,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4355 u27 27) u91 91),Z7273,(R u65 Z64 65)⟩,⟨Z986,Z5148,Z986,Z986⟩,⟨Z2042,Z5634,Z2042,Z2042⟩,⟨Z2923,Z6664,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z392 1),Z4735,Z7520,(R u1 Z392 1)⟩,⟨Z1193,(R Z5298 u114 114),Z1193,Z1193⟩,⟨Z2236,Z5770,Z2236,Z2236⟩,⟨Z3386,Z6799,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z562 28),(R Z4883 u114 114),Z7774,(R u28 Z562 28)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R Z5416 u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R Z2426 u39 39),(R Z5972 u80 80),(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3611,Z6893,Z3611,Z3611⟩⟩,⟨⟨Z779,(R Z5036 u114 114),Z779,Z779⟩,⟨Z1829,(R (R Z5489 u27 27) u91 91),Z1829,Z1829⟩,⟨Z2672,Z6292,Z2672,Z2672⟩,⟨Z3830,Z7025,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z162,Z4443,Z7334,Z162⟩,⟨(R Z1018 u92 92),Z5183,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u121 Z2112 121),(R (R Z5666 u100 100) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2960 121),Z6725,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z456,Z4774,Z7576,Z456⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R (R Z5321 u27 27) u91 91) u114 114),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2269,(R Z5796 u114 114),Z2269,Z2269⟩,⟨Z3449,Z6822,Z3449,Z3449⟩⟩,⟨⟨Z615,Z4924,Z7800,Z615⟩,⟨(R u1 Z1666 1),(R (R Z5434 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6044 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3670,Z6919,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),Z5064,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5514,Z1879,Z1879⟩,⟨(R u54 Z2729 54),Z6380,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3884,(R Z7075 u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z267,Z4539,(R Z7419 u80 80),Z267⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5215 u27 27) u91 91),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2166,(R (R Z5695 u100 100) u114 114),Z2166,Z2166⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6750,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z485,(R (R Z4806 u27 27) u91 91),Z7613,Z485⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5359 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5822 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,Z6857,Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R Z4957 u27 27) u91 91),Z7824,Z657⟩,⟨Z1729,(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),Z1729,Z1729⟩,⟨Z2619,Z6128,Z2619,Z2619⟩,⟨Z3722,Z6947,Z3722,Z3722⟩⟩,⟨⟨Z904,(R (R Z5094 u27 27) u91 91),Z904,Z904⟩,⟨Z1925,Z5552,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6460,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨(R Z4075 u100 100),Z7156,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4095,(R Z7189 u80 80),(R u1 Z7 1)⟩,⟨(R Z915 u114 114),(R (R Z5099 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1952,Z5561,Z1952,Z1952⟩,⟨Z2825,Z6480,Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4567 u114 114),(R Z7441 u80 80),Z290⟩,⟨Z1076,(R (R (R Z5221 u27 27) u91 91) u127 127),Z1076,Z1076⟩,⟨Z2180,(R Z5702 u100 100),Z2180,Z2180⟩,⟨(R u126 Z3198 126),Z6757,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z490,(R (R (R Z4812 u27 27) u91 91) u127 127),Z7620,Z490⟩,⟨(R u28 Z1406 28),Z5370,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2336,Z5828,Z2336,Z2336⟩,⟨Z3517,Z6862,Z3517,Z3517⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4963 u27 27) u91 91),Z7830,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1760 u100 100),(R (R (R Z5458 u27 27) u91 91) u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2633,Z6160,Z2633,Z2633⟩,⟨Z3739,Z6969,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4291 u114 114),Z7239,(R u1 Z36 1)⟩,⟨(R u28 Z975 28),(R Z5129 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5601,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2878,Z6596,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),Z4659,(R Z7479 u80 80),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5272,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2217,Z5744,Z2217,Z2217⟩,⟨Z3352,(R Z6784 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z547,Z4865,Z7698,Z547⟩,⟨Z1490,(R Z5397 u114 114),Z1490,Z1490⟩,⟨Z2396,(R (R Z5856 u114 114) u127 127),Z2396,Z2396⟩,⟨Z3582,Z6881,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z720 7),(R Z5006 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5476 u27 27) u91 91),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2659,Z6240,Z2659,Z2659⟩,⟨Z3799,Z7012,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4383,Z7285,(R u65 Z69 65)⟩,⟨Z997,Z5160,Z997,Z997⟩,⟨(R Z2053 u39 39),(R (R Z5642 u114 114) u127 127),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6688,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4748,Z7543,(R u65 Z421 65)⟩,⟨Z1205,(R Z5306 u127 127),Z1205,Z1205⟩,⟨Z2243,(R (R Z5778 u114 114) u127 127),Z2243,Z2243⟩,⟨Z3413,Z6806,Z3413,Z3413⟩⟩,⟨⟨Z574,(R Z4891 u114 114),Z7780,Z574⟩,⟨(R u28 Z1611 28),(R (R Z5422 u27 27) u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2459,Z5996,Z2459,Z2459⟩,⟨Z3644,Z6898,Z3644,Z3644⟩⟩,⟨⟨Z784,(R (R Z5046 u114 114) u127 127),Z784,Z784⟩,⟨Z1834,(R (R (R Z5495 u27 27) u91 91) u114 114),Z1834,Z1834⟩,⟨Z2689,(R Z6316 u80 80),Z2689,Z2689⟩,⟨Z3840,(R Z7038 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4459,Z7350,(R (R Z188 u67 67) u72 72)⟩,⟨Z1025,(R (R Z5193 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u121 Z2123 121),(R Z5676 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R Z6733 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z469,(R Z4787 u100 100),Z7597,Z469⟩,⟨(R u121 Z1268 121),(R Z5334 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2278 124),(R Z5803 u114 114),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3458,Z6831,Z3458,Z3458⟩⟩,⟨⟨Z625,Z4933,Z7808,Z625⟩,⟨(R u65 Z1695 65),(R (R Z5439 u27 27) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z6926,Z3696,Z3696⟩⟩,⟨⟨Z875,Z5077,Z875,Z875⟩,⟨(R Z1897 u39 39),(R Z5524 u100 100),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2764,Z6408,Z2764,Z2764⟩,⟨(R (R Z3991 u27 27) u91 91),Z7109,(R (R Z3991 u27 27) u91 91),(R (R Z3991 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4193 u27 27) u91 91),(R Z7195 u80 80),(R u1 Z15 1)⟩,⟨(R Z941 u27 27),(R Z5114 u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1959,(R Z5571 u127 127),Z1959,Z1959⟩,⟨Z2830,Z6500,Z2830,Z2830⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4595,(R Z7457 u80 80),(R (R Z295 u69 69) u72 72)⟩,⟨Z1088,Z5238,Z1088,Z1088⟩,⟨(R Z2187 u122 122),Z5712,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6761,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z500,(R Z4839 u100 100),Z7625,Z500⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),Z5379,(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨Z2346,(R Z5834 u127 127),Z2346,Z2346⟩,⟨Z3525,Z6866,Z3525,Z3525⟩⟩,⟨⟨Z696,Z4972,Z7837,Z696⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5463 u27 27) u91 91) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2640,Z6180,Z2640,Z2640⟩,⟨Z3758,Z6977,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4319 u27 27) u91 91),Z7262,(R u1 Z40 1)⟩,⟨(R u28 Z979 28),(R Z5134 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z5619 u114 114),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z2888,Z6628,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R Z4683 u114 114),(R Z7484 u80 80),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5282,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2224,Z5753,Z2224,Z2224⟩,⟨Z3359,(R Z6789 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u28 Z552 28),(R Z4870 u114 114),Z7714,(R u28 Z552 28)⟩,⟨(R Z1498 u94 94),(R Z5404 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2407,(R Z5865 u127 127),Z2407,Z2407⟩,⟨Z3589,Z6885,Z3589,Z3589⟩⟩,⟨⟨Z769,Z5017,Z769,Z769⟩,⟨Z1822,(R (R Z5481 u27 27) u91 91),Z1822,Z1822⟩,⟨Z2663,Z6260,Z2663,Z2663⟩,⟨Z3808,Z7018,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4399 u114 114),(R Z7294 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,Z5167,Z1003,Z1003⟩,⟨(R u103 Z2059 103),(R Z5651 u127 127),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6712,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4756 u100 100),Z7549,(R u65 Z428 65)⟩,⟨Z1219,(R (R Z5314 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2249,(R Z5785 u127 127),Z2249,Z2249⟩,⟨Z3427,Z6812,Z3427,Z3427⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4905,Z7789,(R (R Z593 u80 80) u92 92)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5426 u27 27) u91 91),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6012,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3651,Z6909,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z5051,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R (R Z5500 u27 27) u91 91),Z1838,Z1838⟩,⟨Z2699,(R Z6340 u80 80),Z2699,Z2699⟩,⟨Z3866,Z7060,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z4487 u100 100),Z7375,(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨Z1046,(R (R Z5208 u27 27) u91 91),Z1046,Z1046⟩,⟨Z2131,(R (R Z5686 u100 100) u127 127),Z2131,Z2131⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6741,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z477,(R (R Z4799 u27 27) u91 91),Z7604,Z477⟩,⟨(R u121 Z1280 121),(R Z5346 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2287 124),(R Z5810 u127 127),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3472,Z6849,Z3472,Z3472⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4947,Z7813,(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),(R (R (R Z5444 u27 27) u91 91) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6092,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3712,Z6931,Z3712,Z3712⟩⟩,⟨⟨Z885,(R Z5087 u127 127),Z885,Z885⟩,⟨Z1903,Z5534,Z1903,Z1903⟩,⟨(R Z2770 u118 118),Z6428,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z4019,Z7147,Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4227,(R Z7200 u80 80),(R u65 Z21 65)⟩,⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z5118,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1968,(R (R Z5576 u114 114) u127 127),Z1968,Z1968⟩,⟨(R Z2848 u39 39),Z6524,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4625 u114 114),(R Z7463 u80 80),(R u7 Z304 7)⟩,⟨Z1105,(R Z5255 u100 100),Z1105,Z1105⟩,⟨Z2196,(R Z5726 u114 114),Z2196,Z2196⟩,⟨Z3319,Z6771,Z3319,Z3319⟩⟩,⟨⟨(R Z518 u27 27),(R Z4845 u100 100),Z7655,(R Z518 u27 27)⟩,⟨Z1447,Z5387,Z1447,Z1447⟩,⟨(R u126 Z2382 126),(R Z5840 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,Z6871,Z3550,Z3550⟩⟩,⟨⟨(R Z703 u94 94),Z4984,Z7846,(R Z703 u94 94)⟩,⟨Z1779,(R (R (R Z5467 u27 27) u91 91) u114 114),Z1779,Z1779⟩,⟨Z2646,Z6200,Z2646,Z2646⟩,⟨Z3763,Z6987,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4345 u27 27) u91 91) u114 114),Z7269,(R u1 Z44 1)⟩,⟨Z983,Z5141,Z983,Z983⟩,⟨(R u103 Z2024 103),Z5628,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2910,Z6648,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z344 7),(R Z4727 u127 127),Z7497,(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5292 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,(R Z5762 u114 114),Z2232,Z2232⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z558 28),Z4878,Z7769,(R u28 Z558 28)⟩,⟨(R Z1574 u27 27),(R Z5411 u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2417,Z5960,Z2417,Z2417⟩,⟨Z3596,Z6889,Z3596,Z3596⟩⟩,⟨⟨Z774,(R Z5030 u114 114),Z774,Z774⟩,⟨Z1826,(R (R Z5485 u27 27) u91 91),Z1826,Z1826⟩,⟨Z2667,Z6276,Z2667,Z2667⟩,⟨Z3824,Z7022,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,Z4431,(R Z7302 u80 80),Z141⟩,⟨Z1012,(R Z5178 u114 114),Z1012,Z1012⟩,⟨(R u57 Z2086 57),(R Z5660 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z6718,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,Z4768,Z7564,Z440⟩,⟨(R (R Z1229 u72 72) u87 87),(R (R Z5318 u27 27) u91 91),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2257,Z5792,Z2257,Z2257⟩,⟨Z3443,Z6816,Z3443,Z3443⟩⟩,⟨⟨Z599,Z4914,Z7796,Z599⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5431 u27 27) u91 91) u100 100),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2491,Z6032,Z2491,Z2491⟩,⟨Z3663,Z6915,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5058 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1844,(R (R (R Z5507 u27 27) u91 91) u127 127),Z1844,Z1844⟩,⟨Z2719,Z6360,Z2719,Z2719⟩,⟨Z3881,(R Z7071 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4523,(R Z7403 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R (R Z5212 u27 27) u91 91),Z1056,Z1056⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5692 u100 100) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6746,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z481,(R (R Z4803 u27 27) u91 91),Z7609,Z481⟩,⟨(R u28 Z1302 28),(R Z5352 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,Z6854,Z3489,Z3489⟩⟩,⟨⟨Z652,(R (R Z4953 u27 27) u91 91),Z7817,Z652⟩,⟨Z1723,(R (R (R (R Z5448 u27 27) u91 91) u100 100) u114 114),Z1723,Z1723⟩,⟨Z2576,Z6116,Z2576,Z2576⟩,⟨Z3718,(R Z6940 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z895,(R (R Z5091 u27 27) u91 91),Z895,Z895⟩,⟨Z1914,(R Z5545 u114 114),Z1914,Z1914⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6444,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4047 u127 127),Z7151,(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4271,Z7220,(R u65 Z32 65)⟩,⟨Z970,Z5123,Z970,Z970⟩,⟨(R Z1975 u118 118),Z5581,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2852,Z6580,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z312 7),Z4635,(R Z7469 u80 80),(R u7 Z312 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5264,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2210,(R Z5738 u114 114),Z2210,Z2210⟩,⟨Z3326,Z6775,Z3326,Z3326⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z4856,Z7665,(R (R Z543 u67 67) u91 91)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5392,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z5847,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3566,Z6876,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),(R Z4992 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1791 u39 39),(R (R (R Z5472 u27 27) u91 91) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2652,Z6224,Z2652,Z2652⟩,⟨Z3783,Z7006,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4359 u27 27) u91 91),Z7276,(R u65 Z65 65)⟩,⟨(R u28 Z987 28),(R Z5151 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,Z5635,Z2044,Z2044⟩,⟨(R (R Z2925 u118 118) u128 128),Z6668,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4736 u27 27) u91 91),Z7535,(R u1 Z398 1)⟩,⟨Z1195,(R Z5299 u114 114),Z1195,Z1195⟩,⟨Z2238,Z5771,Z2238,Z2238⟩,⟨Z3388,Z6801,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z563 28),Z4886,Z7775,(R u28 Z563 28)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5418 u27 27) u91 91),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R Z2427 u39 39),Z5976,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩,⟨⟨Z780,Z5039,Z780,Z780⟩,⟨Z1830,(R (R Z5490 u27 27) u91 91),Z1830,Z1830⟩,⟨Z2676,(R Z6296 u80 80),Z2676,Z2676⟩,⟨Z3833,Z7026,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z163,(R Z4447 u114 114),Z7338,Z163⟩,⟨(R Z1020 u92 92),Z5184,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2115 121),(R Z5668 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6726,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,Z4776,Z7580,Z459⟩,⟨(R (R Z1233 u72 72) u87 87),(R (R Z5322 u27 27) u91 91),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R u124 Z2271 124),Z5797,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3451,Z6823,Z3451,Z3451⟩⟩,⟨⟨Z618,Z4927,Z7801,Z618⟩,⟨(R u1 Z1672 1),(R (R Z5435 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6048,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3689,Z6920,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z854 65),(R Z5067 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z5516,Z1888,Z1888⟩,⟨Z2735,Z6384,Z2735,Z2735⟩,⟨Z3885,(R Z7078 u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z268,Z4543,(R Z7421 u80 80),Z268⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5216 u27 27) u91 91) u114 114),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2167,(R (R (R Z5697 u100 100) u114 114) u127 127),Z2167,Z2167⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6751,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z486,(R (R (R Z4807 u27 27) u91 91) u114 114),Z7614,Z486⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5363,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),(R Z5823 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,Z6858,Z3501,Z3501⟩⟩,⟨⟨Z663,(R (R Z4958 u27 27) u91 91),Z7825,Z663⟩,⟨Z1735,(R (R Z5454 u27 27) u91 91),Z1735,Z1735⟩,⟨Z2620,Z6136,Z2620,Z2620⟩,⟨Z3729,Z6965,Z3729,Z3729⟩⟩,⟨⟨Z907,(R (R Z5095 u27 27) u91 91),Z907,Z907⟩,⟨(R u54 Z1927 54),Z5556,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6464,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z4079,Z7163,Z4079,Z4079⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4099 u114 114),(R Z7191 u80 80),(R u1 Z12 1)⟩,⟨(R Z916 u114 114),(R (R (R Z5101 u27 27) u91 91) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1954,Z5562,Z1954,Z1954⟩,⟨Z2826,Z6484,Z2826,Z2826⟩⟩,⟨⟨Z292,Z4575,(R Z7453 u80 80),Z292⟩,⟨Z1077,Z5222,Z1077,Z1077⟩,⟨(R Z2183 u122 122),(R (R Z5704 u100 100) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6758,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z491,Z4818,Z7621,Z491⟩,⟨(R u28 Z1408 28),Z5374,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2339,Z5829,Z2339,Z2339⟩,⟨Z3519,Z6863,Z3519,Z3519⟩⟩,⟨⟨Z683,(R (R (R Z4965 u27 27) u91 91) u127 127),Z7831,Z683⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5459 u27 27) u91 91),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2634,Z6168,Z2634,Z2634⟩,⟨Z3741,Z6973,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4311 u127 127),Z7244,(R u1 Z37 1)⟩,⟨Z976,(R Z5131 u100 100),Z976,Z976⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5602 u114 114),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u54 Z2882 54),Z6600,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4663,(R Z7480 u80 80),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5274,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2219,(R Z5746 u127 127),Z2219,Z2219⟩,⟨Z3353,(R Z6785 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z548,(R Z4867 u127 127),Z7701,Z548⟩,⟨(R Z1495 u94 94),Z5399,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,(R Z5857 u114 114),Z2401,Z2401⟩,⟨Z3583,Z6882,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z722 7),Z5007,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R (R Z5477 u27 27) u91 91),Z1819,Z1819⟩,⟨Z2660,Z6244,Z2660,Z2660⟩,⟨Z3803,Z7014,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4387,Z7286,(R u65 Z70 65)⟩,⟨Z999,Z5161,Z999,Z999⟩,⟨(R Z2054 u39 39),Z5643,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2941 57),Z6692,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4752,Z7545,(R u65 Z422 65)⟩,⟨Z1206,Z5307,Z1206,Z1206⟩,⟨Z2244,Z5779,Z2244,Z2244⟩,⟨Z3422,Z6807,Z3422,Z3422⟩⟩,⟨⟨Z576,(R (R Z4893 u114 114) u127 127),Z7781,Z576⟩,⟨(R u28 Z1612 28),(R (R Z5423 u27 27) u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2461,Z6000,Z2461,Z2461⟩,⟨Z3645,Z6899,Z3645,Z3645⟩⟩,⟨⟨Z811,Z5047,Z811,Z811⟩,⟨Z1835,(R (R (R Z5496 u27 27) u91 91) u114 114),Z1835,Z1835⟩,⟨(R Z2691 u60 60),(R Z6324 u80 80),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3841,Z7044,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4467 u127 127),Z7364,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1032,Z5198,Z1032,Z1032⟩,⟨(R u121 Z2125 121),(R (R Z5679 u100 100) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z6734,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z470,Z4788,Z7598,Z470⟩,⟨(R u121 Z1270 121),(R Z5340 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2280 124),(R Z5804 u114 114),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3469,Z6835,Z3469,Z3469⟩⟩,⟨⟨Z631,(R (R Z4937 u27 27) u91 91),Z7809,Z631⟩,⟨(R u65 Z1698 65),(R (R Z5440 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z6076,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3707,Z6927,Z3707,Z3707⟩⟩,⟨⟨Z877,Z5078,Z877,Z877⟩,⟨(R u103 Z1898 103),(R (R Z5526 u100 100) u114 114),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R Z2766 u118 118),Z6416,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3999,Z7124,Z3999,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4195 u27 27) u91 91),(R Z7197 u80 80),(R u1 Z16 1)⟩,⟨(R Z942 u27 27),(R Z5115 u100 100),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1961,(R Z5572 u114 114),Z1961,Z1961⟩,⟨Z2834,Z6508,Z2834,Z2834⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4607,(R Z7458 u80 80),(R (R Z296 u69 69) u72 72)⟩,⟨(R u54 Z1089 54),Z5243,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2188 u122 122),Z5717,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6762,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4840 u100 100),Z7630,(R Z514 u27 27)⟩,⟨(R (R u28 (R Z1418 u27 27) 28) u60 60),Z5382,(R (R u28 (R Z1418 u27 27) 28) u60 60),(R (R u28 (R Z1418 u27 27) 28) u60 60)⟩,⟨Z2347,(R Z5836 u127 127),Z2347,Z2347⟩,⟨Z3545,Z6867,Z3545,Z3545⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4973 u114 114),Z7843,(R (R Z699 u80 80) u94 94)⟩,⟨Z1765,(R (R Z5464 u27 27) u91 91),Z1765,Z1765⟩,⟨Z2642,Z6184,Z2642,Z2642⟩,⟨Z3759,Z6979,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4327 u27 27) u91 91),Z7265,(R u1 Z41 1)⟩,⟨Z980,(R Z5135 u100 100),Z980,Z980⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5622,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u54 Z2890 54),Z6632,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4691 u114 114) u127 127),(R Z7487 u80 80),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5284 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2225,Z5754,Z2225,Z2225⟩,⟨Z3372,(R Z6790 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z553,(R Z4875 u127 127),Z7723,Z553⟩,⟨Z1553,(R Z5405 u114 114),Z1553,Z1553⟩,⟨Z2408,(R Z5867 u127 127),Z2408,Z2408⟩,⟨Z3591,(R Z6886 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z770,Z5018,Z770,Z770⟩,⟨Z1823,(R (R (R Z5482 u27 27) u91 91) u114 114),Z1823,Z1823⟩,⟨Z2664,Z6264,Z2664,Z2664⟩,⟨Z3818,Z7019,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4411,(R Z7295 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1006,Z5168,Z1006,Z1006⟩,⟨Z2070,(R (R Z5657 u100 100) u114 114),Z2070,Z2070⟩,⟨(R u121 Z2954 121),Z6713,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4758,Z7557,(R u65 Z430 65)⟩,⟨Z1221,(R (R (R Z5315 u27 27) u91 91) u100 100),Z1221,Z1221⟩,⟨Z2251,(R Z5787 u127 127),Z2251,Z2251⟩,⟨Z3428,Z6813,Z3428,Z3428⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4906 u27 27) u91 91),Z7790,(R (R Z595 u80 80) u92 92)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5427 u27 27) u91 91),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6020,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3653,Z6910,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),(R Z5053 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,(R (R (R Z5502 u27 27) u91 91) u127 127),Z1839,Z1839⟩,⟨(R u124 Z2701 124),(R Z6348 u80 80),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3868,Z7061,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4511 u100 100) u127 127),Z7389,(R (R Z193 u72 72) u100 100)⟩,⟨Z1047,(R (R Z5209 u27 27) u91 91),Z1047,Z1047⟩,⟨Z2151,(R (R Z5687 u100 100) u114 114),Z2151,Z2151⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6743,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z478,(R (R Z4800 u27 27) u91 91),Z7605,Z478⟩,⟨Z1288,Z5347,Z1288,Z1288⟩,⟨(R Z2290 u100 100),Z5811,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3473,Z6851,Z3473,Z3473⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4948,Z7814,(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),(R (R (R Z5445 u27 27) u91 91) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6100,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3713,(R Z6933 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z887,(R (R Z5088 u27 27) u91 91),Z887,Z887⟩,⟨Z1905,Z5537,Z1905,Z1905⟩,⟨Z2771,Z6432,Z2771,Z2771⟩,⟨Z4021,Z7148,Z4021,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4251 u127 127),Z7208,(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u87 87),Z5120,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z1971 u118 118),Z5577,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2849 u39 39),Z6532,(R Z2849 u39 39),(R Z2849 u39 39)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4627 u114 114),(R Z7464 u80 80),(R u7 Z305 7)⟩,⟨Z1108,Z5259,Z1108,Z1108⟩,⟨Z2198,Z5728,Z2198,Z2198⟩,⟨Z3321,Z6772,Z3321,Z3321⟩⟩,⟨⟨(R Z519 u27 27),(R Z4846 u100 100),Z7656,(R Z519 u27 27)⟩,⟨Z1461,(R Z5389 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2384 126),(R (R Z5842 u114 114) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3551,Z6872,Z3551,Z3551⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4985 u114 114),Z7847,(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1787 u39 39),(R (R Z5468 u27 27) u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2647,Z6208,Z2647,Z2647⟩,⟨Z3775,Z7002,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4347 u27 27) u91 91) u114 114),Z7270,(R u65 Z62 65)⟩,⟨(R u28 Z984 28),(R Z5142 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,(R Z5631 u127 127),Z2030,Z2030⟩,⟨Z2911,Z6652,Z2911,Z2911⟩⟩,⟨⟨Z387,Z4733,Z7498,Z387⟩,⟨(R u7 Z1149 7),Z5294,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z5764,Z2233,Z2233⟩,⟨Z3384,Z6795,Z3384,Z3384⟩⟩,⟨⟨Z559,Z4880,Z7771,Z559⟩,⟨Z1577,Z5412,Z1577,Z1577⟩,⟨(R Z2423 u39 39),Z5964,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3609,Z6890,Z3609,Z3609⟩⟩,⟨⟨Z776,Z5031,Z776,Z776⟩,⟨Z1827,(R (R (R Z5487 u27 27) u91 91) u127 127),Z1827,Z1827⟩,⟨Z2669,Z6284,Z2669,Z2669⟩,⟨Z3825,Z7023,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z160,Z4435,(R Z7303 u80 80),Z160⟩,⟨Z1015,(R Z5179 u114 114),Z1015,Z1015⟩,⟨(R u57 Z2089 57),(R Z5663 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),Z6723,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z452,(R (R Z4769 u27 27) u91 91),Z7571,Z452⟩,⟨(R Z1230 u87 87),(R (R Z5319 u27 27) u91 91),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2260,Z5793,Z2260,Z2260⟩,⟨Z3445,Z6817,Z3445,Z3445⟩⟩,⟨⟨Z606,Z4917,Z7798,Z606⟩,⟨Z1659,(R (R Z5432 u27 27) u91 91),Z1659,Z1659⟩,⟨(R Z2501 u128 128),Z6036,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3665,Z6916,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),Z5062,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨(R u54 Z2722 54),Z6368,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3882,(R Z7073 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4527,(R Z7409 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R (R Z5213 u27 27) u91 91),Z1058,Z1058⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5693 u100 100) u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6748,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z482,(R (R Z4804 u27 27) u91 91),Z7610,Z482⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5353 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5819,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3495,Z6855,Z3495,Z3495⟩⟩,⟨⟨Z653,(R (R (R Z4954 u27 27) u91 91) u100 100),Z7821,Z653⟩,⟨Z1724,(R (R (R Z5450 u27 27) u91 91) u100 100),Z1724,Z1724⟩,⟨(R Z2584 u58 58),Z6120,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3719,(R Z6941 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z901,(R (R Z5092 u27 27) u91 91),Z901,Z901⟩,⟨(R Z1922 u69 69),Z5547,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6448,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4059,Z7154,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4275,Z7222,(R u65 Z33 65)⟩,⟨Z971,(R Z5126 u127 127),Z971,Z971⟩,⟨(R Z1976 u118 118),(R Z5583 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u103 Z2854 103),Z6584,(R u103 Z2854 103),(R u103 Z2854 103)⟩⟩,⟨⟨(R u7 Z314 7),Z4639,(R Z7470 u80 80),(R u7 Z314 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5265,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2212,(R Z5739 u114 114),Z2212,Z2212⟩,⟨Z3328,Z6776,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z4859,Z7671,(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5393,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R Z5851 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3569,Z6877,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4996 u100 100) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u103 Z1802 103),(R (R Z5473 u27 27) u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2655,Z6228,Z2655,Z2655⟩,⟨Z3787,Z7009,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4367 u27 27) u91 91) u127 127),Z7277,(R u65 Z66 65)⟩,⟨(R u28 Z988 28),Z5152,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2047,(R Z5638 u114 114),Z2047,Z2047⟩,⟨(R (R Z2926 u118 118) u128 128),Z6672,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z410,(R Z4739 u100 100),Z7539,Z410⟩,⟨Z1197,(R Z5300 u114 114),Z1197,Z1197⟩,⟨Z2239,(R Z5774 u114 114),Z2239,Z2239⟩,⟨Z3390,Z6802,Z3390,Z3390⟩⟩,⟨⟨Z564,(R Z4888 u127 127),Z7777,Z564⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R Z5419 u27 27) u91 91) u100 100),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2428,Z5980,Z2428,Z2428⟩,⟨Z3620,Z6895,Z3620,Z3620⟩⟩,⟨⟨Z781,(R Z5042 u114 114),Z781,Z781⟩,⟨Z1831,(R (R Z5491 u27 27) u91 91),Z1831,Z1831⟩,⟨Z2678,(R Z6300 u80 80),Z2678,Z2678⟩,⟨Z3835,Z7028,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z164,Z4453,Z7340,Z164⟩,⟨(R Z1021 u92 92),(R Z5186 u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2117 121),(R Z5672 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6729,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z461,(R Z4778 u114 114),Z7584,Z461⟩,⟨Z1235,(R (R Z5323 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2272,Z5798,Z2272,Z2272⟩,⟨Z3452,Z6824,Z3452,Z3452⟩⟩,⟨⟨Z620,Z4928,Z7802,Z620⟩,⟨(R u65 Z1689 65),(R (R Z5436 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6052,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3690,Z6923,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z856 65),Z5068,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u39 39),Z5517,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z2745 u61 61),Z6392,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3886,(R Z7080 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z269,(R Z4551 u127 127),(R Z7425 u80 80),Z269⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5217 u27 27) u91 91),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2173,(R Z5698 u100 100),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6753,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z487,(R (R Z4808 u27 27) u91 91),Z7615,Z487⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5367 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2325,(R Z5824 u114 114),Z2325,Z2325⟩,⟨Z3503,Z6859,Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4959 u27 27) u91 91),Z7827,(R (R Z675 u30 30) u46 46)⟩,⟨Z1743,(R (R Z5455 u27 27) u91 91),Z1743,Z1743⟩,⟨Z2623,Z6144,Z2623,Z2623⟩,⟨Z3733,Z6966,Z3733,Z3733⟩⟩,⟨⟨(R Z912 u114 114),(R (R (R Z5096 u27 27) u91 91) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1928,(R Z5558 u127 127),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6468,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4083,Z7164,Z4083,Z4083⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34555 ok34555)
