import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 8191327223218675843084) (lf 90117)) (node (lf 783718705347707014) (lf 7527082315773431414812) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449862223) (lf 112156226453558) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 9372063014101892137072) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 92368641532036) (lf 102263910252602) (lf 7674728322658879438870) (lf 92368641532036)) (node (lf 16040452263) (lf 774711500924616744) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 9150611983537613340730) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 1130517866417356832) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 126455380754476) (lf 7674755353052736733222) (lf 10134659219)) (node (lf 172627285393450) (lf 810742496966901804) (lf 172627285393450) (lf 172627285393450)) (node (lf 139653010940118) (lf 1053965465221333064) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227925) (lf 7231790284410349322248) (lf 3227925) (lf 3227925))) (node (node (lf 87971467575444) (lf 15435874376) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768226848774) (lf 954862082686779444) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 9150639019429028773972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490121) (lf 7969903241739952013320) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597573) (lf 12886007872) (lf 7453205263087864905748) (lf 1597573)) (node (lf 1384585) (lf 8633913981795782049820) (lf 1384585) (lf 1384585)) (node (lf 123709085556881) (lf 1035945568885194806) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856716849) (lf 1130534357481406472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112710479126669) (lf 1117015862219309152) (lf 6494001596149522546714) (lf 112710479126669)) (node (lf 132504104607919) (lf 954855485616865320) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332425) (lf 8412670166292385923136) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 1103492970789290026) (lf 2089211) (lf 2089211))) (node (node (lf 99516339626131) (lf 131953475846196) (lf 8781541985277836836906) (lf 99516339626131)) (node (lf 1581121) (lf 7896161321232462676012) (lf 1581121) (lf 1581121)) (node (lf 123709555343520) (lf 1008918473160212556) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162407) (lf 8781325793804024987656) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516225552) (lf 125358553464916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852041) (lf 8634031088580233429044) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355549855972) (lf 9150666042126304673878) (lf 136355549855972) (lf 136355549855972)) (node (lf 3342681) (lf 7305577262904345001996) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630618117) (lf 15704580202) (lf 7453376399873705295892) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 7822338307344378200092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 1144037459110920246) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 1130496974890811412) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 126454307012636) (lf 8191291202118238208026) (lf 1187979)) (node (lf 3959857203) (lf 954855485617012776) (lf 3959857203) (lf 3959857203)) (node (lf 6376087579) (lf 8634085138372831739968) (lf 6376087579) (lf 6376087579)) (node (lf 1148555360443678942) (lf 1130517868833275972) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10134634630) (lf 17046683702) (lf 8781560002974881234992) (lf 10134634630)) (node (lf 14161600707) (lf 1144008871808548908) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542276) (lf 9150621000632472748108) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211569) (lf 6494001586253917896712) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 15435874394) (lf 11476983971) (lf 11476983971)) (node (lf 128656552321162) (lf 8412724202890844700724) (lf 128656552321162) (lf 128656552321162)) (node (lf 131407411765419) (lf 1144040757645852762) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408231) (lf 7305604284502109274124) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122439) (lf 1035920282600914984) (lf 7305631311597431685142) (lf 1122439)) (node (lf 1062946280693907596) (lf 1080949679992815644) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 1116994970222919738) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 1130494776270176282) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 125355600674856) (lf 7453250308979743342630) (lf 5436219409)) (node (lf 4362526773) (lf 1008898681950912552) (lf 4362526773) (lf 4362526773)) (node (lf 1826911) (lf 1053958868151468104) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 5460866824533992112136) (lf 3227913) (lf 3227913))) (node (node (lf 85772310036618) (lf 116561118134336) (lf 7969903275824812474438) (lf 85772310036618)) (node (lf 117111747289221) (lf 9372062976718496792620) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 1117009263874228308) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 7674638242969750470664) (lf 3391803) (lf 3391803))) (node (node (lf 12148121733) (lf 136354877866086) (lf 12148121733) (lf 12148121733)) (node (lf 130306155323533) (lf 1026926274868150326) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 9371999954911015813216) (lf 15906480301) (lf 15906480301)) (node (lf 3482023) (lf 7453250294686092181516) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286727) (lf 3473791) (lf 7674521155976508391444) (lf 286727)) (node (lf 1035923583015338118) (lf 85766739247132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 963886874261880886) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735727) (lf 1130488177992351752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 614411) (lf 112155286896647) (lf 7969885235038023893014) (lf 614411)) (node (lf 35737416605737) (lf 9150359772062875484200) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191327264458147414166) (lf 8855491099955487916090) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 1130500274633703462) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 12080037940) (lf 7969930279830390702118) (lf 10403111059)) (node (lf 12550824091) (lf 963864884029079596) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018385) (lf 1117018059967332424) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 7969660047360073564168) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 17046683720) (lf 2214846491) (lf 2214846491)) (node (lf 126457193447558) (lf 1026919677798449204) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805189808295) (lf 9372062998708729348180) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260747) (lf 8191291192222633558024) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 13691347020) (lf 7674593213570546450452) (lf 1204363)) (node (lf 32438747504683) (lf 7896071240443822080028) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159329734800) (lf 123151745499190) (lf 123159329734800) (lf 123159329734800)) (node (lf 202317723467824) (lf 1130488178260787212) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7526974222789667537028) (lf 92369446043676) (lf 7453250302382673575962) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 1116985074618122280) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987498068) (lf 9150539929242110165056) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2007277) (lf 1130525563669954602) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670533) (lf 12885426230) (lf 8781559999676346351658) (lf 117108525670533)) (node (lf 12953452704) (lf 8855392013067104190508) (lf 12953452704) (lf 12953452704)) (node (lf 7181492323) (lf 1117004865827717196) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 6493947543058389352456) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 136353669906516) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101460473106039078920) (lf 963869282344288308) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136355549855912) (lf 1053965465221333082) (lf 136355549855912) (lf 136355549855912)) (node (lf 3277151) (lf 8191020978444014092300) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122437) (lf 17046757502) (lf 7674755343157132083220) (lf 1122437)) (node (lf 1417261) (lf 9150503880653881835548) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1144039658134208566) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 1130488178931875862) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 139648446742556) (lf 7453232291282698944544) (lf 1433735)) (node (lf 12148170899) (lf 1035920280117641256) (lf 12148170899) (lf 12148170899)) (node (lf 50033349713947) (lf 9371972915721065496640) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 1130517868967493702) (lf 3219847) (lf 3219847))) (node (node (lf 32437673631771) (lf 116560715481146) (lf 7674737355146901635140) (lf 32437673631771)) (node (lf 8338874188302428700867) (lf 9371954890327439704108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 23891583044) (lf 9372062994310682837068) (lf 23891583044) (lf 23891583044)) (node (lf 3326257) (lf 7674593206973476683784) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 17046683738) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 9371954894725486215220) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 1117024657037197402) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391851) (lf 6272613637970259607564) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122313) (lf 954857688331354156) (lf 7674593214670058078230) (lf 1122313)) (node (lf 7449485359) (lf 8855446047466539712540) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038389123694614) (lf 8265096210403906191418) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 1130512368456482842) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 136350717116456) (lf 7453277330577507614758) (lf 14026940557)) (node (lf 8120705079) (lf 1116985074618417192) (lf 8120705079) (lf 8120705079)) (node (lf 53332690001951) (lf 117653784674376) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178765) (lf 6124949611188743929864) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 125357211287616) (lf 8191291226307494019142) (lf 1286173)) (node (lf 1026937276495052932) (lf 963869282075590708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012120989734) (lf 8634085149367948017748) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631073954) (lf 139653681234026) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1062963875027697804) (lf 112155286896694) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826572574827) (lf 9150621013826612281444) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424627) (lf 7453367388276404027404) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 10470088732) (lf 7305604288900155785236) (lf 286739)) (node (lf 2751782921) (lf 85767947206684) (lf 2751782921) (lf 2751782921)) (node (lf 62127843418185) (lf 1035944469373550646) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 1130500272620437512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1663115) (lf 116557561413716) (lf 8191291199919214952470) (lf 1663115)) (node (lf 62126769446953) (lf 7822230227550390878248) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 105559156654144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 1130514568285077542) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 112162266251316) (lf 7453277332776530870314) (lf 14161240211)) (node (lf 17114341563) (lf 9371783753541599313964) (lf 17114341563) (lf 17114341563)) (node (lf 12986944728738332016672) (lf 1144042956669141064) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277083) (lf 6272568599774962565128) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 123158993305676) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 918833286070501428) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023721) (lf 1053959967663145046) (lf 15504023721) (lf 15504023721)) (node (lf 3244369) (lf 8781650052977196253192) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 14362435670) (lf 7453250299084138692628) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8633941003393546321948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 131948912263222) (lf 5839167571) (lf 5839167571)) (node (lf 16175194321) (lf 1130500272888872972) (lf 16175194321) (lf 16175194321))) (node (node (lf 139275) (lf 105563585773596) (lf 7453367395972985421850) (lf 139275)) (node (lf 7084346957107568115856) (lf 8486340035802906968104) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 136904298930389) (lf 1008911876090445888) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884563640414) (lf 1103492971191943216) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954848892909928580) (lf 14362001462) (lf 7969876242132420296752) (lf 954848892909928580)) (node (lf 5033746499) (lf 8265105209906579554348) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 8634085144969901506636) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 7969687068957837836296) (lf 3244331) (lf 3244331))) (node (node (lf 123158188531868) (lf 125358687682646) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979623499) (lf 9371909858729212428340) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 1035953265466703962) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3514795) (lf 7305586270103599759372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 8191291198819703324692) (lf 13221601413)) (node (lf 11879686315) (lf 8486457122796149047324) (lf 11879686315) (lf 11879686315)) (node (lf 119311307415701) (lf 1080992560946430006) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007267) (lf 1130511268676403222) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 102265856147496) (lf 7453367399271520305184) (lf 2214731789)) (node (lf 1482805) (lf 7822338313941447966760) (lf 1482805) (lf 1482805)) (node (lf 745501) (lf 112156226453576) (lf 745501) (lf 745501)) (node (lf 3293443) (lf 1130522267282505802) (lf 3293443) (lf 3293443))) (node (node (lf 32437673615379) (lf 125356808634426) (lf 7674755369545411149892) (lf 32437673615379)) (node (lf 46734412161093) (lf 8855473077860397006892) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8634040113371674230868) (lf 15906676933) (lf 15906676933)) (node (lf 3522869) (lf 7231889363602151653384) (lf 3522869) (lf 3522869))) (node (node (lf 12148121763) (lf 131956428636256) (lf 12148121763) (lf 12148121763)) (node (lf 44535388872717) (lf 864793387331960886) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 8855464099248444571744) (lf 15906726117) (lf 15906726117)) (node (lf 3244399) (lf 7674566187574735667212) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760605864921497911300) (lf 98965375074356) (lf 7969759134248457289750) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 8855473069064303984668) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 1008908577555562554) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007253) (lf 1130522264061280282) (lf 2007253) (lf 2007253))) (node (node (lf 11879587985) (lf 105564659515436) (lf 8781442903887011250214) (lf 11879587985)) (node (lf 8120606761) (lf 8634112146776456478760) (lf 8120606761) (lf 8120606761)) (node (lf 69825364418639) (lf 123151745499208) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293453) (lf 7453115184498247565320) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 136352327729216) (lf 8191291228506517274698) (lf 15944730714125)) (node (lf 56630151028807) (lf 1144013269854765108) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847527) (lf 8634103163766457532500) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 8191237149027105013768) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631073924) (lf 756690502929416220) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 5436465223) (lf 123151745351734) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 8855491124144743727206) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375481) (lf 7674737324360576057356) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 12080701492) (lf 8191048004439824875540) (lf 1106053)) (node (lf 11879653543) (lf 1053928081825644572) (lf 11879653543) (lf 11879653543)) (node (lf 101553901283135817486237712) (lf 1144030862041055286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788374702) (lf 1130514566271811592) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 81000833945388945089052676) (lf 123154631229530) (lf 7231844337501482516506) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 9371756729744811786280) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426882133) (lf 8265060184905422045248) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 1130534359494672422) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 123157382692916) (lf 7674728333653995716650) (lf 10182836931262867980292)) (node (lf 17047224506) (lf 94564040376364) (lf 17047224506) (lf 17047224506)) (node (lf 123709622460577) (lf 8486457149184428113996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 7453160220494521352200) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 139651667968076) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 954862083089530932) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081637) (lf 8855446079352376918102) (lf 16712081637) (lf 16712081637)) (node (lf 3359063) (lf 6124985642184786214924) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 15033524320) (lf 7305793440084505690132) (lf 872488965)) (node (lf 129205167038635) (lf 85767947354140) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430150867) (lf 1035951066443415606) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 1130517865075179532) (lf 16175177905) (lf 16175177905))) (node (node (lf 385055) (lf 117658213859356) (lf 7969903251635556663322) (lf 385055)) (node (lf 8855301943827497287824) (lf 7822284270745919422504) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 136354476007638) (lf 1080969471202115648) (lf 136354476007638) (lf 136354476007638)) (node (lf 140204310388959) (lf 1130525564072607792) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256632915856606773254) (lf 15435874358) (lf 8781541988576371720240) (lf 10256632915856606773254)) (node (lf 13624713411) (lf 1035922479141044268) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 8486529206778466173004) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 7305631303900850290696) (lf 3391789) (lf 3391789))) (node (node (lf 1368227) (lf 136353804124246) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 1053941275965472820) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900334251) (lf 1144039658134208602) (lf 130307900334251) (lf 130307900334251)) (node (lf 3457381) (lf 8191029985643268849676) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 810740301231980584) (lf 7305604289999667413014) (lf 73735)) (node (lf 11879686285) (lf 1008892084881145884) (lf 11879686285) (lf 11879686285)) (node (lf 1098995421161226388) (lf 864793389076840506) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023651) (lf 1130517865746268182) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 116559507521576) (lf 7674755349754201849888) (lf 3288473609)) (node (lf 3691405351) (lf 7896161319033439420456) (lf 3691405351) (lf 3691405351)) (node (lf 696397) (lf 963886874261880904) (lf 696397) (lf 696397)) (node (lf 3482023) (lf 1130534362313244752) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 136351925076026) (lf 8781587035567761784900) (lf 85232590957989897477251082)) (node (lf 97926681079912863791333380) (lf 9150638997438796218412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1026937269984641108) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8781415865796572561416) (lf 3277113) (lf 3277113))) (node (node (lf 15369347241) (lf 128658162139236) (lf 15369347241) (lf 15369347241)) (node (lf 112713566560397) (lf 954868679756480566) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 8855473106447699329120) (lf 16175177933) (lf 16175177933)) (node (lf 3375473) (lf 7674593209172499939340) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79174032212100) (lf 9060433974) (lf 8191147084731138834454) (lf 79174032212100)) (node (lf 11745452199) (lf 6641602578033813061672) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 8412724206189379584058) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 1130496975696117792) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 117659287601196) (lf 7969876236634862157862) (lf 1204243)) (node (lf 1405189058732671028) (lf 9371999924124690235432) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 140202833862871) (lf 136347495645256) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 5534689829625983565832) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 14362001480) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687948871) (lf 864790090541957172) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 8634112170965712289876) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 7969885227341442498568) (lf 3260743) (lf 3260743))) (node (node (lf 88859811084653856798556166) (lf 8486276978811053899804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 131948912115766) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567834702) (lf 9372063008604333998182) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3473785) (lf 7969903243938975268876) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 5682272796012252938260) (lf 155653)) (node (lf 8486285992611741450374) (lf 7822230220953321111580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 1008918473160097846) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 1130480481410842632) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 106507) (lf 1008908580441292858) (lf 7969876227838769135638) (lf 106507)) (node (lf 1958063) (lf 8486276985408123666472) (lf 1958063) (lf 1958063)) (node (lf 135804653068439) (lf 8634112156672061128762) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 1130525562998865952) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 128654404042796) (lf 7969903258232626429990) (lf 10403094675)) (node (lf 172627285393434) (lf 864785690750533676) (lf 172627285393434) (lf 172627285393434)) (node (lf 17047478486) (lf 1080987063388209224) (lf 17047478486) (lf 17047478486)) (node (lf 3162391) (lf 7305577260705321746440) (lf 3162391) (lf 3162391))) (node (node (lf 87971467575436) (lf 15704342600) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768159698950) (lf 963869282075738164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 9371999948313946046548) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 8191264170624869285896) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 1105992) (lf 7674566191972782178324) (lf 1204359)) (node (lf 11879653513) (lf 8855274910680699322396) (lf 11879653513) (lf 11879653513)) (node (lf 132505178579089) (lf 1080981565829988406) (lf 132505178579089) (lf 132505178579089)) (node (lf 202317723713616) (lf 1103463281961631756) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 112710479093893) (lf 1053968763756265479) (lf 7453232287984164061210) (lf 112710479093893)) (node (lf 106114751766697) (lf 92365016973352) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526963769429) (lf 8486457142587358347328) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 1130514568553513002) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 136351522422836) (lf 7674755355251759988778) (lf 117108525670547)) (node (lf 4362477601) (lf 954857685043019820) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 1026932871938129996) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 5903651732698609958920) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516209168) (lf 126458065109076) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12101460473106039095364) (lf 8855392017465150701620) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664420122792) (lf 9372026971011221946454) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178845) (lf 7453151215494289850380) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630683653) (lf 15704612970) (lf 7674737328758622568468) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 8265060165114212745244) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 963886882651390098) (lf 1035953265466703926) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974899) (lf 1103492969312894996) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 128653330300956) (lf 8781587012478017601562) (lf 1187975)) (node (lf 3959873587) (lf 963862685005971496) (lf 3959873587) (lf 3959873587)) (node (lf 6107586635) (lf 8855446067257749012544) (lf 6107586635) (lf 6107586635)) (node (lf 3162371) (lf 1130525565414785092) (lf 3162371) (lf 3162371))) (node (node (lf 117657878806662) (lf 105565599039546) (lf 7969930285327948841008) (lf 117657878806662)) (node (lf 15235342531) (lf 8412724198492798189612) (lf 15235342531) (lf 15235342531)) (node (lf 23891583074) (lf 9150639015030982262860) (lf 23891583074) (lf 23891583074)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 15704342618) (lf 12013854883) (lf 12013854883)) (node (lf 1053954476615417994) (lf 8486511179185817124916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 129207851638955) (lf 1080992560946430042) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424615) (lf 7453178237092054122508) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 1053934681110429736) (lf 7453205264187376533526) (lf 1237127)) (node (lf 1433647) (lf 1116978477548650524) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1144016568389795898) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 1130496975293464602) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 126455112319016) (lf 8191120071929467584550) (lf 9731940489)) (node (lf 3691421737) (lf 1035920280117788712) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034775) (lf 1080980466318344264) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 5534653800828964536328) (lf 3260681) (lf 3260681))) (node (node (lf 102265051635850) (lf 117660629778496) (lf 8191264204709729747014) (lf 102265051635850)) (node (lf 1026937276964839618) (lf 864790088797044788) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219142) (lf 1144030862041104468) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440955) (lf 7969786148149640167432) (lf 3440955) (lf 3440955))) (node (node (lf 15369412781) (lf 139653412798566) (lf 15369412781) (lf 15369412781)) (node (lf 130305886822541) (lf 1035933474257109046) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 9150666047623862812768) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506545) (lf 7674611223571009454092) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 8191029990041315360788) (lf 155659)) (node (lf 1384489) (lf 918820090991263772) (lf 1384489) (lf 1384489)) (node (lf 62127843434569) (lf 116554273030198) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485287) (lf 1130491476527284232) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1155211) (lf 112159514787912) (lf 7674755344256643710998) (lf 1155211)) (node (lf 62125695672361) (lf 9371720700947792756776) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 9371999934020294885434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114800375) (lf 1130511269750145062) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 102266661453876) (lf 8781587019075087368230) (lf 12013723795)) (node (lf 12550758555) (lf 1026915279751790636) (lf 12550758555) (lf 12550758555)) (node (lf 53332689952801) (lf 1053968763756265544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 8191020976244990836744) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 116561923440716) (lf 2214846487) (lf 2214846487)) (node (lf 126458200121478) (lf 1035926877187407924) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870067985174806694) (lf 1008923970718351446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 8781587002582412951560) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 14228185172) (lf 8191102047635353419796) (lf 1335435)) (node (lf 58827831877675) (lf 864776896402423836) (lf 58827831877675) (lf 58827831877675)) (node (lf 131955422757008) (lf 125351037190198) (lf 131955422757008) (lf 131955422757008)) (node (lf 16175194349) (lf 1130491476795719692) (lf 16175194349) (lf 16175194349))) (node (node (lf 7527046280383705464964) (lf 98966515908636) (lf 7305703371390492999706) (lf 7527046280383705464964)) (node (lf 106114751733905) (lf 1144006672784998440) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709622509781) (lf 963875879414054976) (lf 123709622509781) (lf 123709622509781)) (node (lf 16779215084) (lf 1130534359763107882) (lf 16779215084) (lf 16779215084))) (node (node (lf 117110136348821) (lf 589878) (lf 7305793455477668479024) (lf 117110136348821)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 1144026463994593356) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 7305604282303086018568) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454609) (lf 139652204838996) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 8412679166894570913844) (lf 1663051) (lf 1663051)) (node (lf 136355549839528) (lf 1080987063388209242) (lf 136355549839528) (lf 136355549839528)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 774704907143184412) (lf 7969903248337021779988) (lf 13221568645)) (node (lf 26941055131661) (lf 9371864809538799108124) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544182333624451366932) (lf 1053968763756265526) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1666396739890462770) (lf 1130494776001740822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95667176423558) (lf 94569274638376) (lf 7453250305681208459296) (lf 95667176423558)) (node (lf 12550824099) (lf 1053934678895558696) (lf 12550824099) (lf 12550824099)) (node (lf 794715) (lf 8634112159970596012096) (lf 794715) (lf 794715)) (node (lf 3227907) (lf 1130525565549002822) (lf 3227907) (lf 3227907))) (node (node (lf 50029859676187) (lf 117660227125306) (lf 7969885260326791331908) (lf 50029859676187)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 15906676963) (lf 963886874530332756) (lf 15906676963) (lf 15906676963)) (node (lf 3391797) (lf 7969741112153366380552) (lf 3391797) (lf 3391797))) (node (node (lf 11611218083) (lf 125359358771296) (lf 11611218083) (lf 11611218083)) (node (lf 44535388921869) (lf 9150639001836842729524) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224435015574619766954) (lf 1144046255204073562) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441003) (lf 7231844329804901122060) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40134926016521) (lf 1035922481624170540) (lf 8781397859094644441110) (lf 40134926016521)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 122610110882003) (lf 8855392020763685584954) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 1103492969715548186) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715081) (lf 139649252048936) (lf 7674638259462424887334) (lf 10805715081)) (node (lf 8120623145) (lf 1144006672785293352) (lf 8120623145) (lf 8120623145)) (node (lf 69825498701855) (lf 1008923970718318664) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 6493884492663606050824) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 126456722931776) (lf 8191327255104513048646) (lf 18143888236565)) (node (lf 1026937276964839556) (lf 98962086740020) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911075) (lf 8855446078252865290324) (lf 16040911075) (lf 16040911075)) (node (lf 3440961) (lf 7453367386077380771848) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284316078212) (lf 136355548954736) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1062962225558880396) (lf 116553870278710) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929871) (lf 9371981942711529554020) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473779) (lf 7674728317161321299980) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 10470121500) (lf 7453178241490100633620) (lf 548883)) (node (lf 3288670217) (lf 1008892084880850972) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 1053958868151468086) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 1130511267736879112) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1155085) (lf 1008922873824018516) (lf 8781587010278994346006) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 810740297943646248) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 1144019866924679232) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 1130517866820010022) (lf 17114783959) (lf 17114783959))) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7969786166841337839658) (lf 7748434236364146507923)) (node (lf 17114341551) (lf 7822284272944942678060) (lf 17114341551) (lf 17114341551)) (node (lf 123710025179345) (lf 954875277229064268) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 6493929528659879837704) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 125358016593996) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081639) (lf 1080981565830021206) (lf 16712081639) (lf 16712081639)) (node (lf 3342673) (lf 5534689831825006821388) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 1106010) (lf 7453277320681902964756) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 918820090991411228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 136347495645238) (lf 6107603027) (lf 6107603027)) (node (lf 16175194289) (lf 1130512367516958732) (lf 16175194289) (lf 16175194289))) (node (node (lf 253969) (lf 10469572636) (lf 7453376403172240179226) (lf 253969)) (node (lf 8855301943827497320616) (lf 8855274917277769089064) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867454570708) (lf 1026926274868363328) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 210015244697710) (lf 1130514568956166192) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 954862087519248530) (lf 737334) (lf 7453376415266868084784) (lf 954862087519248530)) (node (lf 5570617411) (lf 8486466138791496826924) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 8855446073854818779212) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 8781343808202534502408) (lf 3260715) (lf 3260715))) (node (node (lf 123158188531856) (lf 126458199326806) (lf 123158188531856) (lf 123158188531856)) (node (lf 99739700883462732043010058) (lf 1008905279020679220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 1053967664244621402) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375461) (lf 7453160222693544607756) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1220741) (lf 1116978478823964700) (lf 8781623037976501747732) (lf 1220741)) (node (lf 97318390292621) (lf 8634031075386093895708) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109380) (lf 1144042956669141046) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007251) (lf 1130512368188047382) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 105564391079976) (lf 7674728328156437577760) (lf 3288473613)) (node (lf 169328347856916) (lf 8412634124301227360296) (lf 169328347856916) (lf 169328347856916)) (node (lf 794709) (lf 1008918473160097864) (lf 794709) (lf 794709)) (node (lf 3318163) (lf 1130525565817438282) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 126456320278586) (lf 7969903274725300846660) (lf 50031738740763)) (node (lf 55530505183301) (lf 9150620983040286703660) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941733) (lf 8855401042256591503444) (lf 1941733) (lf 1941733)) (node (lf 3178809) (lf 7453250292487068925960) (lf 3178809) (lf 3178809))) (node (node (lf 15369412771) (lf 136354475212896) (lf 15369412771) (lf 15369412771)) (node (lf 114912724082885) (lf 102259413696566) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 9150612004428334268512) (lf 15906726093) (lf 15906726093)) (node (lf 3285391) (lf 6494001588452941152268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 1116991672695062580) (lf 7305703369191469744150) (lf 9740205152082650513412)) (node (lf 11879702695) (lf 9150620974244193681436) (lf 11879702695) (lf 11879702695)) (node (lf 135804653084887) (lf 1035930175722438714) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007221) (lf 1130525562596212762) (lf 2007221) (lf 2007221))) (node (node (lf 14027071633) (lf 11543314476) (lf 7305793449980110340134) (lf 14027071633)) (node (lf 8120705065) (lf 8855473075661373751336) (lf 8120705065) (lf 8120705065)) (node (lf 105785658228184424664186958) (lf 125351037190216) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3162383) (lf 7674476113383164837896) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 139650862661696) (lf 8191327257303536304202) (lf 18143888187405)) (node (lf 56630687899719) (lf 837768491569725492) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 8855464092651374805076) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 8781532959386884407304) (lf 3227973) (lf 3227973))) (node (node (lf 30239724216359) (lf 756690505345335324) (lf 30239724216359) (lf 30239724216359)) (node (lf 6376005711) (lf 125351037042742) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 9150639029324633423974) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408249) (lf 7969885229540465754124) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 12080734260) (lf 6125039689778361270292) (lf 1138821)) (node (lf 11342766217) (lf 1080949679992520732) (lf 11342766217) (lf 11342766217)) (node (lf 101553901350691461298487312) (lf 117653784674358) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1144046262788341934) (lf 1130517864806744072) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81000834017446539126980612) (lf 128649974726663) (lf 7305631313796454940698) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 864783491727278120) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 7896161332227578953792) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161176) (lf 1130500274902138922) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981046450943836164) (lf 125356405981236) (lf 7969876238833885413418) (lf 10182981046450943836164)) (node (lf 139650863153326) (lf 1035922479140896812) (lf 139650863153326) (lf 139650863153326)) (node (lf 123709958062288) (lf 8855392030659290234956) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277089) (lf 7674521149379438624776) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808796176) (lf 117661971955796) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 8265096207105371308084) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175112361) (lf 9150593984532266614870) (lf 16175112361) (lf 16175112361)) (node (lf 3408215) (lf 6272559594774731063308) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 15301927012) (lf 7453367392674450538516) (lf 1409359877)) (node (lf 129205167055019) (lf 1008892084880998428) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 1053965465221333046) (lf 14295916739) (lf 14295916739)) (node (lf 132507057660081) (lf 1130525561656688652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647199) (lf 10469720092) (lf 8191264180520473935898) (lf 647199)) (node (lf 8855301943827363070096) (lf 864783493472190504) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136354476007636) (lf 1116998268757950528) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783983) (lf 1130534360165761072) (lf 17114783983) (lf 17114783983))) (node (node (lf 10256777031044682629126) (lf 15704342582) (lf 7674755358550294872112) (lf 10256777031044682629126)) (node (lf 14161584323) (lf 1053936877918961708) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 8855464088253328293964) (lf 15772442787) (lf 15772442787)) (node (lf 3440941) (lf 7453205256490795139080) (lf 3440941) (lf 3440941))) (node (node (lf 1400995) (lf 139652339056726) (lf 1400995) (lf 1400995)) (node (lf 129206375243971) (lf 1080962874132348980) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307900137643) (lf 1053968763756265562) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506533) (lf 6125012663782550487052) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 92368305307688) (lf 7453178242589612261398) (lf 188423)) (node (lf 15906250925) (lf 1026906483659063324) (lf 15906250925) (lf 15906250925)) (node (lf 1098997070629994644) (lf 954865381221662778) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2023635) (lf 1130525562327777302) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 117659019165736) (lf 8191264183819008819232) (lf 5435957257)) (node (lf 3691405335) (lf 954855486019764264) (lf 3691405335) (lf 3691405335)) (node (lf 696349) (lf 116554273030216) (lf 696349) (lf 696349)) (node (lf 3383707) (lf 1130525566756962392) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957988797898440714) (lf 139650460008506) (lf 8191327254005001420868) (lf 85232590957988797898440714)) (node (lf 117111747289283) (lf 9371999926323713490988) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365639) (lf 1035944469373599828) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309881) (lf 7231916385199915925512) (lf 3309881) (lf 3309881))) (node (node (lf 12148088965) (lf 131956697071716) (lf 12148088965) (lf 12148088965)) (node (lf 130305886871693) (lf 963875879145439286) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177901) (lf 9371981940512506298464) (lf 16175177901) (lf 16175177901)) (node (lf 3408241) (lf 7969741114352389636108) (lf 3408241) (lf 3408241)))) (node (node (node (lf 756683911430455428) (lf 136348502523958) (lf 8781442895090918227990) (lf 756683911430455428)) (node (lf 1433771) (lf 774711498508697640) (lf 1433771) (lf 1433771)) (node (lf 135804250415255) (lf 8855446063959214129210) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 1130500274231050272) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 11543461932) (lf 7453376409769309945894) (lf 1543675923)) (node (lf 1405189058732654632) (lf 9372026945722454507560) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15034212566) (lf 139646433181768) (lf 15034212566) (lf 15034212566)) (node (lf 3293455) (lf 5682263782215928414216) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 737352) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 8265006135112823734324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 8855473099850629562452) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 8191246156226359771144) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120685952419553286) (lf 8855211860285916020764) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 136347495497782) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 9150666053121420951658) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3187075) (lf 8191264172823892541452) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 7305586274501646270484) (lf 286725)) (node (lf 1035920284480454790) (lf 810733700873879580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523156041) (lf 1026932871938015286) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090799) (lf 1130484879457419272) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221195) (lf 1053944576715079738) (lf 7453376400973216923670) (lf 221195)) (node (lf 1450033) (lf 8633850937998068514856) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 8855473085556978401338) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 1130534359092019232) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 131952938975276) (lf 8191264187117543702566) (lf 12013707411)) (node (lf 1414162721943142426) (lf 94562832269356) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 1117015860944044104) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 7453151213295266594824) (lf 3211543) (lf 3211543))) (node (node (lf 86321998758028) (lf 16107044936) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023044291) (lf 98962086887476) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 9150666041026793046100) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 8781559980984648679432) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 1138760) (lf 7305658332095684329492) (lf 1335431)) (node (lf 1400875) (lf 7527136358968959959068) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 1117010363385823286) (lf 132506252353681) (lf 132506252353681)) (node (lf 202317723713584) (lf 1130484879725854732) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112711552966797) (lf 1080992560946429959) (lf 7674593216869081333786) (lf 112711552966797)) (node (lf 106114751766673) (lf 1008898681950617640) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 8634031095177303195712) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056379) (lf 1130517867088445482) (lf 2056379) (lf 2056379))) (node (node (lf 117110136283283) (lf 139650057355316) (lf 7969903260431649685546) (lf 117110136283283)) (node (lf 175926222913568) (lf 8265096202707324796972) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 1035940071327088716) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 6125012661583527231496) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 128657088397396) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101424440460528091144) (lf 9150539922645040398388) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 131956832239784) (lf 1026943867054456922) (lf 131956832239784) (lf 131956832239784)) (node (lf 3162463) (lf 7674512144379207122956) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9463472261) (lf 16107233392) (lf 7969885233938512265236) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 8412634117704157593628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 1053967664244621366) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 1130514567077117972) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 131951865233436) (lf 8191327230915257237530) (lf 1433745)) (node (lf 12550840499) (lf 92365017120808) (lf 12550840499) (lf 12550840499)) (node (lf 6107521051) (lf 9371954901322555981888) (lf 6107521051) (lf 6107521051)) (node (lf 3187075) (lf 1130534361507938372) (lf 3187075) (lf 3187075))) (node (node (lf 14362534022) (lf 12482838586) (lf 8191291214212866113584) (lf 14362534022)) (node (lf 14161633475) (lf 8486511174787770613804) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542276) (lf 9371999943915899535436) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260721) (lf 7305658325498614562824) (lf 3260721) (lf 3260721))) (node (node (lf 15235080355) (lf 16107044954) (lf 15235080355) (lf 15235080355)) (node (lf 128656485138570) (lf 8634085131775761973300) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224444023324234498250) (lf 1117021358502264922) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457383) (lf 7674539165976971395084) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 1116985075893731368) (lf 6494001593950499291158) (lf 1368199)) (node (lf 3288719403) (lf 1144000075715526684) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 9150503897146556252218) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 1130500273828397082) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 128654135607336) (lf 7231916401692590342182) (lf 10805715085)) (node (lf 8120623157) (lf 1053934678895706152) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701915) (lf 1117009263874179144) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 5682227753418909384712) (lf 3293449) (lf 3293449))) (node (node (lf 837755303000948874) (lf 12885639232) (lf 8781560015069509140550) (lf 837755303000948874)) (node (lf 954875284410613892) (lf 98960878780468) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219110) (lf 8412724220483030745172) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473723) (lf 8191147077034557440008) (lf 3473723) (lf 3473723))) (node (node (lf 15369412741) (lf 131957099724906) (lf 15369412741) (lf 15369412741)) (node (lf 1062963875027697860) (lf 1080969471201902646) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 9372026976508780085344) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 7453277316283856453644) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 6125012668180596998164) (lf 286731)) (node (lf 3288670247) (lf 954848888547098652) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 1008922871206674486) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411994799) (lf 1130494775062216712) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1269899) (lf 9328869448) (lf 7969903249436533407766) (lf 1269899)) (node (lf 62126769446957) (lf 810740295527727144) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 9372026955618059157562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 1130512369261789222) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 105565196386356) (lf 8191327237512327004198) (lf 14161207443)) (node (lf 1126002723126591642) (lf 1116987273641377836) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510223393) (lf 1144040757645852744) (lf 6510223393) (lf 6510223393)) (node (lf 3162395) (lf 5682272789415183171592) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 117661435084876) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575395639430) (lf 1116991671688036404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175128805) (lf 1026938369496268886) (lf 16175128805) (lf 16175128805)) (node (lf 3178833) (lf 8191327221019652587528) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 14228217940) (lf 6494019607249497178132) (lf 1597579)) (node (lf 58827831894059) (lf 8265006121918684200988) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429430928) (lf 126450683035702) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192107217) (lf 1130494775330652172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7527046286980976582794) (lf 10469425180) (lf 7453277323980437848090) (lf 7527046286980976582794)) (node (lf 132504104607913) (lf 837761894499958824) (lf 132504104607913) (lf 132504104607913)) (node (lf 136903762043093) (lf 8265105220901695832128) (lf 136903762043093) (lf 136903762043093)) (node (lf 2089087) (lf 1130511270421233712) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283269) (lf 13690830902) (lf 7453367408067613327408) (lf 117110136283269)) (node (lf 4765294659) (lf 9371900847131911159852) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 8412724216084984234060) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 7453178234893030866952) (lf 3162411) (lf 3162411))) (node (node (lf 105563922071696) (lf 14362034262) (lf 105563922071696) (lf 105563922071696)) (node (lf 50033081294923) (lf 8855401024664405458996) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 1117015860944044122) (lf 1925227) (lf 1925227)) (node (lf 3342687) (lf 5682272791614206427148) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 837755301926486044) (lf 8191264177221939052564) (lf 10000375941)) (node (lf 164929965760554) (lf 954848888949997596) (lf 164929965760554) (lf 164929965760554)) (node (lf 119311307530437) (lf 1117019159478976566) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023669) (lf 1130496975025029142) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 98967321215016) (lf 7453277327278972731424) (lf 1187857)) (node (lf 12550824083) (lf 1080956277062434856) (lf 12550824083) (lf 12550824083)) (node (lf 745557) (lf 9371999937318829768768) (lf 745557) (lf 745557)) (node (lf 3252619) (lf 1130534361642156102) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 12482986042) (lf 8191246189211708604484) (lf 32437539397651)) (node (lf 55530236715075) (lf 9150611975841031946284) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876195) (lf 8265105231896812109908) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 8781397851398063046664) (lf 3424565) (lf 3424565))) (node (node (lf 12148088995) (lf 126458870415456) (lf 12148088995) (lf 12148088995)) (node (lf 42336231399437) (lf 9150666023434607001652) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444022773874507946) (lf 1144050653250650202) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457387) (lf 7305631306099873546252) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740061023700435124228) (lf 1053936880133685292) (lf 6494019608349008805910) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 9371954881531346681884) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748167) (lf 9150539925943575281722) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040053) (lf 1130514567479771162) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 98967589650476) (lf 7969786164642314584102) (lf 11879456905)) (node (lf 4362510377) (lf 8412724196293774934056) (lf 4362510377) (lf 4362510377)) (node (lf 69825364451415) (lf 1117010363385823304) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 7231754255613330292744) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 128655746220096) (lf 8781623065464292442182) (lf 18143888236557)) (node (lf 1630279) (lf 1008905279020384308) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 9150593983432754987092) (lf 15504007367) (lf 15504007367)) (node (lf 3473729) (lf 7674728314962298044424) (lf 3473729) (lf 3473729))) (node (node (lf 1026919682362589316) (lf 139654620758136) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1062963875027648652) (lf 117653516124214) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826572574823) (lf 9150639028225121796196) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539315) (lf 7969876222341210996748) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548899) (lf 11275395112) (lf 7674539170375017906196) (lf 548899)) (node (lf 11879653543) (lf 1026906483658768412) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 1080980466318344246) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 1130512367248523272) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 42334217805837) (lf 1008922874092453972) (lf 8191327228716233981974) (lf 42334217805837)) (node (lf 91882494649641645491191848) (lf 8264952085320225423400) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332287348821) (lf 7822338327135587500096) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 1130522264866586662) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 117659824472116) (lf 7305793452179133595690) (lf 1220629)) (node (lf 17114292399) (lf 918828887084433452) (lf 17114292399) (lf 17114292399)) (node (lf 123710025179297) (lf 8265096220299510841420) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 7231799291609604079624) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 131955086458956) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 9150503893848021368884) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175128745) (lf 1144031961552732246) (lf 16175128745) (lf 16175128745)) (node (lf 3473749) (lf 5682263784414951669772) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 1138778) (lf 7969786154746709934100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 954848888547246108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933443) (lf 139646433181750) (lf 5704933443) (lf 5704933443)) (node (lf 132507191877809) (lf 1103492968776024076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385041) (lf 112160655638556) (lf 7969885237237047148570) (lf 385041)) (node (lf 8855234388183685070992) (lf 9371783751342576058408) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123159866687700) (lf 1035933474257322048) (lf 123159866687700) (lf 123159866687700)) (node (lf 210015244697694) (lf 1130517867491098672) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 954862087049461892) (lf 15033172022) (lf 7674737344151785357360) (lf 954862087049461892)) (node (lf 6644359235) (lf 1008900880974168108) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 9150593979034708475980) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 6125039683181291503624) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1026919677798596660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 1080989262411497562) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391845) (lf 7674521151578461880332) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 774711497837576199) (lf 5903651740395191353366) (lf 13221666949)) (node (lf 11611234445) (lf 8855392004271011168284) (lf 11611234445) (lf 11611234445)) (node (lf 1098997070630109332) (lf 1144046255204073526) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007219) (lf 1103492969447112726) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 11274879016) (lf 7453376406470775062560) (lf 5435957261)) (node (lf 12148170901) (lf 9150503887250951602216) (lf 12148170901) (lf 12148170901)) (node (lf 794701) (lf 1035940071326974024) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 1130534361910591562) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 128655343566906) (lf 7969930296323065118788) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 9371981911925203976236) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876165) (lf 9371909876321398472788) (lf 1876165) (lf 1876165)) (node (lf 3211577) (lf 7674611221371986198536) (lf 3211577) (lf 3211577))) (node (node (lf 12148121769) (lf 139653010145376) (lf 12148121769) (lf 12148121769)) (node (lf 114912724082829) (lf 1035930175722176566) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 9371972933313251541088) (lf 15906726061) (lf 15906726061)) (node (lf 3309935) (lf 7231871351402665394188) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205152083120300038) (lf 1116991672963498036) (lf 7453277321781414592534) (lf 9740205152083120300038)) (node (lf 1450159) (lf 8855491083462813499420) (lf 1450159) (lf 1450159)) (node (lf 122610110881943) (lf 1053944574500356154) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 1130534358689366042) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 112161729380396) (lf 7453367402570055188518) (lf 14027202705)) (node (lf 1405158271735988264) (lf 9371981909726180720680) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 105784551419033653416149022) (lf 126450683035720) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 7969624018563054534664) (lf 3211535) (lf 3211535))) (node (node (lf 2214830093) (lf 13690830920) (lf 8191327260602071187536) (lf 2214830093)) (node (lf 56630151012419) (lf 837768492777685044) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911015) (lf 9150611997831264501844) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 7453376393276635529224) (lf 3162439) (lf 3162439))) (node (node (lf 56628540153895) (lf 8264898035527627112476) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 126450682888246) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 9371999958209550696550) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424633) (lf 8191246158425383026700) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 1105974) (lf 7231844334202947633172) (lf 1204357)) (node (lf 11879653513) (lf 1144000075715231772) (lf 11879653513) (lf 11879653513)) (node (lf 101553901350691461298454544) (lf 1008923970718318646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1144045712696983726) (lf 1130522262853320712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 81000834017453136398098442) (lf 136348502523994) (lf 7453205266386399789082) (lf 81000834017453136398098442)) (node (lf 132503030849709) (lf 92363809013800) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 954868680159297600) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130777) (lf 1130511270018580522) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182981059645083369476) (lf 126455917625396) (lf 7453376411968333201450) (lf 10182981059645083369476)) (node (lf 17047224494) (lf 1116987273641525292) (lf 17047224494) (lf 17047224494)) (node (lf 123709958062240) (lf 9150539935839179931724) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293473) (lf 7969669054559328321544) (lf 3293473) (lf 3293473))) (node (node (lf 10625756950164884652048) (lf 14227816532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120437257) (lf 8412670159695316156468) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983273) (lf 9371954913417183887446) (lf 16711983273) (lf 16711983273)) (node (lf 3424599) (lf 6493920523659648335884) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 15436144742) (lf 7674728321559367811092) (lf 4630585349)) (node (lf 129205167022243) (lf 1053928081825792028) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 1080987063388209206) (lf 14295916691) (lf 14295916691)) (node (lf 16174948529) (lf 1130534357749841932) (lf 16174948529) (lf 16174948529))) (node (node (lf 647215) (lf 123155772080156) (lf 8781559990880253329434) (lf 647215)) (node (lf 1466419) (lf 9150449844055423057960) (lf 1466419) (lf 1466419)) (node (lf 6376087635) (lf 1144019866924826688) (lf 6376087635) (lf 6376087635)) (node (lf 17114783967) (lf 1103492972534120516) (lf 17114783967) (lf 17114783967))) (node (node (lf 10256777044238822162438) (lf 16107044918) (lf 7969903263730184568880) (lf 10256777044238822162438)) (node (lf 15235326147) (lf 1080958476085837868) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 9150611993433217990732) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 7674566185375712411656) (lf 3522861) (lf 3522861))) (node (node (lf 1466531) (lf 15033172058) (lf 1466531) (lf 1466531)) (node (lf 128656552321218) (lf 1116991671688183860) (lf 128656552321218) (lf 128656552321218)) (node (lf 131407411962059) (lf 1080990361923141722) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539301) (lf 6272586616372495335436) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 92368305455144) (lf 7969687076654419230742) (lf 319495)) (node (lf 130304007577741) (lf 1035913683048022044) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 102260621770810) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 1130534358420930582) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 11275026472) (lf 8781559994178788212768) (lf 3288604689)) (node (lf 3691307031) (lf 8265096200508301541416) (lf 3691307031) (lf 3691307031)) (node (lf 630813) (lf 1008922871206674504) (lf 630813) (lf 630813)) (node (lf 3178761) (lf 1130534362850115672) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 12885491776) (lf 8781623064364780814404) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 9150666019036560490540) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 1053958868151517268) (lf 61029808365607) (lf 61029808365607)) (node (lf 3326265) (lf 7305703361494888349704) (lf 3326265) (lf 3326265))) (node (node (lf 15369412777) (lf 136354743648356) (lf 15369412777) (lf 15369412777)) (node (lf 130306155323589) (lf 105559156588598) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 8855491120846208843872) (lf 15906676941) (lf 15906676941)) (node (lf 3441009) (lf 8191102043237306908684) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92368171745412) (lf 136348770959414) (lf 7305793441184017317910) (lf 92368171745412)) (node (lf 16040452267) (lf 6862963506918730334248) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 8486529196882861523002) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 1103492970118201376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 123156845821996) (lf 7674737338654227218470) (lf 1812111379)) (node (lf 1531963) (lf 810742495758942252) (lf 1531963) (lf 1531963)) (node (lf 139653010940118) (lf 1026943867054456904) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326223) (lf 5903624711100845686792) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 15033172040) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 9150449850652492824628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 9371981933915436531796) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 8781541966586139164680) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952352403462) (lf 810733698457960476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 139646433034294) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 9372026982006338224234) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3219847) (lf 8781559983183671934988) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 7453160227091591118868) (lf 548869)) (node (lf 1035923583082487942) (lf 864776894657511452) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412365) (lf 1117004865827602486) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 1130485978969063432) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 352267) (lf 1116998269764829248) (lf 7674737329858134196246) (lf 352267)) (node (lf 62125695688749) (lf 8855211866882985787432) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 9371981919621785370682) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 1130496976098770982) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 136350985551916) (lf 8781559997477323096102) (lf 14161191059)) (node (lf 12550824107) (lf 954857684640120876) (lf 12550824107) (lf 12550824107)) (node (lf 6510338129) (lf 1144037459110920264) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 7674512142180183867400) (lf 3227927) (lf 3227927))) (node (node (lf 87971467526284) (lf 16643981384) (lf 87971467526284) (lf 87971467526284)) (node (lf 117661100425350) (lf 1008905279020531764) (lf 117661100425350) (lf 117661100425350)) (node (lf 131407143297191) (lf 9372026969911710318676) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 7969930263337716285448) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 13691314252) (lf 7453232284685629177876) (lf 1597575)) (node (lf 25841543503907) (lf 7822284264148849655836) (lf 25841543503907) (lf 25841543503907)) (node (lf 131956429430988) (lf 1144031961552699446) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792661942320) (lf 1130485979237498892) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6346382602072256233604) (lf 1117021359777448042) (lf 8191102050933888303130) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 1035920280117493800) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769417) (lf 8855392024062220468288) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056429) (lf 1130522265135022122) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626117) (lf 12482723894) (lf 8191264189316566958122) (lf 99516339626117)) (node (lf 12953460897) (lf 8634031084182186917932) (lf 12953460897) (lf 12953460897)) (node (lf 7181475939) (lf 1080976068271882316) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 6272586614173472079880) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 131955623329876) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101460473106039095304) (lf 9371900851529957670964) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136354878750888) (lf 1035951066443415642) (lf 136354878750888) (lf 136354878750888)) (node (lf 3211615) (lf 7969660049559096819724) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000343173) (lf 16644104312) (lf 8191246162823429537812) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 8855355975473992138780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973385299) (lf 1080989262411497526) (lf 5973385299) (lf 5973385299)) (node (lf 811059) (lf 1130534358286712852) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 136349911810076) (lf 7305658338692754096160) (lf 1433739)) (node (lf 12148170915) (lf 1026913080728682536) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 8634103152771341254720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 1130514570432561222) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 112162668904506) (lf 8781650074967428808752) (lf 1269787)) (node (lf 15235375299) (lf 8855446056262632734764) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 9150666036628746534988) (lf 195719848542276) (lf 195719848542276)) (node (lf 3309873) (lf 7453232278088559411208) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 16643981402) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 9150593965840568942644) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498218) (lf 1144042956669141082) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3359083) (lf 6125039685380314759180) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 94567328710700) (lf 7453232285785140805654) (lf 1630343)) (node (lf 3288719399) (lf 8634085118581622439964) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 954865381624414266) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 1130511268944838682) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 131952670539816) (lf 7305703377987562766374) (lf 11879456909)) (node (lf 4362526761) (lf 1080956277062582312) (lf 4362526761) (lf 4362526761)) (node (lf 69825498701911) (lf 1144030862041055304) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 5903588682303826657288) (lf 3326217) (lf 3326217))) (node (node (lf 102264984453258) (lf 123158187999296) (lf 7969930297422576746566) (lf 102264984453258)) (node (lf 1026932878448541828) (lf 954862082686631988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400238163494748198) (lf 8486511196778003169364) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522875) (lf 8781442887394336833544) (lf 3522875) (lf 3522875))) (node (node (lf 810742502202294404) (lf 136355146301546) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 936861435992506508) (lf 1116998268757737526) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929895) (lf 8634112179761805312100) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391859) (lf 7674638245168773726220) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 9060286475) (lf 7231817312605183361044) (lf 548875)) (node (lf 26940786663433) (lf 963856087936057372) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 1026937269984591926) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1130496974085505032) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1400971) (lf 128652189450312) (lf 7969930271034297679894) (lf 1400971)) (node (lf 62125695672337) (lf 7084360464600666636328) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061472918) (lf 954868679756546112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 1103492970520854566) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 12080185396) (lf 7305703380186586021930) (lf 12013756563)) (node (lf 12953542831) (lf 8486340038001930223660) (lf 12953542831) (lf 12953542831)) (node (lf 53332287299617) (lf 1080992560946430024) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 5903633718300100444168) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 13690945612) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 7822338320538517733428) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999717) (lf 1035945568885227606) (lf 16711999717) (lf 16711999717)) (node (lf 3211601) (lf 8781623031379431981064) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 14362402902) (lf 7305676346494193844244) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8412580074508629049372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 128649974726710) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 1130496974353940492) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7527046286980775231620) (lf 102265050841116) (lf 8191147086930162090010) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 837761895707918376) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930391) (lf 8634040102376557953088) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975227999) (lf 1130512369932877872) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 810733704834072708) (lf 14227767350) (lf 7674728336952530599984) (lf 810733704834072708)) (node (lf 5033730115) (lf 963864884297777196) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 8486511192379956658252) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 7674539163777948139528) (lf 3195179) (lf 3195179))) (node (node (lf 123156108116112) (lf 123159664394326) (lf 123156108116112) (lf 123156108116112)) (node (lf 50032947060803) (lf 9150548929844295155764) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 1144037459110920282) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 7231799293808627335180) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155205) (lf 85771235688476) (lf 8781559987581718446100) (lf 1155205)) (node (lf 164929965760524) (lf 8265096193911231774748) (lf 164929965760524) (lf 164929965760524)) (node (lf 119311307530389) (lf 1144040757645852726) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056437) (lf 1130500273559961622) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 11274731560) (lf 7305793446681575456800) (lf 1140957193)) (node (lf 837768498751226002) (lf 1144006672785145896) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 745549) (lf 954875276826345544) (lf 745549) (lf 745549)) (node (lf 3285391) (lf 1130517869235929162) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 123157785346106) (lf 8781541999571487998020) (lf 50031738724379)) (node (lf 46734412128323) (lf 8634112148975479734316) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789637) (lf 8412679184486756958292) (lf 15369789637) (lf 15369789637)) (node (lf 3473717) (lf 6494019600652427411464) (lf 3473717) (lf 3473717))) (node (node (lf 15369314467) (lf 128657893703776) (lf 15369314467) (lf 15369314467)) (node (lf 5167996941) (lf 9372062981116543303732) (lf 5167996941) (lf 5167996941)) (node (lf 16175177963) (lf 8486529217773582450784) (lf 16175177963) (lf 16175177963)) (node (lf 3162479) (lf 7453205258689818394636) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205138888510980100) (lf 1144008872681259052) (lf 7453250300183650320406) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 8634112140179386712092) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 9371900854828492554298) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 1130517866014703642) (lf 2007269) (lf 2007269))) (node (node (lf 14026940553) (lf 11543167020) (lf 8191147093527231856678) (lf 14026940553)) (node (lf 8120705077) (lf 8486529186987256873000) (lf 8120705077) (lf 8120705077)) (node (lf 69825364451359) (lf 1144031961552699464) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260685) (lf 7305541231908302716936) (lf 3260685) (lf 3260685))) (node (node (lf 2214830107) (lf 131954281152576) (lf 8781650087062056714310) (lf 2214830107)) (node (lf 47834058006599) (lf 1116991671687888948) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007335) (lf 9371954912317672259668) (lf 15504007335) (lf 15504007335)) (node (lf 3522881) (lf 7969876220142187741192) (lf 3522881) (lf 3522881))) (node (node (lf 1026919682631024772) (lf 6346436651858344083484) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 5436465227) (lf 6040387638) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897103) (lf 9371999957110039068772) (lf 62129856897103) (lf 62129856897103)) (node (lf 3252619) (lf 7453376395475658784780) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11275427880) (lf 7969687075554907602964) (lf 77978150488493595035746308)) (node (lf 1384615) (lf 1035913683047727132) (lf 1384615) (lf 1384615)) (node (lf 101553310987325458780586000) (lf 1117009263874179126) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1080995317913796782) (lf 1103492968507588616) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 80999653353768227677749252) (lf 1117009264881107028) (lf 6125039693076896153626) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 9150395800859894513704) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603593) (lf 918839883140268096) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050661371723990) (lf 1130525563401519142) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 46732801187861) (lf 12080332852) (lf 7453367404769078444074) (lf 46732801187861)) (node (lf 12886425774) (lf 954857684640268332) (lf 12886425774) (lf 12886425774)) (node (lf 123710025113761) (lf 8412670172889455689804) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 7305586267904576503816) (lf 3211553) (lf 3211553))) (node (node (lf 53328528793629) (lf 136353133035596) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535120453641) (lf 7896161325630509187124) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999657) (lf 8486511197877514797142) (lf 16711999657) (lf 16711999657)) (node (lf 3490133) (lf 5903624713299868942348) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 15033491552) (lf 8781442893991406600212) (lf 1089541)) (node (lf 102816082665643) (lf 963856087936204828) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 1026943867054456886) (lf 6107619411) (lf 6107619411)) (node (lf 16175177937) (lf 1130514566540247052) (lf 16175177937) (lf 16175177937))) (node (node (lf 647185) (lf 116558702215196) (lf 7674755346455666966554) (lf 647185)) (node (lf 8855301943827497320592) (lf 864783492264230952) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136354006221012) (lf 1053947873035239488) (lf 136354006221012) (lf 136354006221012)) (node (lf 210015244632158) (lf 1130522265537675312) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 954862087519248516) (lf 15301640246) (lf 7969885249331675054128) (lf 954862087519248516)) (node (lf 13356277955) (lf 1026915279752085548) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 9371954907919625748556) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 7231844327605877866504) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 131955757547606) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 1035926877187555380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407546245347) (lf 1117018059967332442) (lf 131407546245347) (lf 131407546245347)) (node (lf 3424613) (lf 7969669056758351577100) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1613957) (lf 774711497837576203) (lf 6493947550754970746902) (lf 1613957)) (node (lf 15906218155) (lf 9150539909450900865052) (lf 15906218155) (lf 15906218155)) (node (lf 9002984002601856041108) (lf 7822284280641524072506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056439) (lf 1130514567211335702) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 112161460944936) (lf 7674737335355692335136) (lf 2214731785)) (node (lf 134152566751380) (lf 9371864816135868874792) (lf 134152566751380) (lf 134152566751380)) (node (lf 794653) (lf 1117004865827602504) (lf 794653) (lf 794653)) (node (lf 3416479) (lf 1130525566220091472) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 131953878499386) (lf 8191291225207982391364) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 8855491092258906521644) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1008922871206723668) (lf 15906676933) (lf 15906676933)) (node (lf 3227961) (lf 7969759126551875895304) (lf 3227961) (lf 3227961))) (node (node (lf 11611218053) (lf 126459138850916) (lf 11611218053) (lf 11611218053)) (node (lf 130305886871749) (lf 1144016568389681206) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 8634112177562782056544) (lf 16175177957) (lf 16175177957)) (node (lf 3342703) (lf 7453232280287582666764) (lf 3342703) (lf 3342703)))) (node (node (node (lf 756683911430455428) (lf 117656804573238) (lf 7969786155846221561878) (lf 756683911430455428)) (node (lf 16040468655) (lf 9372062967922403770396) (lf 16040468655) (lf 16040468655)) (node (lf 135804250415303) (lf 1080966172667232314) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 1130494776672829472) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252833928) (lf 116559775957036) (lf 7674728331454972461094) (lf 7674638256168252833928)) (node (lf 11511308769138041061416) (lf 8855491090059883266088) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 105785658223678075989245982) (lf 128649974726728) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244303) (lf 8781280757807751200776) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 14227767368) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687883331) (lf 7822284277342989189172) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781959) (lf 9371972926716181774420) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 7674737322161552801800) (lf 3227975) (lf 3227975))) (node (node (lf 88858040197222780681601030) (lf 774704903854850076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 128649974579254) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 9150666050922397696102) (lf 69826438324303) (lf 69826438324303)) (node (lf 3449251) (lf 7674755338759085572108) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 1138742) (lf 7305631310497920057364) (lf 1335429)) (node (lf 1450153) (lf 7084387479601361141788) (lf 1450153) (lf 1450153)) (node (lf 132506252353741) (lf 1026938369496236086) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 1130525561388253192) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 136348770959450) (lf 7674566195271317061658) (lf 95118293082253)) (node (lf 106114751783081) (lf 918826688061030440) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882121) (lf 8265096213702441074752) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708437720) (lf 1130512369530224682) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10182981059645553156100) (lf 128654940913716) (lf 7674737340853250474026) (lf 10182981059645553156100)) (node (lf 17047175342) (lf 9150503889449974857772) (lf 17047175342) (lf 17047175342)) (node (lf 123709957996704) (lf 8265105227498765598796) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326241) (lf 8191029983444245594120) (lf 3326241) (lf 3326241))) (node (node (lf 87046201075363972919820304) (lf 123159530176596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166948361) (lf 8486457135990288580660) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081577) (lf 8855491115348650704982) (lf 16712081577) (lf 16712081577)) (node (lf 3490135) (lf 7231790286609372577804) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 7969876226739257507860) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 1116978477548503068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 1117015860944044086) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 1130494775867523092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81605370723245044590002182) (lf 125354795368476) (lf 7969930273233320935450) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 918826688061177896) (lf 3691421747) (lf 3691421747)) (node (lf 6376087627) (lf 8412724209487914467392) (lf 6376087627) (lf 6376087627)) (node (lf 17114718431) (lf 1130514570298343492) (lf 17114718431) (lf 17114718431))) (node (node (lf 84023517546408279781031942) (lf 16643981366) (lf 8191264192615101841456) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 1116987273641672748) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 9371972922318135263308) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 6272640657369000624136) (lf 3178801) (lf 3178801))) (node (node (lf 1859747) (lf 15301640282) (lf 1859747) (lf 1859747)) (node (lf 112163810721930) (lf 1144013269855060020) (lf 112163810721930) (lf 112163810721930)) (node (lf 131407411962027) (lf 1117019159478976602) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359079) (lf 7231817308207136849932) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 1035920280117379083) (lf 8191048005539336503318) (lf 581639)) (node (lf 15906218125) (lf 1053928081825939484) (lf 15906218125) (lf 15906218125)) (node (lf 52232775721031) (lf 1035930175722291258) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 1130491477735243802) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 123156577386536) (lf 6494019617145101828134) (lf 5436088337)) (node (lf 7986405415) (lf 8412670153098246389800) (lf 7986405415) (lf 7986405415)) (node (lf 12839366270349736509468) (lf 1026937269984591944) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3211529) (lf 1130534363252768862) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 112163071557696) (lf 7674755370644922777670) (lf 102814874558611)) (node (lf 125908377247941) (lf 9372026947921477763116) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780391) (lf 1080980466318393428) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359035) (lf 7453277314084833198088) (lf 3359035) (lf 3359035))) (node (node (lf 15369314437) (lf 139653278580836) (lf 15369314437) (lf 15369314437)) (node (lf 114912724033677) (lf 1008911876090232886) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 9150639026026098540640) (lf 15906676909) (lf 15906676909)) (node (lf 3457393) (lf 7231889365801174908940) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92368641532038) (lf 102263910105146) (lf 7453367393773962166294) (lf 92368641532038)) (node (lf 1433767) (lf 7822194198753371848744) (lf 1433767) (lf 1433767)) (node (lf 135804653068487) (lf 8855464078357723643962) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 1130514567882424352) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 125355869110316) (lf 7969885243834116915238) (lf 1812127763)) (node (lf 32439015923739) (lf 7822230229749414133804) (lf 32439015923739) (lf 32439015923739)) (node (lf 17047486687) (lf 1035951066443415624) (lf 17047486687) (lf 17047486687)) (node (lf 3195157) (lf 6493920521460625080328) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 15301640264) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821732469624815622) (lf 918833285130944564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526567) (lf 8855491114249139077204) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408201) (lf 7674755336560062316552) (lf 3408201) (lf 3408201))) (node (node (lf 96218610196643) (lf 810733699665920028) (lf 96218610196643) (lf 96218610196643)) (node (lf 7449731143) (lf 954875276826345526) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 9372063010803357253738) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3416479) (lf 8191291194421656813580) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p35431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38f40ad82591d760f6471080d900b20954755826504921a943508319245a0c7c190827f1d32084c0db82930e7e1d0c36286cd0e421b840fb82dd1cba05040808e471dbb00ec03643d99c7a013c03083d900f13b563fd872080ef018403b4e3d82b63b1493f8e8504ea38f412486a50d420c6c1908ed502d205b49378e749dab034491a808303361c5c36486eb012e00dc01c91ab1c413b363fe870e9d8b1a9c35286a304c2023c13d89f687b3056c35386a50d461a8406080c506360a941ec826113ef06ec12343d982b61a9435080c506360a94072832882b7497c75589f724da49fc75d824b1c7a039492f8eab24da49fc75d89f7049638f4045804f014e05e473a816913ee497c755926d24fe3aec1258e3d0116013c053817d1c8e02ac13280870d4203f493e815b1cba016c0c7927902721c1438386c90d9a1c3c37b8157017e0f649188ed51dbe0fbc92c415ba4fa27dc92f8eab24da49fc75d824b1c7a022c02780a701560f1c13280870d42056c1ec8ed5098e3b7c8ce8ed91d8a117423a8edd234e120476651a787de0cc41ca805f06f61dd436286dd0f1a1064145807523523882762c6a10a050f661e386a30d42475c1ec83d51d9a3b1476c805f07e20cb41c792771dbe13fc281850508ba469a940c7fb0ee949de1f8805f032202fc37986f70d8a1b343c68777082e138c1bd415b9d76092c71e86a302b63b548eb83d907aa3b347628ed9071e25ea3c4c0bf0e1e1b3e3fe86f482b73aec1258e3d02fa391c07e83c7010e1a8c93b8ed907de4a043c486cf0e22056c11589c2a503021c35283b70456253293bc3c70d4246741ef8edf1d8a48c40c89276a4fb49b493f89f724be49f4755527f8d4a1a8413a8327063549f675d824b01b238f4710927b809e46a293cc6a50d420b7418f827f1d3149de197815707661c443e98788a4eb021c132832301ba49d290fc6a50d42487a93ac19b24e702fc938d23f0e2949be3528163811a058a936c6a50d42493418c526b82020502384c7090fa61c9a934c13900da499e38187fb0db9499638b92638ffa1bfa930c8030fc9497e35286a303e3023c0f8525d808a01e292dc3d5078149668ce8ed8a4af02441e252558da61ca2929c16700620f12928c1a90a3d493e40287c98ffe1f22926d2490651492e35286a1249309d418f52478e5202fc36986faa47b1a9491e41f184f6090a0f4c1e9003e07c2922c01d005e07aa91ac6a50312062c73a8e5d011a48f2913c1b703ed27de35286a106320c84915922d244e082c91d80c704c609fc13a827b1d323aec755805d036e021c91a80b305261cfc362872d045e491476f84ff248e39d40a9818902923a140d489f6a48f1a940b1816703520424742818b1cb9491635281930322397473a923d8212059a91ac20b06421a8491a8e85247a3b648ce8edf2462490c06c8e21009201e2921c293248302fc39f923f8ff61bca91ec6a301c20a4c39f86c50de602fc1f783f1245d48d635286a101ba0a4c39f87450d8a1b3c379871b017e48c476f84ff0a0a067c0b4923502c639d291dc6a524731a8418f5237843e0ca291ac16902d605b47238e3d2467013405352318d460ff41fc922f9d9a475c76a522d8d4a1a84064831ea44f48ac9168e21244e232a916c04900f548ae35286a12453031418f522784223a64912c06504fe488e0dc820090032004359407d80c201f2910c06504fe06e410147df9012189436cc6d90fbd487e06280ed243b0ca418d521b81c601e28c4c6770d66462434d5219804200cc0f3521788060f9290ac6a5242702340b341c58ce212b434f41c38386071433552118ce21aaa907c4150c51483605083eca41719e434d52098cee1ad23a5c7ff0e95481e342837308cd48168e18034a40319b421c84ad2401480e34186b4a40304ac22a51ff8cda1a7a3f4c7e90c9547f6211863ea3f703c415851f9835214823ccc8030f311d363fb874ca3ef0abc15080caa3eb18ac35551f3805e00c429e51f18142069c0c151ef834a02840c151ed8cbe194435551eb84f608fa8f4c6b11003188c40088030fb1479e3378452a3cb00740188364837b06f40dd830ca3c70c348f0c08f037609ec12051df890211f408951dd80c2088403e51db867e0efa8ecc47109f5475e048833f0789475614b91d38e4247463fd873e861b1a9418651cf890213ea8e6c6a10d550e1e03383890d2a0e1a8e5c7d30e1147260338389238f15b42bb866aa38b13ec34984fea38706f40df866aa383019c1c351bf8d161a3c27e51bd80c203cc03c51bb81d606b28dcc107088546de07581aea36b03ac8d451a38d4246748d147a58ff61e928d9c66d0d161a7a8d8c517085946be35086a30d4a322a8d6c5ab0b4a1a3434f51ab80c203b410ec21d00f546a6030822100f5469e1bd8417234b1dd43fd878c891f1a2c34885a0877f02441df4489891e196c24451a39c32131c70f51a18916122434a919ea333024419c9198a33f019c19b8388a33b145c27f519b80c203bc03c519987a60efa8cbc43f088246560f281d30069464e0e0823ea3231fcc8c7c7ff0f69194e3308653231b1784355518b8cd2194c09382d6a3131fc48c3c803100146160888160a30710ec21e8034a3030a34314517f85860c028bec1c104f208228bdc49b081e45da8bcc411082a34d28bbc3730745) (ReplayFast.packedGroup 6 0x21bc134820b0d4e1a947628487030621b458d824b01a62ce4587869f13f218fc0a7886b1cc2397c5a2819724612c6e0438e2d1c5238ac5a880dd0312491a435c6a50d4621ac59c8b0f169e1a7c4fc85af083e053c1e08e6c90db1a8c35083f508020ffc9698e331d923b2c04883c1049613fc20f869e890f21bc0ad86a110da121c1fa840107fe3b248ce8eca90db2d5c03186a10cc2195c06680e101b2034c71c8e03233a4b5c03c91b7003a146491a4487a4563b1453792790cae197c2c58b5710de082c0ad86a7090e18fc756869f049638cc7148e390c420e5c53892d71c051a7e35186a1169e2d542f4886c890f4a6c5ab82690d42198432b864f233a3a741258b3916aa2c6c96e869f090e2d4c59984ed093e3b6a74ec0871c5a38a471d92cf16a129be93c929b0cae197c2c58b5702b621bc134820b044209547438e9f1c1e0ffc06c92cb1c5e00e496a839707320e4c7528ea71d3a46647518a6f01e64b72537ce2f1cc64a4c35181831cf205b496d8a6f0762297296ecb5700c614640d7926b03094b6e0c4816d017e026437987fb0dd14b2e96d822104aa383c74f808b25960e5c1c98ea51d3a03a41ef805101554b6e11082551c1e3a7c5ab8ec503b2022c965804f072e0e641c98ea51d4e3a7407483df06d602a422884290a32060212ac6a50d46023c13d824304aa3b1296cc08b008a029a643c6a50d461a8464385e9190529c63528dbd190a053c53852d780c601e4022804703094b5601c929500e207e436e80150d8a1dd41be52d387f60ffc76352d18d9a054c96652958e421ca436286d30dba1dec94a52cba4f2095494d86570cbe162c5ab815b10de09a41058e871d3e383c1ff80d92596496c751833106fa1dd43bd86c50da61b743948071000a07e2967c72503221b34966c6f7017d4b2e353863f252209a435292931cc63a7c7528e0f07fe18846de8c8502a602fc37986f70d8a1b3436e8777252b4a5403852c98fde1dda962c4ff090d3ab6043929b0cae197c2c582690d4e18fc75692c516a21c8439286c50d9a1cfc37b92c70c423b247378ed707fe064405f52c78d4a1a8c6f88c8504560a5a962c08704d21a943518e931cc23a5c1fa8621032237c464280bf04561bec3a38296a537017402f8e8c9d5b021c13486a50d463ab41fa86211be236f4642822b052e1cfc36286f30e4202fc5a881531cc13ab63508e931d922d441ff87290da61dec1c0845d0a052d460db81f890df49e40ad8b5110de033494d806324ba3ab275bc06300f13ab674482551d3606dc5ab8e6500c60334058826f00ba082c35186a11c22035c06d8e7b1d6a467475c804f258a1b2439181f90ab2158475791d7233e3acc1c58ead0b5e131c23c8cf7073e3ada962c08b25721cbc3c2925b1d6616bc2638231076e092495fc3c70155496e04586a324b54a6e43780b316a2056c93c8e8904de01741058e4f04aa3a6c0db92bf1c22035c73d83d905ba39940fb80ff25361c9a95fcb5110de4af6066927aa57708ac642486f96a2022c93c8e8902b64b1c12a8e9b2476032443792bb258921be0db92b904de017410586a316ae399443781f90ab2158475791d7257e3acc05f85af0dea1b243c2923d1d72131c1dc832b071148f635092bc90df2d5c73292b904de017435087250e521b3436986f70ef602fc91e81911cf63ae48ce886f1d69095604586a50d4609ec12a8242a58f1a943518085010e399474d921504f600bc12352c59c9e4ae4137805d041602fc37b86cd0e4a0b7402e86a50d4607dc91381b51d364b0e13d8246a577022c91e928f237b0f6473d4b5182b64ae493c8e8904de017410586a50d423b14718925f01063a6c18c91bd257602fc18f80c7247a39ec5a88e4f251e064c9378eb9258306a427f4b51836e09bc02e86a116ae4afc7328eaf0322158475c81f9233a2d4475a523d8312062c732923d1c9d4afe3508b571cca064475c92bd8902140a95dc05d04161bcc36286dd0442384401c806ca37b38c406880d5019e39ec75a8e11009246f295cc6a307f60ffc5afceb323ae3aba5abc08d24792d4639486d30ef621be1fa805d0d4213fc281851508ba120475b8eaf072a15841c0486d8d461a845a88b5f16ad21ae35186a110de21b42f9886a96bf17cc5af52b780b600e4067923ea56b011c8da4009810e092c0698008a567475c76552b18d420fd42008ea5233a3aa2957c05b01b2084c05f86f30dee1b1436686dd0e0e04e6036800302714ab602491a8a557025c14992a98dd61ff43a052a78122032a94ed29d017d4a963f78706a547239c2f488eaa5431c1c94fc7ef0ded4a7637c929ba39604e23a3c6d30e8d4a6694b8e730326392294bc18f0322396a94ac00706f9002613486a30526490c39f800900b6017c3628e4d1ca61cb48eb82310b5e395a949c085010e398a948c0e101b2386a947ce65031e393a946ce63031e3932919c08b02fa48ca945c7030ea54a263c283b48e071fec381523f80da02fc91f86dca50f1a94350832906314a163e98710a43b1a9435080e524394a0e35286a104562ad42f98ab0a4fb1a8c3508a85151617cc541527984fe48ea3efc7df0d6549de13d831ea4b3474c1495235890e050a918c26700ba1a9435091a7a4863a6619083189cbb082c1004e4784fe0c7a71ec18f02710f660bc926e82b7)) (q (ReplayFast.packedGroup 6 0x48c22aec15b0ac221bc134820b0d4e1a94350824b1c66088492d863f1d924a441fa86210ab617cc1158c8c8ab706dc02e86a50d461a846e18ccb0d8a1cfc74c8298890f1a8c7308e6d0ac2475c73443a7968a2d5c94981970ab221bc105927902b61a9c35186a107f616bc1d38e6100ba1584734923d1ce6121c124824b1c5208840278e0901b2156c2ae863f1b8637f427684e51b3e377423c851a8abb022c03180e9233e0e241c580ab1cce0cac23c83c7007a39c41da839f0f1601c436a86e68ab7022c12486a30d42187c31085ed051a39bc66680e9114a10b2243cb57036e09a410586a50d461a84118872d0d8a1cfc18c8321052a0a4c2f680d916b6121c70443a782b62d140cb886f24f20e9c5ab92930b5e157474b923d1d1a156c2d78b548abb0fec2ac806304d21a8c35086610c9e06442638dc70bda370c2cd8db319ee1574746919f07163a2c23c835516a515763518cf711360cc41b983b90f0a1b2437a87a7017e13d406680dd01b2141473b8e0d25ae46da119c6f30e5a08cc0a980bf0442036470643a782b62d142d781970aba0e9c5aac4c516a9332e379872d017e054c11a4b558d461a846e385ed1b86167c2cd8dc51b66150c9048b4fa30e1eca3dacec9247a3b5a36dd1a31c15157e2ae855f036e16bc134820b0d4a1a8c35082310e5a1b1439f831906420a542f68b5b1b8e46bc0ec84c905fe37bc36bc543088f192c93087b2874f065c0ad85610aba157c5a285af07f62d5c949886f04d2082c35386a50d461a840c884c71b8e31d42f682ff1b8618fc2cf859b080637146d98cf7169e036435186610c9e150c3d987b50db61b5c3f2877f0c960e941d384470696124c5a9c4531ab92d3e02e80bf0de61bdc36286cd0e7e1c9414c82e9244d2d165ab9293032e056c4378269041649e435286a30d423a1c731805d0ac23a7c8eb923d168a3a8c75483fb0322131c05f86f30d8a1cfc18c8321053217b42f38dc6845f013c053419796ae056c4378269041649e4351819723ae48f411782551d0e3aa47318ea308022cce0448b4500ba48f475486a50d42064459991a6968b018c06680d901a6383c92e8e2e966748f475484c70322022402e8b57049229bc05f80cd01b2034c7078e2f25ae4b62537c2490112017435286a10dea1bdc36486cd0e1e1e1439281f900220054915831f02ae0ecc0638169078e02540568e2e890f3b140318045243508be0cb923d16ae056c4378269041649e411784870b5e2c6c7308a6f1d2d2c6e043805d036e2d441188723161f1ff43974a6f82b649e4105886f032e08bc24385af0d46131c6dd8b3b0b2e07546e28bb90d4621ae1728c2e890f021c91e86a323ae2d5c0318e6d1d223b4c0c8840124620334147c0d901a6386492e8e36845f021c91e86a323ae2d5c134820b0492092c117861f0c420a3414784871cda3a44769819100ba2d44200924689d74a7c392448784161a8c1fd85af10d613ac02e8487113513ae10583fb0b5e21ac04386a31d3a022c27586cd0e4a2d447498e6101d2131c027842d196e229605388a383520ca2275c08b0d461bdc3e880bf0bfe0644275818d09de39bc6d48e5f196e013c07481a9014d21ae0438e3b1d2e3b5c045804f00ba03a40558b51078e0f7c3918ec30d920cbc944422fa47a2d5c134820b045e0fec2d785fb0fa21b34392886b1d2e21b602e8b5090d7082c351886d0b2a228c4358dba90db1a8c4528dc310d72d44243c4c71cc108be1258249010e48f435191d716ae09a471b8e6d1d223b4c02e8b51009e10040c887230e4a1b24366870f0dee1f4405f85fb01c208ac767808b0d46475c5ab8e6d04d203a4053923d02d23b4c2008191017e055406e80fd1cfe48cc722419796ae056c4378269041649e435386a50cbe195c2c58a6f032e022c11782490be2121c31f80e924b621ac2d7822b1d8e317c0278221015638641ef83931d7d21ae969929b0d4636ec2fd87d10d9a1c945a88e61098a3a422f8c249010e4a6c134820b0d461a843108c87051a0a3c1158ccb1bea36ec43585f101d2496c43680bf02a613bc73989f9a33a0ca2436c08b010e4a6c37a86f70d921b343c2872516a23a347488331076a013c95f486b810e4a6c7498ec91cde2d441ff92d10e49121e35286a3257637c2117c19714de021c93c929b0cae197c2c58b5702b621bc134820b0d4e08bc73081b716a21c8439186c50d921cfc39782310b5e39b492d863f1cde038431092c6845f1a9c5378487032e021c93c929b0cae197c2c5815b10de09a410586a1045e18fc435886d13f218846438e931d9206dc5a883ff04421c8c94886c924621cbc0a9823114e317a46e049f981161a8c53880a5078121b604386a51d9e4b4c74880e10c4248c46de8153190908be5378197010e49e494d86570cbe162c5ab815b10de09a410580e924b64b4c436886b1d2206dc5a887230d921cbc118822f13f229c496b869e93f3082c35085e91b8208840a98e1901b248c2435c6a310d521b6134820b0d46187c110869f10d716bc2628dba8d3f3a4470c8b5101b24752243c19714de021c93c86570cbe162c5ab886f0416056c35386a50d461a8459c8b0f169e2d5434f85af0bee18fc074925b1d2239b40a9814f246227e406e80d925ae468c73f419794de021c93c929b0cae197c2c58b5702b6) (q (ReplayFast.packedGroup 6 0x1ffc3b04dfd8fa61cca6fac7350f561bc26f7c0e704b20ac2117c08b01ce09641174dc1a4fe3992687c1c104f2091a545c2732445193e545820b0d421a94936927f063e09fc3278d0f1cc9193e93f864f0cc62c4490a83d905ae00bc00e8ec503cd1fd63fb87f48df71bec05f4bd5a4fe3b12545c6a315022392544c79f0f62202a396c72d23a20a4a543c6a7083e18fa542c68109ce1ad2540c6a10d4a29fe42b831e94fb1b6c1944a7b808a29e607191a890af0a0c13a800890ab0a0c18f46ff85860c0a36dc0e524651b4e37f87fd0dbd01ee92f82850c9e198c32f86570d421a9c35186a517aa2d6c0ad927904d237045458a7d15022a1442b885524fa1b4c2f485f70b162a2454391d70c7e01ec36d89ef162229ec17282d714f11b6e0a986c901b2037436d49ef9cc616bc736407ba45a193c3308def00f6007402380450096485422c818514fe136c4f74dc1a4f22f546e04df180f637be075921e9b8308341098e0d1b3f012403e4d0f841a3982665c20d1d2d2f5e35086a30c3a165430c4bd5850a00245adc28324752d56352831896a7011c03e4b4581c64b62588c1032429229673f818b1cad226e73c81890316398c5ab8e4c90df1fec396472580924772366c6a31d46475c74f46c580ba09a405f86f70d9a1c9437986c50e7e1a9435186a116a248c42ac928306322be419085ed05311e9e047827b0d4a1a8c121824924611b8619082988dab1fbc39246d38d461a84545927d150a164c2f48a868abf1c642aec7ef0dc113be3518e1923ae38521d3c05d041e3b72147c6a307f60ffc74891d71d19065e02d80bf254204fa004d27902b6082c437819709de0a3c74886a323ae3a341ff8e4b00b61b5413486a50d424a1c18c923b064209ec1d38e870012021c71680bf24b61bcc74986c50c42156e39f8298851f15740cb815b10de09a410592790d4a1a8c350865f0cae01749169287063248ac91d80c704f60a3c8eb83c50b160084018832b067248542ad8e531ca239341ff856116a21ca4369877b06fa0e4c03c8e068ab74a4c190826904160b742ad928d25624abc03c8e0e8ab7017413486a50d42489c39086c50e7e1e9c07080d30ab615846278bd50bd208ac14a428f832e1a943508319064248ac916805d0aba13bc0ad886f04d2082c72b855f05ba06dc0fb87210d8a1cfc14787a784d21a943508293053208ac2f48bd68ebf200c3af45f186720fb22aec6a50d420c640cb855d0be2095472645f18aba13bc93c815b0d46197c32b855f23ae162c2f882551d0d17c635191d7247609ec3d38e9e8abf0954751455d89de065c93c86a30aba395c74882dd1275157693c8197250e48ec063922b010e0c840ad886f04d2082c35191d7078a00c490a855f1c963a341d3822107fe1574706455f8cae197c35191d70b16089410586a70d42157c31f840324b6467494c85f11136156c76584010011226e35187a78ac20b7462545f1844a394c71383ff0011157e134820b0d46157c72985611be22c6c2f8824b1c4d157e16e889a8ab71a8c04891d7078238cc1ea8ec889df1e9c0ad83fb032e21bc10586a50d424a1c18c922b24760c84063827b114a39342d784ef0012389c1ec8e490abe092402780a7035213fc72d84c70ab5157e2d7808904d2082c2af8b1a8ab71a8c4e144ef82b6065c943923b04f6229472685af0d4a1a8418c886f0d46156c93783d903523b1471384ff0496396c5ad84ef1675156e059815b032e4a1c91d827b114a39342d787a707f60224437826904161a9c3508e492532467431f855b1cb122960cb9287247609ec35286a106321e9c437815b0d4e1a8c452818f03260b74588928d253216bc8ce863f1cde18846284b118d461a8493781a909fe3aa42d7893a8ab718842ad48a5832e4a1c91d827b0d4a1a8418c8321032a1e9c02e815b07f60eac044886f04d2082c35182dd255e088470785af0012489c6178e030e4a0f643668e090dee1b6c94880be91371a8c3508c5318a217b462547a782b60fec044819710de09a410592790d4a1a847259287063248ac19083a70aba0884706455d80b6036405f9243256e1bcc1248e2d0d8a48cc36e8edd1c7d0e9e350818f0326398474b92c124dd095613d923a832f09540cb42339d2215847634197832e2d5c0ad886f04d2082c93c86a70d464a4c5a283a7090e1574748809123ae4a6c74683ff0daa08cc2f385f30f4e18fc92d91991c5a0f04745824b00820f1c14b92a901351bae3fe86ea8f4f1a943508dcb191a08ac0a986c9a4820a5a119d27910de1b540ad86c904651b5607080d31d26496c716423382b649e435191d71d1a0ffc94d886f04d2082c35386d5052e1cfc36282331676370c762925b0c7d1b5635191d71d1a1a9c1258e2d0442496c706863f1d260e5c68746c98d461a8431085ed1d26496c7628e2d04962d6a2aec15b24f22d5c0cb83a7090e2d14949886f04d2082c35286a30d4201742ae91d7247a3b4c20081910442386406c80bf0de61b1439f831906420a642f685e713d115760ad8561036e21bc134820b0d4a1a84763855d0d9208c439686c50e7e0c641908295052618840698ec924b638ca364c15b0ac221bc10586a50d4217d42f385f30daa496c7628e3316822c4406986c88dab21bc10586a70d4a1a8431f8ec91b96323407086c982a6) (ReplayFast.packedGroup 6 0x1ff43c24707811e09c406543c181220f02362c6a307e60fbc75f42a98552032a0a5cc8d0296033406b80d9019e036c73c8e2b04ea022c665414ba4f2052a1e2c14f1025052e1e2814b191a1a84270870724961b148ce92868d8b179400480850d463a4c75a8ec90f6a083c8eb818f1d9e0fec36287a71d491c1e5ad815a8def056c35082830d4a27e418d43c5a4f2100c0a58c8d0d4213fc282850308ba1a9c3528b5b02b60fd4925863f1cf600241de923d08e248ec13d83c50c421bdc0c781531c96083c55946f78c420fd40428059017e1bcc37b87fb0fde1e34383841d1c760e8410786c51d4d0f1604281471d124a3c72780ff05ba065a1dec4030d4e18fc32f86570d421a8c7468eaf0b16083c3108af286ff02fc950813a829749e40a54233817e1bcc37b87fb0fde1b743bb806f000e0dea0a5c3bd02960db4646808500b2197c32b86a10d4a0dfc0ad858b07fe08cc73d87770fde1bdc05f818902a639e400483c5233a39dc2b0820f15610f1632b836d0cbe162c3538e930c7e1584642437f877a052c64686a109fe1a8c57d8af507ee0dfc1c98e9501220f1414183390c32468c760437f82960ef464686a10a0611741418afb00b21a8435186a50c32187430f85590c623a4c75a87750636083c1bf83210ef92bee35086a304c618643188e9304ce3ad257ac3bd02963234350850308ba016435186a505060c6c30c861d0642187c2ac86310eea3a4c75a8383041e1df63be82990ed21d223bac32b06623a1476743bda4f20e5c1f8814b191a1a8427f85050a06117404280590eea056c73d8af502a602fc74183bc95eb195c1b6865f0b1632246434775872e016414187748297052c139923a8eeb0fc435086a30c32187430f85591915052e646808500b239140ad83ff15ea389c11987770fde1bdc05f8189029649fc73f825384ea3a020a5ce4502b60ffc0428af51c4e016464682330eee1fbc37b80bf0296054c0c487750ff61ba40a386a10d461a941d58c8304a6024c01c809907623a5c510919d030508ce1ff836d0d42140c22e84ff00b22bec19583311d0a08cc74a83809d0b1a8c92b4e2784c609b41378e871d26023c07a8ccba45a032a57dc3ff0d42140c22e84ff00b20dec1c183990ac2332a57ace4502b60ffc64686a109fe1414281845d010a01641cb8af5077a2bec2b08e2704da49fc05f81891ced2bee02c8c8d0d42140c22e84ff0a0a0db4722815b072e2bd41de83ff0cae197c2c580850702321c3ba8153029e1fec05f871515f5389e1b686a30d4a08cc2b08091078a3a1c0198e26990f0ffc6438c8b8702469420e43bd87fe0db435186f30dee1fec3f7878d0eee105c1bd8381078e0cac1de823295eb0e5c1b68e4502b60ffc32b865f0b16323435084ff0a0a140c22e808500b20cc41bd87750eee1fec3f787150f1a1bdc20e841707622bd40a9814f017e2bee131826f245d2bd630f86a10d461a9464585ed19092bce5798af70be62bea578caf115e617a457a4e838dee1fbc3bb86f30ff61e341cb80590d420cc48ea837b0ac2117474484fd0c423a0a644c56119123a22642c6a5190e321273dc26904de3a2271cc06504e6032a715c6a11c7246747154c8386da197c32b86a10d461a94722858b1cf6467473f8e851cee16bc6414e7b9d9e3b642d78e969cf31a8473d919d1d69094e3508ea9233a39e41298e2a9d5338e41298ea49c8b1a843518e449d2f0db432f86570d461a949188e928e530a043944e5980ea157c0d047b58f6a396274ac399072e3b442898ece9d07141420e4e4584ee391271dc0590d423a3491e8e4b0a0603fc22e813a99973a542898e92991b197c32b86a30d4a2d6c2608edf1da6475c7658ea9191a38ec0c481531d0649fc75c92790012332c74b858b0ac22ac271dcedf0d421a9471d8e471d2d38ee13683ff010a01640db924b0ac248cc74f4c8d819e036c71d4c898d421a9c35186a50806188431f8c8d0be63222754c4c104aa3aa2919c20f1d7148c62c58c838ac2320a129c27104a5488e11a801102a934462f38d109d03488c93f8e80a45f1a84352831b24fe0c840cd8e76a447024435180f5234f469c1e2409b8072026a8d7c0d701b246bc73f521f841e1b1290dc55d0e613b4e26084c51da5474e107829923a6489a8eac3ef00b20cc48ea51dd80b247561cb837c9c6303640678e30a3a31e3420c51a38d46468a8d7d27f1d65468e04883c5004e1a8c04891a30781469e01380caa347108c0654ed78d4a023c351827d048e00cc1e24e3b9c76496c76b46fd8dfa02fa755c6cd07f63aaa76ec6a3245d3b6e02c813a93df193c4f78e749d8f1bcc05f4ec3a526398c0db8e9e9d7f4acc7694ead872e105a74fd24703f11f9e3ff87e70c953a7631e82b89d3315743a14e8b81ae083c13381388e5315d430e413980b204e43d5872903ee0044002926882730164372870b027113ae27581fa9ce3096472dc63d0569395e28580bf24e20682367c017017e1b3c3634e538f561cd24fbc6a30d4a3a6c04789f69ca3018c23a81428ee71fbc3b94e4d83760982724c7690ef9094e04586a30d4a094c1214e458c66186271fc6f5017d1b4e36981189a1f023c6874e338abe066a717c059019e025c0378e2d8aba1bb2545c065151538a690a8103030d389e13882469a1f1a8c3528d0e8ec3)))) (q (q (ReplayFast.packedGroup 6 0x3856071804500ed071634781c49c27023c8f54e118a2a4762707c0f3236102be04580ae8157022c055420180ca08021e1c0910785171e35185c684130194104420580ca0812101c0650405081e0328206848f023c123423f811e08fa120c08f0481090e04782429c1b023c8c94245811e0912360c6a10d81115633884548b971a8c2e5438980ce0e220a2c063028901fe030807e8153022c05440a78116029a056c08b0159050e031814288b719c422d44578ce2115a229c67108a5116633884588b931a8c2e445cd8d4617322e2c6a30b890b5e33982d69c1702348c24161811a05820b2c08d02c90e2e033838a8d8b0fc436244ef80d213ba704c33f2381381e02591b49c0b01948be4e0380d238826fec0691c3d37c60348e1c9b8301a470d4ccb80d23862646c0691c29322e0348e12991301a47084c8780d2383a642c0691c19320e0348e0a97af01a47034b5f80d238125abc0691c052d460348e08966705f43da4afb8506032a396c72d04612bd6266811a95e717743554aeb9c6601b2572cff908f23fba571cf0502e23bc255ac06324d52ace04280fd02d60552558c50f07423962541c539006929be1ef842a914b174c355470f8e1e066a1d3c0d9074d226e1f086aa8f6b039404580a9231a029a0a0c06302811cd639a816d02d63e8a39acfcf02e24082397c2310e5e1cd43fe87ab0e821bc4149809706421ed2387c0870e361c5c3e987fd0e661c3c911485f809246d242bc08701c61c64398819b046205a412492d88de7145c27d40bf817e0fcc28586f30ff61c543c681a1051a106a3d3c51908591e2e28a81ae871b019c1c64139841e04e2388cdfd0e211e16079842a8273036409c46d3841a1b4a386c26701b2083c37cc18f0def0b7409c46d384223d7a366c6cd00d2381c16e8e0c8d9b011434fd22d1be1193e3b4878a8c271ba42fbc7fb0e1917d6913822b24b117ae0468166890f00c400e836887b303b403b43bd809246aa147c05b00ba392a05fc0e107e602fa12ac0492335094e37c80be82cf03d40654081808a46d203cc223010101ae065801b00f101a635086a51c8e1a8c35281670122494c03586a10d4a01a493b8e6280d3492c0358e651cc2083c351816723ae39a41d58069017602cc05c864f00b2197c32b8b5b02b600242c5848725062a0c5a88ec5252a496c1cb8e6e82cf1a8c3528253011a059c01792c30d4a094c0468167003a00bc5ab924b00d6193c5ad815b001229bc12a83d91d8a01ec0f382d1051e16bc1258e36851f1a94046816701f249bc0b48b11249601a40598e41077a00ec369425580d201ac327889b0b5e2292129c6a10d4a49dc35086a504a901a6034825324f217aa129c0d701b60a3c12987848bd701a404886a30d4a494c034924b0d46475c03580590cbe195c7308e691cca083c133861302b600242c583ff0ac23b0c42f87a680d31a843528e4700d20a3c9258784851f036406b806b1b82397a034c6a10d4a01a4131831e80d31a8c35286f7011a059c01792c310ae492c035864f00b201a435086a516b6056c0048a6f07fe0fec14785f50bd617dc366820f156a08ac34f4857a47609ec42b808701123a8a42bc06b0c9e492c37b923b04f60a0c537815b10ae016405f86f30ff61b741de85af243e3a4237bd24b00d639947368e6115620fe41fd83ef1ce61bdc7374ab1841e01ac73680890d421a943d3825590aa0952557c059017e016437987fb0dba397403647218c421062309c6a323ae01ac02c86a11dae3a140188339242a399c7328e691cc24a4c731803d0726036410780710dba1fec3798721017e2d441f885591cde18c43094a6f9d663a6c2d78eba93ef03a40c349ef8a2a12323c2c0d701b246f471843bd8d4a02340b381031d3639041d38e8684ab01ac4f7414ba5021b72035c6a302960ef406680d901b6492c7188eb50116496c8d7878502b6002412a8e9b0b5e01ac57247858506332a035c06b19ed0ef60a5924b077a02f45ad815b24f200243c283ff051e0954755820f13ed27e602c91d28f6b05a40d64785a5723aea1ded24b02960ef45ad815b24f200243da8785042627de02c80690cbe195c35086a30d4a2abc5758ae50be608ac2d785e915c61a7c8eb858a8f0b492c5ad92790f6a00240ad83bd029602140a380590cbe195c35086a304aa3a1c1078aeb15ca17cc2f48ae30b160db43668b33251a02fc53786c88e5303cc06546f584920a4a1dec3bd2496052c3518eb516b63aec93c80091d121ca437a82551d3616bc1088ae48e5349e47448ebb0cbe195c35386a30d4a0db42b0858b1b7631cc39482250b5e08ac7598b3924b60982394ce9b04f627da1dec3bd07e20fd41f78b5b1db91bd63518b5e877b100c925814b0d4e2d6c31f815b001227e4394924b16b649e40ad8009077a1ed420186a70c7e02140a380590dea02fc0c8928f247a3ae237ac6a10d4a1bd43fe8785156249dc74d4ab18d46475c759814b010a16bc1db8dc3082233da538c5630fce1f02394c4032496052c32f86570d421a9c351836d0e5218fc93c815b0b162acc5588e890ac229c46dd4ab38c422ac2394c3972496052c394828317ae2b1410982111d111ca635086a30e512ac635086a31b96370c2f98dbc93f318841098ae68f6b39ec0ad44eb89d602fa3bec26b244d1dde07a87068eeb) (ReplayFast.packedGroup 6 0x1241f086ab0cde395474d81408de303641d3806d007a40ea024c1b704ca07dc16c886d0d0e0f1c72c80d900ba021c37880490dba1b7c37286e724c61d1c3c98e65200e03f401d81190d86046c170852b086a0a643f386210f82158c26983f11d59012606c8069074e01d472190070742012482546f18de239960a08e9b0bba15541f2490381b206dc1328e8b04620c84398855d01ca240c0d6817d00d20e9c72186aa9c831afc18d454f85061b0214ac505036501260a08145021a042c74d847b0bba19ac2a783e4802f29bc00b80cd01a60a5477880491d6e39fa14ac017019a0a5493d8f3a852b038406692bd1996385c7bf804f052a092444d80aa852b29bc95e80cd036e09941188b0f0e82385c6658e4106420a54355825f1d5529e655a8e6493cb0f8405546f19cb2422a1bcc0cd2351005e53781b704ca279400b8fcf049608c472986f106f21cd672c8ab520c50de67e7873514f2408200bc1b700ba0994043885f1de2092c3ea82310ab21cc472992a50de23abc55a8f19031e03fc09d86fb08ba0de47ba838d06560cdc00b80411ed53abe7788ae314f23c12754c7270eb20bd273fce591f6529e601f809693cb29bc4f2804d1cfe29e479d4e7f836e021c07286db02fa092439683210359399672c8f1893cb279479d8e6504be39f473f86aa9d4f396483149e594de02047538e17199603944f286aa9d4f3c1407e8ea904923a9c755c04f01ca029c0558e17199606a435583e10ba63dfc4e7841513053aa670b8ccb01ca06dc132808704621cb439887010daa07dc1708ea902d204640218e4b1ed53aa60278e1719961ed2753ce17199603947204ea58d7e3a7e141831c9d3700bc08582d703dd396616e877d0e123862537ca6f0e4a3962746c55506d139e63818e189cef03fc0c486e90dde17dc38d815503360bf471bc321062d29be71b90c901ba39e47a38e7700b203740c48265010e0c8c0278e89204e3a2c1248e8d007a43d45378169014e03a48808e8300ea3a5e36e86e30dca1ec438d87471d2b0684206829894df0c8c06e826503361c6438e87470532187c5378e938aba01d2537c04f1d0629ba746c05901ba0994043806d15d61b7437186e502d21ec438d8747014e068414c80e9081a4402745c265010e0a4c3968743000a3972744c18902d600ec5754e8781d23a161ef80aa9d070e841cb910321f63a062288555066e0da2537d10101d229ba73dc231243601b273cce372192037453d8e779fae05b41918803849609940438803000a1cb2739c5d504c137d604b8df5046139960c08b449c6f38dc7328e59041639be075807e9ccb3f5c069824b1cca409c0b8803f012e1bb42ae885f00da3d1a732cfd7256a3d1c069824b04ca39941908e6f018a03cc88087ef8fde2ad483347ef831e1fbc1f983f5220a441c35f831c9cdf00e40d681691ccf025c72e86ec9ccb00e4069824b04ca0a4c72fc7431cbb15740364e5984263d1a727d0f51c97391c355433b867a0cec3354e47809e097c722c3e3015539063558903809e097c4f280ab0ba6240c146896c93cb013c12f80ab0bb2174c4f24e3b80da499c70c4e3794f63d1c1098a7b1e8e3a447478e3b1c6d38f612f86aa9c7700ec06c806d0dca1d1c36f926301fa013c0728e911d1e09943da816902320b4471d906702820514017810b061a38f471981b29c7b013c7488e8f06420a4c35582490aa607ba71dc03b01b201b436f926301fa046c36e85f7031e13340ab4e379636409a719c31706320a0c718c69309f21b02717c4cf02ad38ae07984289c4f154c3554e21899e026257acaf502ad2cce44d842a963701345994ab181b2083c75083a700da40c401b8b32955f019455740bf81c202fa2fac05d0be927e602c8ab08e5b0994396480381064aaa3ffc05d1d3d13ae02e84ea8ffb011c8d447fb84ce27e23fbc05f25291fbe04192b68fdb0cfc8e447eb810638ba10ec06704391fa603381668fcb062c76d47e183163a2a3ebc3f123b9026e041809a8fab09ac58d47d3818a4872038c05900e101b602c806c80e70164039406f80b201ba03ac05900e90556042815483ef01740fb4231810e08c20abc08502ad0576042815c86fb017c1be40978106025a1dac08907690dee02f837a8707017c1c1438180be0e020acc08502b107f602e81fc83f301740fc41fb80ba07ea09fc05b027d04ee02d813a827b016c09e43b381120eca1dbc089076d02660418098813b020c04e4235810e08d21dcc08907711f3e3fb87e88f871fdc3e1479d8fee1e723dbc7f70f6d1ce63ff87388d971fbc36547578fde1d5a380c7ef0e011ec63fd8ec68d871fec36147838ff61f3a3b8c7fb0f051dbe3b8876e8ecf1dc43b347518ee21d4239ec7710e791ebe3d887ae8f3f1ec43cf47978f621e5a3c0c7b10f011f363f087cc8f8b1f843e247b98fc21ee2368c8030da11f1e40187c68f7f200c3df47698ed21f5a3d6c7690f591e863b487a08f271da43c947ab8f561f523adc7ab0eb51ea63e987a88eb31f4c3ac471b8fa61c6a363c7fd0d8d192e3f6864a8f471fac32546d18fca192a26fc7a309bd005e36880168d971b2c00b46c78d8e005a361c6c3002d2bae06b805915d5387e02c818901b2083c01d816b15d5387613d86031c370c44123477d80ba1df270cc0ff00b638f2559c1891565)) (q (ReplayFast.packedGroup 6 0x3d4c01c81710232025c168824903ce07bc2cd85530aaa383c295911722460e744c1440d841a3d4c13386f920de10342f7c01d0281103602e8267010a08347a9803900da1b743d88ed50df241bc1d381fb0ab210340a18031071a44741f883fd22461bcc893440d8ab2018c7a9840d224e0fcc20083fd224644a488e919f050611e488b9125073e2094394440d8ab2120488e83f107fe448c894863123490e9e7a9803900da1b943a386df24c6050455a80f9206205c41d3811881c7005c53790a910be099c1068f530df241bc031808b01ca013c0718191224e2bec8948ea31d422ac458d87b50dba1b7c372903102d23b54931874701fa00ec08c83a703f615642b0816f2239102629785ca874f0b4417082e50dea3ab2071cea31d422ac458d87b50dba1b7c81881690bee498c07e803b15e902fe04b81190e021bb2040c2dd1c321c240fd401794de06dc1338081049608c439886d50aba034c0498087002e0834396877d06420c8c16e909d20b62ad48098711007e3cb46fa81692375005e53781b704ce020412582310e661c6c0698017031205b4191819a810329bc05f8fc30102038c0c5905b14f63cb455a80e3031a42ec10681b701ba021c191872d0492099c80983a70dba1b944378747046a0a6417e8409018a03a418f90b70d7e188485e4409809e065475740e381ba0834191804f036e021c39682491cda038c796840920263a5c06280e9216e1bc44fc806d00ea42e401e839721623a04859440981ba099c02e803b074e2bac36e86e30dca05a43d8871b0e8e029c0d0829901d2103485b40e3841a06dc06e808706461cb4124808b04ce017403080e3168a215c0b486d524ea066c436871d0e8e0a6406585ef050642f2040c0bf1f8639ac736909d163602fc7e1909d14de08340408f2d009e03940db826720260e9c36e8ed510de1df411882dd0492416c0558e651cd639b444d416f89020e2a05fca6f002e02fc0c4816f041a0374191819504ce017493a819b0e321c7438a86d50e8e21b414c85ef1ffa0a0c1948eb4817f005c5378a7b199646ac107818901ba06dc04382670812013474a83230e5a092474b80c501d23adc76d86f1017e01b403a803d072e3af4080903b0286394423c9162a077454c8b99161066e440a75ed07f210a3a048464eb7956a422a74bc323009a083c06e826700ba029c055816924ea066c57587190e3a00f42ae86d50e8e01d4436829906e215642058e9707be0f8475e86aa9d2f45448cf915e8abf157c0ce4e95841e3962378c0dd010e099c02e8e948813083c0c480dd036e021c133805d0646396470f872d200e0924031804f1d6e03a482489f9209602fc8268e970de102fe0db80dd010e1cb4133805d017e142c20481a09d6f0c8c04580a7015605a493a8aeb1d6e00f41ef903aa35708340c48e591e32018c8d5816b156a3c12754cea90ef946ae191820d01160374133805d24ea066c38c871d0daa1d1c43682990ab217bc30f8f8505063aec06586bf01d23e0c1f98f7ea34b1afc75d51a3a54a467616e8e18a327187c2d2518587a202626fac24b1be945f61b485dd07d129be8518a6f21c1440e24091c0a09f03a413581b700ba00dc01e912d07be02ac12482310faa1cc458785590aba38fc8cf807506e244ca76ec03b01ae0624042826b1d1201b419086dd1dba031475a4b3381ca2cca76fc6370d553b1e76383f100ce44ca76ec0db04d6017403686dd1d6a1ec40648ec69d2b1b7437186e50f623ad438d874706423a5276dc9f907420c8476980749db30c84769ceb50db91bc606680750de20e5c8208ed1866e11c48e046e180660d9a204c0cd00ba099404387150dc210243d84ecf874201d2765d1c303d53b2633686aa9d8f0fd4761c0cb05064502760c7b123a13afe3b3864a9d770a0c30d4eb98242073401a4eb7a0920fd457d904e8dc30314132871d0e2a1d1c3708eb49cf7153c18b452b8b9614bc29d81ee802f29bc106801689e70cdc1c64049849202aa00bca6f036e099400b80d9009213cc7e7824b007239ea279c049002e29bc29580c501e603640db826509e62b9436e886f0462092c39a4ae580da01d401c8e7f1fee04041d0839715ca050a279c2650e221b742798eb5836e21bc74dc2350f4b0bf418b471181b20e9c03680391f4514ae024801714de14ac0db87110e6b2ad473f43758ab20cac1ba83f31fde3fec397c481071914ae00b80490a551c4606c8265010e092c01c872e8a5729bc2798185035913ce06c81b704ca021c190872d0492092c7d18e7f074e050436e801d02163a6c76a82d703ee3ab417285530a9a172c48f41498d7e0c7a024c04914de1cd40a444358d7e140a1bbc1550e2208d20a4c049002e013c06c8a6f036e01741328087204203f41d3803b0dba1b7c3728ed510de1e9436192630e8e07dc4368231046a14ac343824905fa0bfc0a4811b023210d417087e705321f0475780c501d20c7c86c86ad0c4243742b184cd09a61afc1f8837709e6436a757c181014d3ab60a0802f03de079c2ce85530a9a172c4f3414985fa05a40a480a70f620314074831f1d5743641fa83f321ba1afc86d4049802e01245374e8ba38607ba481c55d00e1012607280691206092436d804924aa1b941d386f11c86392a024c04f01ca240c12480a702d202ac36d8e5900d2) (q (ReplayFast.packedGroup 6 0x52613a870501da039c07880f51de23cec7bf816d0e1e3c640c4826b02920c8475a84050e2a0fd41f883f3033a3e147ba8f830a0a120435f850082930624135808700ba1bc40cd82fd0e2a1ec41fa83f31f0a05247c1470f831209d413581b701fe0ddc17e831703121c3a382c06b0e0a3c6403189f890870c9c13a88430d56096c2e782b68e0b09d413581b7010e01740c7919d1cb21c148e5820b161e094c1188249056a18cc31e8f8507ea3dfa387c3210e1e066a035c06104ea01aa537d19d200d27e613a80cb0fdf00a40a047eb8b9e1e9630185c88e1f468c38c46e984ea032a2fbc189031e418a203c01b2351101613581b7010e017437d8e531d350a563d28376845309dc31982b482b3005c85190e10d5e3d1c3878fd70072033c13a89f9052a43240c48405080e09b488386e901ea44043f7806f0fd61b7436f82290bee1bac71081588fdf0e741cb90f521f61ed619b86ef8ae60e22374c26d220e0624067803915621b7c37186eb0e36026426a819c880f005c85190e10d5e3d1c3878fd7052a4324202818913f209d4067803900b2021437780f522021ba403786dd0dbe1b8c3d886eb0e360264203819c8dd3033c01c80590f6a0e741cb902721ea43ec07e80570aaa0cdc57a83670dd20f1c04c46efa1c2005c85186af1e8e1c3c7eb89f9019e0a5486481890072016404286ef0dba1b7c37187b10dd61c6c04c819d078e1414203842922011bbe202818913f209d4067803900b202140368ab10416441c1588249012e1ba437787b10e3610041ff819d220a43ec28291cf1cee419a202c18913f209d4067803900b202141908aeb0336082c38c87170e3615743758ecd00de025c04c8249080a094c1368229220e2acc3199027056a1ed407a9100880b0f1c20291010bdf03d431e842a852b005c85190e10d5e3d1c3878fd713f209d4067803901e20c9c2f787ef017a09b48838ab10dbe1b9c3758793012e092415b861f0c6a44043da829508391fbe00b86af0e1e3f5c2f7832701e2428c7a389f904ea033c01c8e911d1e29bc36f86eb012e092415882b704161fbc44d91008fdf1fbc8514ab180da082c31982b88bdf428c7a3902701fa27e4067803915621b7c37592630bdd2bd62fb80850f6205541fa83f305fa441c72091049563033c1938275007203c4537ce911d1e01b410587a293f305a40b690c901e21cca44dc63b0d551ed6029839d1d0643d23d1c2b104b61aaa387ce911d1e005c07387a3041609d4027870e8f47005c073808b0d5e3d1c8518e911d1e1e8c86487b504ea226c01e8e4e9137035c0c48aeb00da0c8436e85f710ae419c07f87a502a9215e03180ca8f6b039c0b4816b204e0134053825d1d223a3c35547a3802e3a447478333864e09d4073804f04b20cca399c32703591cb612e86aa8e23082c6cf416784ea059a387c259056a038c05546f58c36186429985ca8de3062438746af877a005a1a7c45d02850cce05582b701c717643554017802e42b4042911121d209ac02e87251ebe1b4c72c9075066643340c480d701c63f9401c816d00da2bac36e86df0dc60c843d886eb0e363ad404c819d018a0f1c2828407085244ea071c08b01c603a489d8edd156a40ca071c08b01ae0624031808504d601741a7913301c61ec436e806d00ea413c1cb913a869f022c06b8189010a09ac02e834f2276413c376806d22821b7437887b0869f035c0c4808504d6017476e8ec720661ec408086dd00ea0e840a1847922790cd608081428667444472c9075036e0214135805d069e033405b80db019e44ec7f2808b0dda450437a91330ac21f5443682490e461cac36d8b0f0ed240cc11a85fb0bfe03f401d82ff0c3e1b1c7078335066644fc31486af0db21e8a37ac08b0dda4504888826b1d623acc37a855910da1cac3b485fb0c3e2cca37ad19f07120e2c8968343068211e42e6913d073e2ad48198457089233821a7c1b7010a017437a8fe5007201b436e86df0dd6498c55a903301fa05c4361811b01320cac22283c7069e44b402b83648deb018c0db826b00ba022c07286f50ab21c4489f8afb02de45042b091328e230394045808503221c442008ec28e2338fc3d88b0f0dba08c4036824900761b6c81946f584d61f54436824924aa1b6c37290330de700ec03646f184d602ec200904f227e01b40b786dd0ab23b5443646ed80c62bea1d3c5590711038e1ff8ec280930cec1b4401794de005c10690a901c6432c0c48323074e3d4c0248fe1081b00e40b68aea809301741338085041a03740c483230df241bc70f9031081a448c0278048881b04044fc91251ca2449c1f98e5680930374074840d02d2066c575871d007a1d1c88b829307be0122206c0e9014e02a412483df0526445c3a1803d1cb90e9e20690a921960374133820d06460e9c8ce906f031205b40cd87190e021c5c37590a9219605b406e814101f20404818803f0bdf026426c811a881b29ec7f043a78312037438587030e8e1c54149819b049205a40b68b451fc1038e00b80e301c2036489182551ea5038e53780172152217c0718fe1081a02ec0c883a7224d14ae19b91c0874f08347a982670df241bc2f7820d1ea600e403686df24c61bac36e8ed52502099c37c906f074e07dc0da8015002214ac81881010286394422e8481224a44741cc837a8a57) (ReplayFast.packedGroup 6 0xf5c3554ebd81e2032a75bc27104a23ad60dd823e829b09d40a64ea180c63a82759c4ab0e1f10e43874eb18a4e151a757c3cb07923e7a756c6251d571b643fc4ea7a06640dc2d7902c8a7714ec1bd4ea38b9a174c1df4ea180ce122274ec0f301ca3e9274dc4c707653a5e1d0839d21053a5602981349d23161c1044e8f8b5e0ed20aac18f01fe0552744c275062d3a16047827b01953a0e8eb91db1d03174c2e34e7f821e484a73ecf210b5e3c621bfc05b06fd39de02b80349ce3188414c4e6b8212050a732c4710715396e185827b062d39661858e129caf097415dc0e701550ace15d80c50565395605281869ca70ca40b385209ca314942a14e4f8f7e1eca36bc5250dad04de0818164826704dc00e81329c8b17a43594e4384f60c72720c5cf0d5538fe19f83889c6f114c71ac65b23fd38862a0836b8f6e1f2a1b1c36300420daa70fc0e90155385e34791fe9beb0b141864def8d461aaa5a2c2c505ad2cce1af8458963710e422a4af58ce61aaa579c52f0b891c16339870495d70ab41944ae58cde2bca154c12908b10a7614e82a895c72a0c28f4ab38c12032c54184250a3d2ac630480ca9507069c0654a798d422292537c2a7065127e611c85c693cb19bc355486f854e18fa421c1bb04811cd63fa87ca8e671094065472d8a4e16d2387c12b08a91c162ea86aa8de309ec185831e8ddb01743bd92c924aa4b3400681f88d8f022c07280ca8d87014405445f1878217c492b46af81b6033c06c8fe682970df40a580708c6b11f470581a709f517de339866f03d9160e29985c48afb00f41c9837d0a77052c037440d881a44dc1cf912a881b0e4c1cc9130881309dc31a861687bf17841f54379818a3aec299861886ef087c72d4343821e0b140b24333820605dc0b2429583d207ac16382d6833b1744204416f80a239120acc64d0d55054629d8a82823315f42c1866a816b14f433540b18902050a03cc4f90a3501161a183410cd5005e00b8119019a01143578f5301ae036c06790cb22463f847518ea104ea0c9c31e872d056d01a675f8300808b046405a80cd02b2005c022806901ae036c06780791cd6427485b8fc30162404c026816e81630844045803b04ea0c9c3f48eb521661b740398393073242c485c863d07be146421340798232011406780d7016602d40668159002e01e47e780b104221cd20a4c2110ef902c67d180fd064e09d40db81490e6501e608c804501b6035c03480cd002e01e402681511cfa05bc86c4079823201140ac8017042209d404580db01ae06dc05880b5019a017403c902121b203f401d8ea70dda1fa486e90d50ac221b43ea872304921b1c19690d100a23a1203cc275036e02cc05a80cd064e01e407e81ad029305a414a407980d2390c1994045802e067408c8159002e09d4022814906ee3bc406a80d11efe3cec1938079008a29e41bbc04706f10dd621c8452829301140a48e171996013406681511e76037c7bf816f8d5609744f2415182fa1cca022c275036e02cc05a8045077a3c145718ef101fa03441bb8f3b05fa0536193831680f3082c0b7404584ea0334045804500f23cec06f8f7f029a396478c806302cd05361058e7080f3385c6658332808b011406680788293033402691a88233056400b811921520524108814d206205447f0803900da1b74381919d156a41ba0a8c21104ea42a47518ea10116039c0a8806d007a392c88b41518dba1c0c8ce885720dd053610890a901fa00ec03686df0dd6498c0a6811b02a23f8426c809882a342a4108803b00da1b74381919d20de09d404580e710ad05360b48171045e3f820a4c119002e0ef47a9411982b2005c0a48119029a3f0c108815082df03d474e4151807209d413581b700da1b7476a886f0efa21b411a855905fa0b7482d8eb5063e0c84193909d02a2063485d86bf217a15840b790b282a300e40ba8aea829b084407381191cd601a40a686dd00da00f472590b0829b039c04582751daa1df416e885720b5046610881190322062413a826b036e021c02e814d06ea17dc7e790db007201b436e8ed510de21b411a855905fa054418f86c30d7e0cac86e85610e5e43521bac6f1029b04640c7827500d2022c073814d10ae3954199414d81ce022c13a88570bed0466108811904ea09ac043805d0e0a210c07a870f029a00e401d8fcf1fee3e8c76d81011ff239445728ffb0dba0dc61f987b0829b06dc1358371046a0bf4043805d00da1b743718ed50f623ad438d886d06420c7c755840d03363fdc0a683750d851c3e1358e7f0e1e00e42068ed900d9210e0db826b06e208c413a88430fde215a421c26b049239fc387840d0642087c158470582321bc613a806904d603c41938eb50dba01b401c8e7f1c6a210c42b41198de2084413a808b01ce09ac38286dd10ae06dc4378231049208d417e86e30e361c0c38789f9023229ba4fcc27501ce013405381691c6e066a387c6f920c51c1610880e704ea01a40368037043e096405582b50bb21aac339866f03d11bc613a826b064e3b4c193827500d21bc4036803b066608bc0be8e428de3082c6f7437184d6021c02e8731161e157436a8e3f00da01d4436803d00720dc42ac8fe9233e3fba08cc0fd1d1200ec0b5806d0dba1b7c76a92630efa0b8408c44058ba6172a0a4c159002e05240cec3bd1e59))))) (q (q (q (ReplayFast.packedGroup 6 0x383613c8e0ca23f015c1b35119a23e44641c98f54a46b013c0f752338b2a0e22918c36708a548be2b0814aa44f15842c5883ea4470a14194521f896247fa90ec4b11c6d486e1398206846708cc000800f0a753a8e75185c6951703640a547f7865a00f410882dd00e61b749408ed506fa02f40fd4215842a2a2a0a5c14b0fed47ae35f84fea10b06dc84251dd9a1a1334688c4d9131d34364ce84d1116d342e6858d111a19342e2f685e91a154766186825123c5474e4ae82ef121d47461ab8355157d399e01c8e66a39f15248dec84b0c4946ee4249189108d06ee10f82510aaa06ec0f551b58cd60cec8d8c537006946be4a0892505ca27b28d5c30d063d399e0678e66a3470444909518581ae01b28bec5d30a720eec2e246518cb2194432f86650432070c1398202a2e70144053404b809646a285dc56121751c2606485d90e11458e1c78f88a2c303243158618a2bf144c27d5151831603741bf5141888619aa89fc19308ca04ea309c03f02e2046a021c0430c253cf625d84b91e7310e422c4f379e6e3cf41c78f38a277099c89d513d871e3c6a89dc26b1e9d157e2af806ca26708ac8bf512d8bda158a894c5ed1d7d449e06c820f04ce1ec41bf86dd000601b2892c1b70ffd21b6135886ca2470e447ae511d8bb61aaa86cc023003219cc3388134a1a73dfc1e68ef286cb009c00c83690bba0d92867d0cf072e434a84dc6650cb212327e6c5250a813f0634a90d89d1b009c00c8e8c8c93192484d81711f9919260b9816b1f81190e324864308cd2cce21c8b32a22f19dc35851118bc202941f64efd804e00642ec85d706cd3b4e0c78ed29dcf3b9c77e8ee102da3bea773d1111dce05c4791511182e605ac77251078aa20d9a3cdd18f0f35441683e82dd21e5052e00a8005029544062189206a1f719b48e650f180ce43c487ac397073a40e2878c06700c23c06781838f1e01437641b84151089436e86e868f21b515f6196857ca1c31a3c86c50dd906e436c41190d9094220aa86dc8371046126c41750d980ce018c21c848c8e13174c30b413f83fa1c2409f477981861de286ac837099620ca868c019004a17742f081eea19b20f44118373105d432e40a882105ce2072864c5dd15e942f640e881505c620623bccedf08590dee3718779072e0dec003806ea163099c3ff47f78fee07e2309c0d5032205c426391850c2642c285dc26f03f1240e4818790a173012c03e47738ee61e1a85bc57b1db942ce19c83bea16303f40b88156a15b070c10050a9898e0572851c05b03261bea84ec43f211b0d1c335508584d607f2841c673231941360d5904ca0df060c0c381032425419e2de9063868e0f0a81dc4ab1ffa2ad481d50558cf619f4611504d8842147a818c91b117e40b608b89a09fdf2044415811710313f3e03282030056032a7d6c8ef012a22b2710c6a50d55181e30388a18d221b0244fc3551d6122662d8924f0d61224635086a302b618561418614910719dc34d48818306060402680aa90fb17a42938e210b6121a629387b30f8e16c2432c5e70a5216c242cc289049d20a602880ae8b470f142d18829078a19b47f788538bbe1aaa414d0130b49168e1e290130b46078c42c887d10522192426c54310971edc3ee482985c621d21e2c3c51052220c7f4884d09a22202414c4cb1101204e2d790f0878b207c1e28fe910a6204c425882923fd212e42584b109b621a2414c0c720a9204e7f48813209a3fa43f780c71122053c414905523fd20a6046808b1f5a0254014801b096204c47e7851910522256048808b005a006c8be83e69123031c18f868b23fe12c44484853878a40c444f8fe909a2214a1e2d031078a20c645084cb113d0f161e28831205a22542668898a05b0f14418902c9ff743dc16e90809f9f02340458fad1f9e0b747fd900290630714418505f8c2e413e360831e8a97152c7da83c91f5d152e1e583cd21010f161e2845d20b61a2c8ff84fb0d82152c22e84b48a9719b47f78091011600a4015808d030a1aac827844f08a204ac31583e7059e19ac2db854b0bc5416e063831ea0ab1a2c18f43c588ba13ec40f87ef209a0f1441a84e310710f160469055078a20d282ad05f05ba429a827c0c10c6210b27dccfb905ba3f72826c0c7005608042cb8208a06f12d48ff5033895e385a818d031206640dc409503b887213e4349848aa06f134441a50278122023c0ce808b005a006c2e990268f4b173c3d24fad9f5a0b747dd50339fd220e2818c4d7103e40b4409808b011a061409582e5103540b6269882c9ff317647fc502786d20faa810c7b90e9d404e045808f054e21c27f4c08b011a3fa27fec4ab16353fee0b990549ff30244045841f07d13fde29385429fdf031c91c4fe98352060a7f3c52704560ec42da4fe5807201b27ebc56b0cd53f3e045808d212e40340b98fba90e3176c130485b84560c142d987658f9a1d923d2c091011e1e9242cc85910e20bc442d485985ca0bac42c4f85877a0ca2448c4db112138b621683e8813700e40378e2d01353e0e0458f53811a060a79dc17302d63f12796c7cf100d3c6613c81c104052b7e2eb86aa95a301440554ac195be2b441a98ac0838f071c0e4866a9dbb06e41044edb8a2a140276cc3fb066215841c14ed381fe0dfa763c08907f21ec2761c30b02c93afe33f86b287af) (ReplayFast.packedGroup 6 0x274c4c384a1135142a699490a89c5b022c04880c11c594e0620a890e9b37132c6af44959b36125424e89a89b374e049be8d9aa70335346b6937f893e33729bec499094a33aa9bdc08d00564cc26cdcd05092e366a9bcc42d07d94dde33b867d0cf2313a9bac5290bce16ca5b4c67d0cf62da25f3cbe726e70b145dfc12b05ad2df65be8bbf09c62ec25f3d33917ce4cd25bec4e709ca2ea254bca9716f94dc672b8328a6df12e4229536d89aa132c5c8449d893a129c4bc536b88724aea9b4c0c103663e0a9b3c2cb006a057e0af9330a6cb25f424f89ae85970b2c1668034a6c702340458184a6c324a417188d297b719f433d8bdaa6bf06cc0c15329a6524d66190932b05c224fa994d32b12e1347e20a918097cf347c9ac831126724ca41708be6a6bb06040c280e503652f9e26a84cb18012aa655482ed17cd4d6e92b83eaa6af4d5c49a5359a672347c188934926af0b844b35353a6a626f256fc66f15bd4d56172893aa22f17a488b4d1f9a3e4ce49994dad851a32aa695c4e71955347e68f8d2a9a67175c7644d2ba67234aa68fc9bd1a3e4d441af86a51b5a34c62a88ec89a3f34c49a889e5267234cc2f484cf1b5a4d3c68f84ed0d0210dc358880718060afc3e785290b1e34ba699c4cf1a654d4e2678990a6a30b9449a4d319b524ce4698534f887212b4229534d8bda188a9a5c2e118154d2661484cf18054d1e2f486810d651dae2f485b10c821aca39dc28d0e761dac1278093030e06541925343a68a4d0a99cc66f26714d1626984cb1ab94d0e9838d68a36b1a9401a82cb23694d061b98e70a67f105433f85ed09ce47a299ec339078534c62678d30a6774c3c65b53398bba388299bc1410921297e26b8a5e9b5b36b426784cb1a6936b66d684d51a51191e32382d29b6f36dc2658dd296df2dbc65d4a6ba66e36b42688a6aa66f132c26b8a62a66b2e4c999c4cb178713544c74b939726133c5d94bb79786132c5db4bc9977e132c5e45331861a09ec120532f976a132c5e0532d926634de26589349a5734dc26584d51a554cae17782e5125134de69b84cf1b5d32669948c99099e32c2994c4cb09aa325a993c4a70a864c968c8869a945728ac2658a2ca64719c4990c5d91c411d363a687b705a64c6c2a3531f85ca24b298ec6950cd54c6e1a5811508b1292698d8a4909aa29aa98dc4dd09ae34d2525ca4b1a6e13745364a4b89aa135c5254d3f9baa135469f52db80ae014c22c524f9ab6133c68c4ebf8be64b6c9278ebea633302c2658c0ca62f2c8c2658b24a62b2ffc2678c0a949f10dc590486f8bb621ba526ca4d099613445274a4d9aae135c5264c95899e3252989c4cf1a394c466b084cb1ad92e3e5cc84cf171d4c3e1708c2e9b8b13346e2530d8bb23b22985c5db1c4127962eb89e494b3136c52c5309899a13646914a5f8996297a983c4cd09a636a252cc4cd09a62962982c80526054c062669300a60717cc33f86b0a60313645c852ff89a613346d652fd89b234a2690c4cd09b2134c69052fb899a134c6d752f9883e0f0297bc0e5014d4bd6347866a9f7302547dc52f385d22c4a978c4d914914bbe2698a12a5db14a42f99260a5d7129c5c052e989a629aa973c2ad0c7d4b9618780caa5c7107c28f52e1a3ee0ca296fc41f0a354b7634586c09827304c1708ca4944b1364512508d868a423296dc5290be616c296cc66d1c41290e15f82d29483290c96c8a4109aa293a96cc4d709ba3452521c4d909a6136c52152d7809e02a296aca5709ba3472969cc9509ba289a960d2c119514a969529282a5a3408416952cf868e14f2965c4030a352a3e1758a8ea58f0cfc1e152c38be63afa960c2e1182d2dbe1708c32952f2a5c1738b6ea57f0a0c31f52bd8c621b0295dc6a10d2619aa95cc68d0b15489e33891cc90cb489c43252b78d36220c33d867d184d0aa61b082a8a56b1f2c3db8eb0a56706a483752b18062008409a52af804207b2955c02f24254aa69098184a54b0bbc950c2e517b14a7e1728bdca53710fc01a52998f8e1f6294ac6830d654a0e5bb82e916cd2dee9418b7aa5270ba45b55291868e495a4f2c6a513c9202e40586b0a51f100c311528d8d22162a944c5ed23114a1e079842ca5070ba45b6527da13a495a93dc7db0c4549e620a8622a2df13b48b752778cfe17b43585275a4ea35fa8b7c37322dd49d62f68d789bb317a42f98dd89af717a42f98d7aa4e313942738d4aa4d7045c4645269806a0b34933c4410cd50dae293836b113d365e2768d9690f7015c1b445b585c221ea1b5c36b0b6935f62f38d7ca4c30dcc2b1525d8f9e1f2c2da525ba382162a92cc49323fd494e2f491888f9b1f3440486b2a4870b9461b4ddf9bbe0b9461d523d8ece0c1291cc96306e625aa913c735241533b617282f1119d125625084a3092a33b2896c4a1092a25e2854c9231daf243417489089d7309f430c4e918942128c5c6455f81ae157a73ac1db1d711be610886f88fef0e4c3fb4e718cfe44b21bdc0db06f51bde10886f69cdb0384738480381a6200a09cc26702711fee06c87fa8c2703f43094e69832242a2731c2751d790dde07a83768377015c0dd4e6185023a4210ec0ed04391f4e07387d29a1f021435180891cda475c73480871cc6343c7308ed71cea197c32b922695e7174457946518ade1942870c4ad21c1)) (q (ReplayFast.packedGroup 6 0x1ade34186891b3914365f3850d0d6e272a598c4cd1b491ade28689cf0d6e14340e28b30972736ac2668d6a96632cc44de46b78a1a4d4c28689af0a1a1adc352930d062227544de868109da4c3c2f489d0966313344cf476fa5f635ba35bc50d1a562e4c2868c990d4a4c34656876f13aa1adc598868109da362e9e686b48d6f274414685e90c4e1adc662c4ed135d330e69a862482bf00bc0af4cad998a32c46568cc3166b1a0427693be8edf2cd46d58daf1b160a342f486278a4e2014404918f0e721f2436c8eb1049e16c43b786269e5b1a0421b84ed1e59362e6c58dab268e36ba695c2c5177e344c1628bbf0a1a34ac870cb35099a2c92695c50d193234ac352930d09fa0c741418275137a13346a68d6f1ad613b48a34d2b9962133464f4c998a1a34ac8704b9399322e4c17093489bb71b443d98ff69a5734ac1848bbf206d34ae2868d2b1bb643869ab89189bb704ac9ae4dd98122469a695c6a50cda1aac34593a5059a0b145f3935d274634ac09a80e501e6008402a84fb24ae4b741f3862b0bc534ae0d993a2979337646ed8de4962717a43e6450d8a1a07149e7450d97ce34ac26589c30a1a4d8426590e1135a1a94589930d26652c4e27384cb179230c49e68b129793139c29384cb1792201c58989c497930afc5e49271885e1d32870d36109a61a94689931924e24c3434193bf1b352f2615f86890f9d148e2698d828a1b148c3528bc90a1a2df4870930d26d943862658bb917762c4c2f488090db249e45c2450d8a1a0b149cd82d702f605dc0958329050a132c9e490e11a254f262698d5c9793148c5e4852327913cb615f8f2ca78f1e043dd527da4fa0f9a796cf2d27154efe2f4930fa79a1ac2870c6a5261a271429385e9261e1adc69a88050c4e463c3e4840321c14c3e2699270a1c33ac42d8834b07560f9a286c4cb0a1a2f0a685d2011a2514369df86a5261a143426589c48a1b132c47d93c727a214349b484d3261e1a3c291866d133a10e4256934f1636048c870812906960d6c8da93cb1a154f462869201279f132c269899ca78f4d8428684cb196e17a49e3934f19220d2c93c93cb90963ac29e3c4d31939143628693bf97ce34ae26589be96272a146c885e90d6d1dbe049834b07562c4a286c50d099623ea286d3610d4a4c3469584cb138a132c4d693c1051a132c34093bf261e17a43588809101a1b643b786270a1a0c929dfc2c5277e2efc9a253bf851a17a469a86b10c4e2034286876f278d364e27284e71b2534ae352930d1a564efc2658cb727964f36402918f1fed4f2e6558cb70d0217a435853618a464d829e4c2c509a6132c5df8d62a78f0a3419253c589a64c629e1c4cb09a62c8a9e0c4e509ce26b29dfc4cb197134ae2728d2aa28f17a41469146a6c3132c4e447cd8f9a4ef2176d36105c20bb446753bd8a4e16ca9ddc4d319bd4ee670f8182a76b1cf43de45238622148a6cdc4d31b354c5e2699316a757134c2658cdaa3170aa41ad82ca8a47148c8c084cb2765460626589648a47148c748c4cb122d148e9b985229947212c31445238a46213626993b48a473a4404693330cda38842ec868b17ce1a941628315109a462c16b91ff0e4a05dc0bd821f0b2e12d465192dd08d6435433580cb0a4603dc20184d31b3646042a19317899635628c0d18f0fb6460498b518b89a64ccc3368e210bb2269c999866d1c4217645f385a51d220234345918b25ba47fc86a82c50cda1a9425a846b05ae19ac8e181270a6a4d9a8c5d3330cda38842ec8be70d4a26942d282c51d221a2c2f293ab0ad619ac8ff866d096a4aec16b918b06d205ec1f384030c461f6c8c78ff713414ede2658d5a909b4ccc3368e210bb22f9c269884c9947176430b4b1388060f9a55cc0eb030d21366478ca1194e2c4c65284150a4e21342cb85431946463c2f3927a909b2ae442686289d234ccc9cd8e91059a4e8c9ae81b3026a0134010805524ae03cc1f353b589962e6281bc68b206d4ece1708932a7630b8449753af9b662cec6e185490f6e1cea9d6c1f50ac93a467489330a757423492b53a98066110a987d30f17714e9e19d8366a6974d2c5cc4c0985c230229d2c6a526620c3401780330886071a8a9c5e30d55122e27f848a9fdb0d448aa915307963fb29d1c18103064e86026813497672ecc4bb5399a73225f23b6c6d90ed94e7e175892895730a341458ab8a57710fc95d52178756485a755ceab0c514e761d5834b07c94e6e16291e2a733125c4d74bb38936266a5cdcb9b099a2eca9cbcd5f051a2c8a9cacd57272701440c2534ba69632729c8c4cb09a6358a721ce430619342e14691810c4a1054685538f851a1892748c01f005e3a429c6c7bf0fb1376e2f38dda97cf2f9c99c8d129a6b1f648c386b68ed71f6c3ec87c9230e1daa690cd351a414e2e2f486830d6134d626984d51a3934866b684d91a69344e6908d129aaf06040c280e50155344e6ab84d50996344a6abcd15099e355a9c4c4cb19394e1e66784d519b92d8e2518a8f894a25f2546ca8d05d22a3a546ca8d05e62d8a975c2e517d530fe61f84a117f52a961728aa4a3432ad48d04e91826a4d725c6ce91171a2f1c2508ba49d234e1c74892eaa70f2e1c2528b9aa70b30342528bf0a3a7474c4c34abd899a32c2554caa905c20b8c55e4a9b85de0bc41728a9aa707) (q (ReplayFast.packedGroup 6 0x225e6098ba08d630b34358876d86122f9a358c2c5057a1ac4266876d10b324cc17089648edb149c5d48b6b170a10c43448447113d1ac616286b08ed710dc36846b38bce4982358d34b12260c969d88c9b17b210dc3b540a381460c943ca8ab2864b028c3ca86b30d620c943b684cd138d1db62868d891ac22164201841f1b0a17a43b64859912e14349bd88590bb247dc313863f01422bea443c4cd1b9a372461985e9110e100c67c889f149f463c93d4887a4a213849c58cf9100a463c44f48599b12358460b8d850bd22164201876c90b3494427093cd27151ac64d48dc5064a26a428686b10c4e13340498cbb167e373467c83551d621ecc3de91870e7a4b0c42c8dbf0b2a2ba2358c9a927120c944d486b1099a26a46e68dc9051a17a467c887386aa473a3cbc6b1099a373461986251b911ac62668cba8c4b1a0c35844df851a17a426f86248f2b40cc286476d89be188a192d37b0a1a13e47188693062a17941889033064a3714286937b09f21a4c18a8e310bca0c4481983250eda133498745b58b6a21ca3b6c50d20660c4471885e5078e19cc2668d2919762cfc67c828d237a227a192cb2b112e32a44438b7b1b0a147c14681950c4a1db419240a38146293a3b5c689178d0d366048b968147028c1a6873b938e13344d446b39b8a3602127d3b5049d1ac62f4828d277d190e34086831849189e2ec841f0be317c41f4434d8a1a2f041a644f1938613344d2444b9b8e13346c14433a44618921a6c6a5261a0d342668433194a360c6bf8d5109da10dc2258d510d022c9c14686b5100a201c404918f0f3a1b642a48467071e18a2225c4cd19c110ce26686a5261a26ac2198d5309da4f346a986810d6910ce29384cd0bd2112c26f86250c4613c42198b210d0213b43588805100e463c3f3879d1d620e3c32144f1966a0a3464d44df8bd234d425f876a889713346478cd9162e1a042768626869b1a94986834d1b2232dc6ae843119ee0d549d7811508961e543dc8548869b1cec286834d09be1a9498689c489bf17a44bd889f0f66463c8c387db0c4a1acc3408dad165d0d36352930d078e14140b484df1a9632746af8771272e17a466d86250fb634d43b5918f09e23ac41a683b28e771a949868d951b8e2d046b18cbd1b9610c467d8355113e1eec3db87970896045439d4be78a1a06a49cd93a2978f149c15f8dda978306a4194830f06ee140c92840a38146293a559cab3099a4c4a559d2fd1ac1293e52784cd099e262a527cd111339028e051831102bf271c2668ca91932305a051c50d02be4dec352866d0d162f1c33580a3004a00640138db70a79028e336868b062a1a94051866a868f0d5466b40a38cda4dec28686a5068e028c29e801f06d22f9a443cab30d8116d62da8886886710cc52740a38a1a14dc9b380a315064a440c3805517810d1e19d8347178136de2cb81ea97cf495c5e04bc78d4a196c221802706760d1418a8bc196f60f9c05080ca96f71084065450d90d62f9c5bd850d1ba62f1c5e04d4d8cd2462a5e0c86b17ce2dec2868dd317822efc4358b7b17ce2cc46b24bc7858a2f069218bc096f72f1c1628b7b10d62f9c6504bc790d62f9c2658c2b16f621ac5f38bc705ca4cba5e3cbbf178d328649b82e512352f1e4358be7262d2f162698ca096f721ac2868be71b6d21ae286886b058a2f1c5bd8ddf17892dee43582bd0cd235345bd849308aa114c08a834b26fa46c25bdd1b116f6451c5e382e527b231028d8cbc710d60b1448c4b7b96f6451c5e3935096f721ac1628bc7228e0c445bd51478a1a2f1c4e94d4da28e2f1c6a682e5185230326a6cbc710d60b145cd4bc7978e35349aa93d4978f21ac15e866927aa2f1c6a691b1256a124c22a8453022a0d2c9bed2d11d614ad618884cb27b946c66a692b527a9353643582c51d212f1e9ea886b058a132c9a348938996271a435cbc7112621ac9a84bc790d614344e94abd8d2a19ac547c5352361189e2f4828d0c4e1ac2449c86b12322efc43589cf112621ac5cd4893978e2af4435815f26f61a949f28d4d26c2237c7fb87b3230e4b0c5478892a6c30bac49a48938ce6224c6b3936127a135369be937f1a994f965e393d9157b21ac55e8bbf12314f5e1ad8458957b21ac55e876e978f21ac28693d7178d4f8e21c845927c3015c1b393df806607aa9ebcbbf228d21ae265886a995b23c417488ee90d74f5443584a712f521ae65693d510d64f5c18893d527bb4f6461a93db8cfa34aa656ccad122d4f6633b8d2aa7af4f546569346a6534ca449153d5899614344e34cad977e134c65653d38cf619f460d53d1839a076c01a53c995760ba45514cad934a32b48a393c9133a24bc27282eb11b2478c16b8ff702ee1ecc57591872716269a9e7d1e302ee0b5a9e5cd9d17b12aae54c82e515554f2655e9390a78b33341748c52a6930afc34187cea28f451c9a453bf8c4e1aca9d2c5d907d94e262668b3ea6c310fc29a931ca69314349885347a53e0bbc949529fa53e2de2987cb6f17794bee6189321180134a66e493211a514ad617293c4a4f30ba465251a7a56a4ef28c8c92f1b3b0ba44b04c29899a30a255ec311157934ae34d91911fed2af66958d9d234e2af426682e91851469e6ce91478a1a4bfa6cecd2b133d302e1748c0a9a57134c656c50d271224bc64cc2e91351) (ReplayFast.packedGroup 6 0x2bd25fdcf61225e0e4c89a4be787124b125e7c5d70cde198c3554bcd97d62fc42518bfa975f46545ca8bae977f0cdc5ca4bbd893a4d923b7d3910edd2ece062831a975f048416b4ba5824200d25cac2c7059200d259fc677167d11ee0288e8688df11ec237866a971f031430e4b7789be4e0a5b8cf5d08ca3c4a5b7c28104052da64bb84a312f92d8602e912696bb09ec1234b59886e13b49034b41987e305a59dc67f18992cd69bb869a965f245c2768914964f10448bb4b23a78233144de4b21a25a2eca58ec9c9161b138c4dd423380be08ca583c97115ff24fc17388e895530ba417988ce95370bb44664105820a041c3354a9996e20bac54c4a978206060a250c40f09412a363378dee914f229c54644a186a212848aa4a8d95522a5a453ca9b1519225e4d58989092e26ea03cc0a300f2143424981a90a4214340d48329061e0dda3cac4cd11f50c967fb87b302f3461c72240798146124c28680790bb2107c99085210caa0c9472181790be10c9628693210caa069c20f85d9062a37643ca817907d101e6192807926e62e8243ac805231e3ac23b6c92f05c2244a26fc8f7094a23ca03cc079195a0c9203cc325014601e426f8625934a12944c144df89be129431244df935625844d384df133901e603c8ba08d6300a43b64079858a2efc2868493058a4dec2da84f900f20c547508b7a8b6b16d42668977093e266a2dac5b5094a126467445b59a96127c66d43258d624ca42da80a3092614343528ec9064a496432d865d08aa114c6048c0a8f2f10bc3f343258b6a0c9435880a30f2e2c9c2668b3a8f2f1434819852716de2bfc5968b2916422c1c7968b22864b14343528ec90b6a028c249832520661e5c28686a51d9240cc5f347978cd2114c1ee8642864b143481985b50d62028c19284cd12f6125c4d64325912e4d2c1928ba3174e137c5bb45b58d62028c5a084930b6a2cba3cad33118260c322dacb8f0cd20af422a84530b6a04541a58d4d114e4df443a46b181464dcc5b48b350f2a26a43cb8b5916c22d7458686b116391e5e5b480a3166a1e544f38b6901464dcc59a87950f2e26a259ac493166a30925b7c8f9092e23ca312c985131224ac312895c96d34dcc39d8b418146124c8d94b35858a302416b46438a06146a051c6a5014619c45a08b6f0d56190c59a85e316d214340d482e505e22bac4674b69862214340d486710d4a2ef42558b69124a0ca444d925109c22cfe35a88070fea220a59ac50d01462dbc3388b3f09564c843218b41166a0c441729355127a494c4a04b35a64214340d48b6906221a6c3f89187123e0ca41428925097a2e94904464396de1a9428680a30ce21aac59a86430bc606a45d7850d035212c45ca4bcba1023c541cb907c972b2bac4f6c93f05c623a2321c50d167e12c418889e70962211c2558fe903520ca413a8b7b24a213844f686431b152cd635280a30ce22dbc3558b41166a178c5ca8bbd8a1a06a43528baf8a42226c1944b9596de14340518b41166a12c45ca4b35966a2cfe352850d0ce21aac0d4852107ba0f84229818308720c4459f4b358ce24c8428684ab09622ebc5e68bcb177a0c4459a8bce986705042464ba98cee19f462a4ba5977613b45d64ba1a6563b5a5b7cb6f0d322d048544b6f96822dbc5d0865d17492e865a086a5014619c45d0850d26422ea47fe812916de10e422993290d1e4e9a5d4c0a30ce22e849908bc117522dbc0518bd91812309628685030a39304e0128e84981305dc7214ba196824ca45b78ba10a1a1a9476485e316de2ea40518e4318123ff49a7817718170f742904c098a1a028c3528ec916de178c5d48be79c862cfe2818b3e97b338d422a4bc1938e133c4cb4b95977a133c5ca4bb9818a0c725d4cb4116de46cc9944ba5a3fe4ca259fcb3f02ee14725d0c65d23fd2e3e18a86a50a1a19c4355937b171e00949988ba102ee115432d91ff0b692e8629083dd1c6e16d25c7cb7b150614825b7c50d01462d0425893288b63149c2d84b41a6e6028a59fc45b07ba146a051c0a309e10bbe172891681470bbc0518b3f062213349ee4b3fa7b60c449ec8c189133133426c8c0085df226417782c5167e028a44cc0a305de0b1495244c384ea0c72177c2ef014622642618b3f899a4d1a44cc0a305de4a94261c4c311321334339861f09b20ba497d48998ce64c8434c8c0b099e32645ff44c3a79619cc266932109b2325a177c4c30146226459f82ef099a4a4a59fc2ef2505226605184c31132133494f4899a5422dda261c0a30d4a19cc261915290f3357c2678d1a8987464426184cd10f2221c26689c3099a22649298b409133133414684bd139121e665e8cb724a632e2261d191098613344e144c38a1a46449bd88790985221e1748c3090f3133417488791a564f4c27c831516f62b8a261c4cd27b62f7225ec5e91d5a220a166cca705d23052051c0a3059a130c25e434786ae0d1a261c65526422aca25ec0a3059a0b1459f8311097a37142868311110d12f66c08ba5182e36146b08d890a4e1a0c2f48b6f098612f444c4b6f8bd24d243e588070b6212fc9c54b3f858a2cbe59792c1099a2dba597cbbd099a2e92574d301171d1db600d813526c50b36286903305991ac62f4889f169e4a52166c2cd0eda1ac41628897165e0b145744b2f899a4cea574c4cd1771)))) (q (q (ReplayFast.packedGroup 6 0x5b480841a3a01a05b480d419f82e2200a0bac5af111d00ae065802b0401055614186188277083c1bd411fa0ee3c4c1cc9072823700b41b3409d81fe04ea04bc195012e112422885210ce2417204cc1c7047d025e068919102ea024c6628097007e11142828321195202647fe81a30e321c0408d861301f2050c0b08f0c81331114282832101a2025c654803f2322024c6628ffd02ea068c38c855d0e02490c0368613023e0bc446384b11c1614ac0a29058812f06548c88ffd02ea025c29084b102aa02640ca851f0a423b440498cc516be00e404e8189031647947359241201102760ca852109260d2c282855f1172231c33d869b0fe6463c2a488bf0aa22bd417888aa813346447fe81451df203448c88175032a025c29084b10a3e3b447818f0707e2017c0498cc501060c84282818b033e1c5c38a871f0dd61ec43c98099116a106c04e835f0c3e0a1c2d5821f1dfd026604c8f0682ab024c66288b281330f1c1e590b31e09025e0ba8093198a22cc0498cc50ce2441c7fe852b01a246440498cc502ea020c19085051df606240cf87190e2e1c5476686eb06de3c0c01c8099012e05548239199200641020aac249078e01640c48513203211548028c9902aa03fc82088bb05fa0ebc1d686cb0f6206d41138263047e40ba1b7c32101a205d428291911ffa3bec0c4819f0e2e1dd40498cc506de0f3c28990191e110f3e785919907fa3c1419884c7079e0eca1b7c32101a205d428291911ffa3bec0c4819f0e2e1bac7668093198a00e404c836f233217e40a2900b2006401a2fcc18901fe38ba1b7c0d102ea0c84282819f0e2e1bac01c8099078e025c1cc871d0f5646445af8093198a3ff4338851308aa226c2818c990abe22e445d90350d5a1afc825828b06de0dcc1d885f920a53c267848ef908c622e280ccffd0a26115421e8142a02f15d41015003898e22ea77dc52b0126331477d90110732405c2899019028a400c23288b8a20f058c0b08e21003a00c41ee91068527092c1328292a10315548405265838e384a82ec89b0651382e7058454a0b33c3482e839920b149869378b5091371aac1ee889b24b303d42155243807201ba5f6c67d0cf62fb2920c3972009488e00e91b0a40700c400e85d30ba20d9a8f2d011202a0e5c77d51cf810e02147de51bd84d249045264ca981f632a28d8c03106cd462e0198031231546460ca804b01da0ca2654c18b02e600fc65481a0a3170b3c19d5177a5a215228a3c0ef00fd44d62ea8ec896fb2df448c512d808e04d2893c6ed06fa42be00780150ffd374e2e88dd2a1570fbc20c508180ae07ba82bc2c50cd53cb635185d31d91293e2f48a4f1fed3c5620883531097188c42585409daf0d542528ed3a64a152275fc7c510113ae68c391289d5b362489444338bd219dc72288090db210ca545c057094508ee1338a8a846f08ec11b850c8e4303843904e9582f60582743cbef09962fc271ac57b233d1d263c987489c532d14709414985ba052270ac0ef0b8b01840654279811e09e40654243848608fc0e485c49bbf170475c4ddba156415c23290ae9ba714bc2e34dcd8c06171a6e3c5db2399371606c807093f314cc4fc4dbf819e00e471d4db78b5a185a6d6c84710332064172881c9b2b138459f4d919c9e159a6c5c5a50ba23b226c4c80514b3463c72849f98baa27e2526c2691cd904e616e81388c03173c300472794b229322fac05b253908b611685f48a770e7401e806e86f71c9c371806d000a07e2009c37b072e472c3f28013000614ea6b0c0851da5357e152829b019535462ef8e209a9b01548f281308a9f1a2c2a74d4b81ea0ca269ac5e50c4534a616482d6985f06ac6884a19943213446174d1b84ee3af2688c3130195335e062861883cf166c0f343eb811602441f54c9783522baa64acc95192e136464e48399072129c41245858b0a19aa662c1a9030d2f369c384d309b2334a5a0c1a506510ac65e68b4083cf079c0f182b0997b10f49094b3b830e060c0818e94914f015409a42b19676229a0f3cb3b03ce0ac44534baf83ca2eba158c5d70cde388435581e500fa0ac45ab4be7a73e234a158c2b117cd32ee115824c992b133464a4cad87623afa654d265023501ee644807b16ad329e1ae843b08b1180630085c699371a549334bb3a55608fa5bbd2130305128e04884a290b714a42f9885a85632ecc13a82b09677079c2eb866f0d562cec33785d70d562ddc0d2807f16ae49fc5f3cc8900f7497c03d824b190d2dde33789e593ca1aaa59dc2a71d892796714818289470ce401a41e78bae19bc0458b3b03ce279425181a90d5648b497049e58bae19bc09586ab0cc22f9a251c9e503ce38540e981e30bae19bc35586a3048a321c25d8df127062ddc312822b129e128c4a441e7967619bc2eb81e70d561984224817d17cf155422c41e79676175c33786ab03ce06a4224d24b0651079e59d866f0bae1aac0278e1503ce1f4c05582a714de326c644817d0b1a155425d8b5f1dba322c6f88c850892083446c41e78cde175c355804f1c2a02940f38033097637c424a858d0cae19845f342318b5e08c264dc283085221ba64cc345077d31560958c4d88b230fe33482d6979b4e142538bcc9677279418c46b58d6a480c59d4c25a45a1aaa30ec2830c39305e2328ed29827198c57a4c0b9be2) (q (ReplayFast.packedGroup 6 0xc849a483271f2e06349399052843b09b411841c18ab207047cc827304323f3a0e0c5590ac203768d28faa81633584010919b004208747ce81c110be3e5c06e833f1f46022419b8f9f00623e941f3904907de156c7d3850f0736105c444878d0f62062c0588f928ab7070442f8f9701ba399473585730af63eac7cc862100ba1ec4191820d0ab535861c48d6126f715ec7cc4d61a38212047c9847d08ba0e247128e2304aa3e949bd93490ae647247d5826f1ac23e549bec3091cfd4dee12a8fa507ea4d9e3778faaa693036c06f9348a6cb08440a5536187fa3e8420083f91f563e8c19f86eea6a709441bb5351838e091a9a7c6dd00e94d2e06e80d926933e5c42f8ee0a67b0e2c7d0533b87fe3eaa997c74705314cae2958f9ea65301dc77043b381e2215a0abc4c702ae13741d9505381b6414a992c2191f391d163ac8744a6430a0c39453139c7e3e8a09fc045071100362818fa88017002c006813ea52709fc9498f98a163021c0db90b10416083c03f8ee0a5fb3eac1ff83fb1f423e8c1c291d70a663a8a97dcf93031e3e5434a80c9018e3894711848d070a470c01a810f23914aae22e846525554ba613f8e251c4600bc08792e90cd61a5410452e9805e09fc2bf8208a58b15d470252c18dee3e6295ac5ad048d004600881f881db018407680caa02f0e5c1cc8fa50a263e9a3bbc26704d63e743bb8f9a9cef0cec73b4e6b831606247c98f9508ea39aa0e0c26304ca099c1348f9b1f323eac0e0821b202d003e007841ca557050c7c952a585fa0c7a950c51509f513a606d807080bf0e5c1c78ee11c0e3e7a007c39707fe1f5c8ea8381001e3e8c274805f1f51449604391249cb73e6c72d8f94a30b06340c58fa91f26144c23a84fa83370dec38d86f703363e4c0b49185010e02147cd8f9502123b0a8c2c7b10ffe1b740029184a53f3a147cd529d841e3b8494ad29304aa3e92949d2910e4a3b82948c0e104de083c941c397075d49ee1e9933c9c2b0fdc1f88fa31f4a024470a50b387a63e7a364c26700ba1ffc37d86c9036a06dc3d582491f3617ec72c8e130b5a0c1c9984ec182723e4a3c1ce251c461aaa02fc3f100be1f443c192c90f1a0df4390832d078e42cc7cf405f84d2188407083f10bf617f42d686ad00be0df49648791083a141427f43d782823e4a02fce251c460cac19683c307ae3e7a007c00f04d2188407083f100be1bf4760879324f549fe7ce826901c2082c1cb83af042e3e6293dc4d5083949be0a2814108ea00747d3839507323e947ebd19b1dc13dbe2b0832d07fe0e0a4f7c9ef092115c62b88fd6813f027c0c34b6996d23dbc1cb915496d30e3c1c98f8696c74e0c5b48b63094e267a5afc4a716bd49ae02981309a471344691526788ee11b4335524388fa11fc0e1524185d23122917c0d7033546f68de89aaa15712143355049a15641241e68fa4a1570f441e48fa29207036c48190aa8137033c04d478f879242ac2d7878f0eea0ed28f2c21100e942ae1e490aa833324a449a8199115946f69358924a323199c2df91aaa263237c46981991151441e0878164a13310e498e4fe182564d8a7dec5dd2131221611580910116023c04680951fc23ef41d8814f110942661af83eaa0ef37d40ea83c490e3022c04788709f8f12c425684fa8c9305c47e342278c92089a82ec31105460f1282cc0c7078a0c5a203c0c1080d39f673e8f109e7f3cfc2d78f4c9beb023c0468df4859f00cc01882ce993f176c7644a27993e135c5134dafa64a3ac252bd2e914ad299653284d71b5d36a61f683e906960eac43e4a2b945632c626b84d11961299e04780910339297e52f8a6709a236a26a8c66f1aa108f65a280530479414e285818d0341412e53d81869adb135c6b65047921224bc820c117115940d62668916a05f162c2d0501ba0260f1280cc58b0b4d2a465b382eb152140461788918a017099c14c4e999d320a62804c0fb02792a861788aa0a00f21ac4e6500381d210aa7e5c4a5121d111e223854093ff2dcc4ff814f17093efe06d853a9f77133467c4b23922a22e408b899a963b2c8c58e89d49e1703848de423d847208f40f54f098d0e4eb2782c60b0b8d328e651858a9df711c47044ca384fe42b2435cca313a619b44354345868a495a717c6a115e9328e77f867310d7473477d89cb26a6174c2f08ca3129e21ac45e84d11379328e9a985e111fa174c4e7822b19463c141a58efb13963ac43d9875f06020b0c49a4ca3892638bc65189d29c5f4d4c2f088fd0ba6273c71789d11df6272c2cb88df05163fdc3de873d126a32ec4a7831105ce259a782cf0513a625f45af8ca39df6272c9a985d3139e34ac33e893496bf2d7c2528ca29e0b1a448ff46e1803e1b82717ce2f0b2a237a717c5931c5d3bfe9a889189df716442c788df1c5f4d844e94e0b873a44c2654c35f08a5328e229899e96bf12945de8439133d200e10987739946152238fc05900b6017c78b471d831e0624787471787e20fd489c4359865e0ed43b983588e03013c70f46eb913e129499246cb9ffa12ac30cc05508a5180629986008c2717b433f91e88bf3107c1f2455f9162231c17488ac889305cc0b58fba879f09fc10043af87fe48ba1d6c27d048d0dbe1a98540850f0a1c0b8816b1f950a1e7df81732131089e1138fa08347068c7cc4227a03e) (ReplayFast.packedGroup 6 0x3e4a0aec27504f63e747cd934b041e4492058c00d1f260b74058413d84223e6208cc0310711037630f862101b9043601e9349120610647d183c723b502ce16e8f98816300740588fa51fae02cc7ce934b00620e242ac91c1017204648e5813b26f502ce0588fa500620e248e080230052043407a88890e0e4bf2058c031071215648e080b9269206247d484711f4e02c4770813d02320e847ce870b239602cc92a86e31f3201bc00281fc827b00c48e081891f5211c47d380b902321c2c8e5925507421b8c0ae813d1f3106269a48031071215648e0844108ba00347c980b901f23894711819307e6065c042800b1f2a3e64087858082bb4d2c29d8e351f3d02ce08682731cd602ca09ec20f1ac200140fb4119801a3e4c07c845d0279043613a800d1f2602e407c8031004600a47128e23019603340788f97031617d40428f95021e04448e440b389ea3eaa006c00d0166042e1418faa8167003405982751f3902ce00680b304fe3e62059c00d018a007405981098416083c99440b3a69604647d48401016601740848f95010a02e496692c90df649540858fa10ac242ec00a850f0705042e086810b0062389471191c8823300c408c83ff22063e8208cc05d269602cc00681091f2a0214086810b017200c437d925504f63e6c0db90bb02323e82059c00d018a04247ca810d021602e40188023005202cc0c881891f523e5c57d885f1cc609fc7d58ee11f3a3e6410781191f420ebc1cc8fa702af11d40a241199c4a388c24091c7071900360848f95006205747d0800d0322440c7d4400d8052008c065800d1f2e3a7408c8fab07663e7431083f502ae03342bf8f9902123e5404282470d91003608c8fab0b7e0032123c15d1f4200c41d3400d82123e540c4815d1f4200c41d3857f1f3202e40148023019603340ae8fa1001a3e8c0ab810d021600c47128e23224a3e6c92b85c30cd612142bb838c82bb00347d181191f56055c0148023019603342bf8f9900ba04247ca8085017203e4018856107fe10d47cb818904a61bec29e86ed0ffe4a143d58fa924ae00542d683830bfe13b435692a502b9003608c8fab02ae00a401180cb019a15fc7cc805d02123e5404280b901f200bc1fd800d0d5a091c7d08561086a3e5c0c482530df614f489292850f563ea47cd8e690b0a17fa21ac0cd10be3a74211c05f075e3b82123c0312382003435681191f560fec0148023019603342bf8f9900ba04247ca8085021602e422e91df1f52064426382530f5213da006c1191f560fec0148023019603342bf8f9900ba04247ca8085021602e407c82471f4200348ef831f1f520bf40c887891cd1003608c8fab07f600a401180cb019a15fc7cc81091f2a02e407c84230019091e08c8fab0afe3e642b086ba82330424086810b1c4a388c123873f023246443354119848e046430d861f1c463894084810b021a1cfc3978fa302ae00a401180cb019a3e5405c80f9063e0c7417e832123ee3e7414c87411d9a39a47d48483086904667118e250212042c086873f0e5e3e8c123855902321aec7d0472f8b7a1704397866a8e7f091c086810b00623894711861d0ab204647d086bb24ae3e8a35dc1570052008c06580cd0afe3e640848f95017203e41fb84231f5214f40c48f9710be3a7402f814b1dc114f6937912688470174042819104a64a1418f82fd1cd1091e0ab80290046032c066857f1f3201740848f95010a043408580b901f200c40178e251c461ab435d86bf0cd63ea40c890531f460fe476384c704a61bf439f92850f52193c73484f705fa117421182471f3644942ac8617062e187c19091f705323e72211c5ad0a660ee41c683311f41055e086810b00623894711815723923e820abc0290afe3e640ab8fab253a3e74076842482af15fc7cc810d02163894711857102ae3e6c3d6810b021a15c4018802f0d76466c335854d0a79055e018810902160434014802301963894711857f1f3215c421180cd00ba3e5404280b901f20894397866b0f5a1afc7d4819104a61bf4942864f02ae414c7d147ad8c3618cc1068f9c8e5f1aec8d5415783220cc40ab442584223b82211ce251c46108c7d483fd07f23e847d1838d20a642aa211ce251c461cbc7d083f11f4a108c1fb8fa288471eb421184250786419c301866b090614023d6c6170c3616f435c866a8eef008c01480cd01951c4e1de8ee08b7f042c084803108020ffc7d48fa123be47022c4c21924fd16062c085890cd5161617e92b48aff00bc285c217040102e6131850b1f5600bc05c85750411142e1348f9d0172098c0178219040113d60178e6085970c2c7ca41138afe161205cc031003a008c0148f9904ce09ac7ce8f9b24e60b2c18591d91f3209ac7cd9273061600c40148023003a0b2c1378fab005e389471185bf01723ea421a844124d2120c08940b99f3209ac7cd826f1f5617047d185ad24e60c2c7ca82fd04ce3e7401480231cc63e5c3bb8fa5017a02e407c80310a16131c73487130c9e1eb41dc84f5066211748e08fa0a4e73e641338f9d0052098c01180cb04d63e6c0178e13054a0c5a8cdc6bb0b7e19aa829c5bd24ad39ae1fa83ff07f63e947d08fa301221fa26e2c4d7034135861078dc480d703d4035488984ee032a3c6c27526a5156e3958ed51c921b741be800700e5143e22e81448463))) (q (ReplayFast.packedGroup 6 0x3e8c1f7807104163c645b78f9b1f5618843c74071866e3e7c01e833f1f4639947d383a1269201c448186211f560a0405b41118432486a087c20f26963a4a085c337269610743109366821315cc7d540b99f3e00f41d0820f01ba240c98940b78dce1e4c36e877107de467c7cf8eaf007a240c1978721076a187c6db8faa81633e6c7618f9480d70a042ba8fce80bb03cc31887a68027004c7ce840300ba3a747cb80ef1dc201ac7cc80b100fa3e4a058c2dd0fc101f6005814080d703142ba8edc80bb3e74318805d050602c4065808f1f3601ac7cc85750c36185c8d9807c81633e9c03080671dc23e841cc882280d708347d382830c6201ac436877d0ab20b7430d86171f2646cc03e885680d708349a58ed50dba09547708075073e0e647cf87b51f410176318842d08563e7428985191f523e5c9b0818d00d63e6402e8559016e0a0c30b80b1019502de030806300e73b04770406b850215d410b8fce80bb0c8c9a5805d04ce0834858819b1f363b84047827d0b89004e3188e251c4603d405b855900d615d42b98ee11f323e84215842d00263e9c28985191f523e5c9b080d70afa226c7cf401384220e640098f9f07a63e8c1fb855b10da1e347cd4013807a0cb410887f700e63e4c36e80632502004c014837c816f03d420486311c4a388c452842a8163299c81384b10b4101f653385a080df09d419391fa80b7484c7ca401381ea2222006cee1016e02ec05e8013001a00a601680911f460fdc3778fa080270194960400d9dc200347cc828323d61ccc2ba91a4801b02dc05d80bd0ded002e7128e230052008c01880b11f42042c7ca810f0222002c1ff83fd07ee0fc47d58fa91f463e9492b83bf0b7a19ac35c84ff05062dea005c10b1f2a00347c980b901f2008c014805b0212044c7d5815d0196002c7d28e9d0bd63e5c8a88f9c801704240898fab02ba1ddc02d800d1f2602e407c800b1f2e062c1bf400b81623e840378f9900be00a401181131f56002c7d48d1b1f3a004c42f8ee1047615648d2862b0f05004e0898fab00de3e6401180290416004c7cb885f1a363b841078f9c802704243bb805b01623e840068f93003a004c03e411382121ddc02d810b1f2a02c47d0800d1f26007401181131f3a17ac7d28119041606247cb801307b23b820c4c1090046044c7ce80291d790466084802302163e540898f9d0bd63e940588fa100de3e642b0877700b600347c980b90232062c7cb885f0845044e0588fa100de3e642b081090eee016c0068f930172008c014929d0232062c7cb885f0e523b849488fa48213016c0378f9901623e841418fab0ac209d413d8f9d1f364a74949886d1f4a1cac7248ed91ede044a02dc00b1f5202c47d0800d1f2611742318fa700b64d248af8fa480b702c47d0800d1f26118c7d3845d00163ea402d818b25423e5a02dc00d1f2601bc7cc82dd001a3e4c22e80b901f2016c7d5815d0be9016e084806f1f32042c7ca80b11f4200347c9805b0172008c2b08189259a13ac96486d5253a07f47ce80150bd60df47d283970e2506260588fa100de3e642b085e500163ea40188087011220fc7cd8fa324ae140c2e1928c821301bc7cc800b1f5202c47d080310212021c0448f9b1f4609f492b8fab0a06170c2b0928d107d04260c48f9d018a01bc7cc800d1f26016c05c801d259a1b540cb8fab04fa3e6c084877c832f02c47d080b90ac24a740fd418980de3e640588fa1001a3e4c02d80b904ee09c47d58f9b0ac2021c923908480fb01f4770406f84fe002c7d4810b1f2a04440378fab0d7e4ba4281406f80de06243bb80b11f4200bc0cb8ee1072e08cc2ac83811c921b9c10080b11f420e5c10580748467065c77080b11f4200bc2c4820280df01bc7708197805e086c100406f81623e840068f9308c63e9c22e818900163ea43bb80b9005e01bc0cb818b1f2e145427e800b1f52042c7ca8111021e00bc7128e230d7a19ac2b7820880df02c47d0839700163ea4018808900023e8c03783bf0dce13ec1e387930a0a105a0cbc05b0dfa2abc7248007041215643eb418980163ea43bb80b11f4200347c9802300523e943948f970196062c0778ee103121174231915f1f4d06260588fa1001a3e4c05c80f906fe08cc044839302273e8c8cc8f9e801700bc0058f9904fe0804089934b2649044e0858f9509c200bc0058f9904fe08247118e250222043c08981891f36021c129418991421bc2005c189048e3e740588fa104e63eac2b08275001a3e4c0c98465017203e43bb800b032d09ce0ae82471f3a09dc3bb8253801a3e4c0c980b11f42119405c80f906fd091e0068f93032602c47d08465017203e49a582471f560dfc0aec02f010e02247cd8fa302ba17041d64247a69600347c9819301623e8423280b903ef158494e811882bb042c16541198dda42bc1c1410b821605747d581191f3200347c9818f017200a413b877701da1bdc770410b801a3e4c08c8f9905ba3e7408581191f3202c47d0800d1f26008c01481f707e238540658e9d1dc21f847cb41f79f3a4d2c0fb410b8216057608c8f99001a3e4c0c780b11f4202e42b083ff048e094c7ce929502ba3b82129c275048f1ddc0068f9302323e6416e80b11f420ffc0fbc00d1f26063c05c808501f217d208cc02f04fe142a058c11901624dea0c4c00d05ba) (q (ReplayFast.packedGroup 6 0x82403e8f93000e03343928ee100b21ec4966923f16c21b7436a800508ba01d40fc83730ab24cf202dc087010a396a014c07d1f26001c06687251dc203c47cb818b0ded004e0dc8007018a142a007c7251dc200f400380cd0e4a01b47704007800e3e843928ee1001e3e640148f9300ce3a147cd80130dba3b540a4402980520462009c02900263e940038fa10e4a3b84035800f1f32083c02d932a8053004c7d280071f42019c3928ee100d6003c7cc820f26963a147cd80290ab221b476a86dd00e611e47678fa680e71c94770806b001e3e6410780131f4a001c7d080671d0a3e6c014855910da3b5436e805b1f3e01cc7c9818f03263e547d4808d08fa11c4065805725f500a603980131f4a001c7d087251dc201ac0078f9900523e4c0c98fa908e23e9c8cf80b88053004c7d28029000e3e840078f9900d64d2c3928ee108f212047d38fa90742142471f810f1f461e4420b810b1d5d01ce0398f9b000e3e840338e8480e7004c7d28029000e3e84035800f1f32099c3928ee1041e4d2c02c8087224a4b342ac855d0462016e01e839d09d1004e00980071f421c94770806b001e3e64107934b00b615648cf8f9f007a01cc72e878680e7001c7d0805b0ab20e2419580731f463eac0338e851f3616bc0148e251c460ed41e38edf0855016e0398fa31f56001c7d08067011e3a147cd85af001e3e640db802900d6099c3928ee1041e002c43687230e562c3c3ba8769046a17ec17e861f08560f1c1db815300b5023e0038fa10052019c035800f1f32099c3928ee1041e4d2c0479125253d023e035800f1f32099c9a580731f4602243928ee100b200a40038fa1041e15648cf8f9f007a48fa039c0071f420cfc01480670e4a3b84035800f1f32083c9a58e851f36470471f8559022221b48588f9f1daa00f436e8d61073e3e9c23c8efb1f26064c7d44029800e3e8401480731f560fec9894073800e3e8403380291f560fec7d18e8525fa3822014c0071f42019c0148afa800f002c00380bb00e5001e00583d7000e003c0594007801e3e640478fa502261c94770806b041e099c0fd8ed50dba1cac3b48e4902ea4d2c0098fab02960e647d3800b00da001c8c283831f2e11740a18f9303263ea47078edb0c3e1ab42fe4175801601ce039834f02e9044e2b0811282eb065c1fb83fd1f4605d47d44197811e3e94035800f1f32099c9a581f7022505d60478fa50e4a3b840ba8393202e42cc2144175811e3e94035800f1f32099c3928ee1041e4d2c1d7811380263eaa039c06b001e3e643928072811f01ac0078f9904ce1c94770820f26964a441cb83f11f56052c2ac81751f36023c13e80cb00c63e4c0cb880f022505d60078f990e4a3b84035820f04ce0fc49a58397029615649488fab036e0a0c0ba81971f26215c04680911f2a3e8c0c883311f521afc30e810f0b5a1cc43c3823502a60ee20cbce251c46064c7d491f5234905d60078f99010e0fc43928ee1072e01ac133820f2696044e02c87b1269d003e13f800e822305d4300927a801f019403587251dc24a9c7d181111f42084c0078fa500ca0eac0898fa904f2032c7cd80131f5616bc0cb87251dc210b480b821710b9065e00986370b92085c4314113801e3e94035800b00263eac089826906620fdc044934b0e4a3b8402c800b259a4b240cb92ab0705065e2ac8edc801f01ac14287251dc242dc7d08edd0ab215d47d5927f04d21884007821326961c9477081c1006e001c01e87d71f3e1dec2aa81b90e8e07ac1248296801f18841f887251dc20e5c9a586dd0dce4a043c9800e822315ec0cd406b9f3a01ac0cb8f990af604420cbc7251dc208447ce806b00ce065c7d180910dd1065e1288f9b1f3a065c123806b00ce0eac13a80cb10c215b42b985cd1f5616bc43142519f3a01ac0338706848f087c7ce406b9c4a388c035863d046608ee13a837684674634215417587a610aa035cfa1032e3e941198fa300d63e6c0478e391f321c9477091d51c921b9c1cb934923c901ae11282331f463e843928ee11f4a0e5c11d8f99043219440358e390b9a05d47d5423b832e1c9477091d50ef64954108886c84673e847d283f10e4a3b841cb9349032e024471c8f99046608ec12882471f3509461388251056d08ee0488e391f323e840cb823b1f5609dc065802504a63e6c2e08e1b1bbd094e1f887251dc20e5c9a4824784d64d92119c0911c723e647d28fa10e4a3b8431982331f5508ee3928ee1046709bc10887251dc24d2494142098e4a1092100cec90b5507061cb84e8832f087c0cb8f990ab207041008fab0ac23e8471f82091f4a18f42f7919f07be0aca104c1c11c4a388c10482710f4508269a481c104023eac0cb8f990ac23e842ac8e3f1f461c947708f9b041208c68cf8f9e841316bc20183fb007a0e74824832f06b21e3c29f9192840318cc13b82b88383065c7cc8559038218cc1508fab0ac2066c7d041c1838209d415a41c1832e3e6414d82011f4a1c94770805904123e841f881c11f5209447cd808704d608c2104c5590337019c0cd80ca840315640098fab0ac23e843f4819b805a0e220cbc559022106260e1820281db09d4076415d830e058208cc00b0285044e0c983d680e304447128e231f3a01c41c69243016f09fc10440719cca3e9c1d0934900660cac19b833f1f3e) (ReplayFast.packedGroup 6 0x3c322dfc513084d08e611c8e728b7b391c0c345b59792377224cc499134d16ce18491068b13335468c83551a71138e27284e319dd161e905873526e9161626e84d91469160e17289128b034b5426d92f08497231408b892081fb00fc069824b017f03f40b880be8aff03d421642cb977a261a15cc2cb057115f661783288adf10ec21e93d08ad30a24087436f8a4a0dba08dc01b023515761cf83911e05156e18d8275257d14f650f84d118b114ee1c4909a8a5718342c1450f8e8e428a0e5c1cb03ae00d2285c0cf1fc914264d488c7022e248a27bca2709b6134c51644f594f642e48a383ec89d3488c22c44c781d601d2242c65d0caa198c3349350890719f433b8c2689034f1c1d142b78a660ada1d9c273076508d6171823488ff19c484c429381a60a4a03cc53f00f1028e29f80a280f73b1403d447d8d7e055223cc5d90bf1119e351913488cb173c6e6413d82fa04f2220c177029110d604191ce885310e4365442587fa305a211d2090d691076346925a88330b149e744178b6a1cea204caa915fd0fe619b834108b10fde6748cfb09ce33c2072c0e50d850f7e9a3930e87b3014c90243d78316068204ec18f0139027e18580c524262ecc081809e80eb01d45b48399072a0e447b6407580ea0f5c1cf839b1eed0f5e8a483a11ed101d603a914a87ab12c428d43d3880618a21dcd3c722f50ede2ed921087670dc428643af85562d021d3c5ed10010e066c4927686ff12c422a437d8bc248421bcc0bb06cd0dc62f08e2086b31494784434fa342114a198c68d23fd0cb633880e285fb1a0421884670f3e202a03ac07522cd0a062a1902105010b2e1658df70be637ea165c5e90bda37ca15ccdf91c02179c6ff42b78c16160c2e685d51c190a8629292771d7e39c2035c5ed00d50a6e5909399133d0a5e246810118650a0616082d284f315442d242738ba63882138c2c30fcd094e3e18e7084a3463c3a586470a8507b60f481ed0bb6393211ac2e71219011e0c1808d1d4a09c4970804704e20a0c35f8183030e023412884ff0cde19c4354867316f608d41f64251808e061c0c186710d5219cc08186bf0506484c18586f525620efa023c27104a20a0c35f81831d4a061c0818b11011a0c7c184850323d6094c7108695008e19ac2358d4b0a4109c635f84ff030e436475286bf0306061c58882710186179461291f522c2174c2158521092646ea138c0c30d7e19b4764825322c2165c2ea82290651094e35f91a5021a1872023ca8f06f2011c316862f01ed09467a98afa849f019c5df400387f6000a123cf6d07963daa0fbc54b20fd06ee0dd81f715a508d602a92b106d108c649582e712b9082602291c08407007c017813083f709fc18b41f7958206ec1a88ac68383049c0908a8e8377474456041b99182268c08b891c815b039405641b590ea4e2a0cdc3f91d3501360c1804d0301065e029804f030905d6115937482a7041c94d414b8b661d9418041498206058209ec0e5027701340544119808a0e32089c64d0cae4632088c033047e091413e917c821f093c2a1410d8d463902085c605019504261b0845881e319f449940df89b2336a06ec4db1471033626c8d24817700c4010812e81730f541e040b389c6368a058cd8f09ce369a047cdab1b26372a043c66f10a501f61b9856880eb2da41ce8f7880e714cc29785a080e3176c2f0842a80d71494425405f869636ba02dc439195101661a58548805312e422a401385460ca2008ca5709b635b2007c5d30bc21432006d2ff2621002e07480a6800f040c74a400581be0dc2001c32f1d1d000600280030002002c1358f9b000e3e540c38ec2800f01f47c982dd000209ac7cd800704ce3e7400687251dc2033471d803d03763e7a006c7251dc2004c09e40038002001c0788f9d04ca3e6c1348fab04ce4b147cc400180fa3e4c00380cd0e4a3b8400080bb001a000c02d8e9c801b017c7ce87251dc2083c0148f9880070004392805f000e03dc0068fa31f2e01647d0807d1f263b840358f9900061b743818ed51c1238fc22e855900221f92006c07d1f261c941fd83f90019000e7cb806b1f3201f47c987251dc2017c0038f9d000201647d080cd00da003c0018f9f233e14ac2ac845d0276472c3f2406b800201647d08007018a42da014c0290001017e00080bb00fa3e4c00380cd0e4a3b8407a8fa500b74b0402c8fa10e4a3b841f983f51f523eac2c3807080b301f47c9872507e20ffc1fe8fa5001b3eac0068fa8805306e400380c50416080c85b857526763e82009c20b24490006000800580263e62000c07d1f26001c06687251dc200a419080010dba1b8c02c871b1f2e062c6e2922e8003082400380cd0e4a3b84036805f0002001202cced50e0601f47c980070e4a3b8400581a502924674058402980523e74104807d1f26001c3928ee100b600140c9818b1f523e5c74e805f0dba1b9c76a879300b23e849488ea51f550166003807d1f26062c7cb8e9d03263ea40c78f950412030c06087251dc2002c7128e230c6a01640358f9f021a188408480dc80d7015c19b8035036a470c0fc847f0ab213ca02cc00700fa3e4c0c58f971d3a064c7d487251dc20e741d080591f3d017e003807d1f26062c7cb8e9d03263ea406687251dc214ec03a8f9f00be0e847d080599da23e9a002c0291f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ca391c67302191c86115814a8e3b17848e6471b84263d0a389c2e317151c262ec91cc8e0f3fe400c85d9083e49448fb86bf0c7d1bee48786f785ca24aa09ac13517a5171635085fa80d31a84373402781be009c2e28c5b19be336c5f586c3162e01a49d58cdc80d30b0c8198f2d19b2338421b80688d93174c78245c581be009c36485c50d6a133458c8bef05861bb47968cf68ddb08ac18087630f6e3fda034c6890a4e08ac03446c9804e037c361c6a10d7319b48c640dd899a03722a5c54b1fed009e06f802719b6339435c92eb17011ae63508c5b19ca337c8418b1717d61a8435c806319c11ae616185270456052c18084cb0bca1d8c66e8e310caa10dc66c40279f76009c00c84cd111a2fbc1758ac509a6136c6788a3911460aac6884027846633940138c8e8467133467c823319211ad62668cf28a97152c3de424384f61a841218c9924c9058e3f5816308c91956161867d0f9d18be00c8d111abe2d022fbc01911421794141928f15c517be01793a88b8b133462e45c380323444155857c8b7b14cc30585cc8a2f170c71840df81be33442668cce877f13742688cd081bf133c06f43478ba23882185cce5068e34220a8c01902a1091e00c93d084670ba45f741638a720efa09ac2e516e5032630588a081870d6c22940678616058a032c019024e2e92030c95d130e009e174892a804b091c7764019803220bc030903321a9008e73f818480330064030862f00c247fc346865b2366006422985550d6a17da00cd0d51046018400c86b90d690066033813500c20324336922d01860064012851703d608cc40a85bd004e0184336922d004600640d4813115ea1bb42f08065108a1044413451780c248b41b2c5531d910326030802723fe19b491680c90b2e087c19487070a2a1aac5a2904f0e121c7209ac067004e008c00c865d05ae04c40d485bc80cf11742f7806100ce008c00c90d5026a208c32a8fef0a2e1a342e28365219a41121b2c0610cda48b428c83650d8519560308027245a006476481a911462cec8688e568a2f018474691ff0032008c09a866d245a030c0128fef0d86145c85e86550b3a08cc0f746b3872643da2f7c5ef0926436c03045ef8926009c030866d004600648ff865b0cba17140d485ef05ae04c422985550d661bdc8d646b3804e17bc0308493004617140d4801923fe197416b81310cb6114c2aa868d2366167c2fb46358a521aca2fbc83d109220ec75688448bdf009c24985c5035201848ff865b1c2e008c00c812f06fe20ac41784971045171601385bd246e42f22dec0270652087c3644061804e171491680c30bde19c403081a90d5636b409585bd18a9018641b884700c2009c2fb82ad050a211441190dd094e18a43ee87f50d3619f440e436586ca1aaa2f7c82b099a20ca2e2c81109a220ca28bc0c30a3206ba030c061004e228c86a4061908e018437d80230032145c09785ef21a9145e41584db102101860308713004e17dc19485190a2e3a8491686730d56228c0ee86350e36171238ec833099e209a389c0610ce648b43bc40638ba62bd2030c6fb004e018c86a80610bde228c31a45ef9ffa205440c871b245a17ba030c6fb102a211c03190d5004e48b4011801900c2124c29081a9025e2bd42a987130e37208c24f882e8e273f041ba8efd0b41018603190d5004e48b4011801900c2494428d812f095617be57a81dd0b8b208c2f787f3231e20ec2e28ff706a621042e9882680c34354013806700c2008c00c88a3025e0ca40ee8515104601d41a585c5903a171441d4707804e008c00c871280c7018c013802300321c1c389c8a30261018e031870780ce018425d87071045018e411806700c2018c383ce8d00e9018e01388a300c63fbc74686c280c7009c033806305ae0ca4334865d13de12da361c06700c243c4821903d07263c1a032c6c300ca018487586fd84223d8237dc20b0bef48b400c80250bee1aac2a985ab0def48b400c8025217a17ec0f545ef8bde1a6a37ad0a121ca3f4c87590e9008643ba364c027245a03240618019004a2bd4194825b0d920ad2376d22d0192030c00c86ab04b60ad456f82948dd3043428646e78bb22bd2365c68106491b2656f81ea8d870194030861b8426186a35dc39321ad1ae69168d328d6b48b42cf8019004a327c0f546a98456469a32acaeb004d194609584588c9b17cc3e646478bce4e3a31bc12b08b5009e4108027108e0ba440e463590a2134444e463388621a142928355088d009e06480270639150629283730a82393c7384027903a432c2ce883b2366432c2ce85971046019c0328063004e006486a9033096243341b4882b06aa4412317c4b121a9186e1068f488c0b3d6c8918f628bff0cc42d245fb8bb62bd22fcc5e70c4517d602a93928bdf19ec33e88768bd7085c817448584f612122e2c67d1da51236349919f091905ae0b5817102da408a0b5c00102d63f421fac3f51e15152e39e8cba87f70fd420083fb22e109b613684d3276d09b66d384cd1acd09a667f84cb19e90996132913904da443a132c26504d24482044c08301123f0a18dcdf50635000e1e38002890719ec2414425810a109205fd06d20f616bc83a403f81a600fc05f41f78a9607dc7d983d121150fc61f883f507de45922e1c51d2642146a2e0c49f136d062e38e8f230316) (ReplayFast.packedGroup 6 0x6140c081a904d20fdc67b853316361f5c2e385d30279207601189888fcb24ac3e789450256008c3f2849310331fd422a47e58cfa1a6c3f987610dfe0ba46498b3f098232423ebc1d50b551f3e4bb84cd12f51f2e67384cd19f51cae0d48fe90f9d0abe351806282df136c67241358d461c12013c60d0195008e0118135004e1a8498691b302de12c441b416f855e0c440b74655838e09120b7c6a1004e008c09a82af0b3e4c343e58671021a071439586a1076e23cc487816f05c619545f7416f955a2a745628ac315962afc160868902dd1cae3958ac68f9704ac62a91b3089a2062157c135004e071438387cb1092207409a8023004e1a8416282af0dd21f943eb91e290af01148e448498046207401386712615207609a82af0fd2009c0e281348fd313ec40741638c06173c0b147cb8046167c09a4707903a25721d8c4fb1cf50abe01380dd0269090e15791fc82df08ac2938fe707621f2c938925c826b261c0308311026a05bc0b48023004e1a84196883682df008c09a802702de192c3508bf1065a21220b7c243026b25144bf813502dd192e172890e82df009c338802320761a84071810d12f619c46e38bed02de195432584d1146d192e16184370e0e053c4c185270456192a383ca33147a0ec4293822b24b919562678be882df133c58a4135804e19c401180611b8e40ec4bf870702de043409a86f717062bf45bf8b85123e2d9421b8fe70a4e19543e5416f8d4217ec33880e3035204ac3f4816e8dd30edc374485380ae1cfa374c6710dd121463f291e290971a841db484989aa2fa2121c023004e090c459464ba47a192a121c6710d4204ac39185fb0d5614342ec85f5097210e422c92231041058e1218162908f1ecc3e393bc908b10e43d8483d907a28fa41dc83b116521062678a32907f20fc51d84cb147120fe26b897c804720ec011483d89a233e241dc4d112f5008e01188b2906f20dc26e84d719a520de51d84d5146511ee22c843d087607840e8803486c3178c8e6402380460c441b0413d8352069409e84b915a23ce21e4c455087a4aa21b0c3c90d42008c1b0847b0d7223cc7968329050a25144bf854b130511ee1b086a100460f2435c847a905f2354487881185c624aa1e4c027105e0f24091881116ed03de07b87a69023009c41783c90252008c350867126e21aaa1e4c02303522042012c02521a60f241e88ef09067484c0c0482f804e0d842fa84b11021206635086710d56116440c882b830e01449b8481988b2488c33892a9034a1a84725447b834a209a1b0c02700460d8423d88191056060c09192129057009c0118361034a19c438e8827a0b21e9a40cc02306c2028404587a68fff02843d3447b8d4219c4355936308f611641f1880b030d11ee35086710d561ffc21e92a907c611ea3ffc1a9198a06041f191a308b10d863508023004e19c435583610ffe178c4138123103204a435086710d5604f49b848278bea12e435086710d5610e422c92031043484c9ca45f588aa116c21e843b242617d240cc82516ee202e0d287a68fff008c412862e88f71164413845a86c3008c01387ff06c2196c0b78123025206a440c86bd24a105be3508cc508b211ec5689251018a05ba1b0c80b0d4219c435585e303520d8409181291042484c22781831c3e1482410cfe902a21a8418980990cd60b3c7f4815110421afc75148218352494440cce1f16ed202e09583619fd21a84189816f06c11ffe01380230d4219c435592b304ba228a011c95d004e19c4011880b0766208440c87fe9043008c9b980269017202c4104827887212e2411c35b00692086011802726e6474a011c95d00462076487881985c224aa40ad18b06cd202e01380dd896246ca011c023004e19c4350812b0d56202c9ae91a301ba20464be84d512e9203e3458e7a901704ac258837f08b610ec02b836707c6468c0c245f58bea0d9a011d1d3004e04ac01182d71cfe4d723ffcb8709aa2dfa3fbc05705291fd60958c3e8047008c8e947eb859e08220b7c6710d564d8c0b787770fd332f40c047e79c0e412a1b0c7b70eee27dc065416f88aa116428a818703020f8c02891b12425008e01383610d4219c4355812b062e03140118c3f08aa116428a816f030d008e095867105ae38f40114361804e04ac16b865d1cf5037609584591fc24f5c1b0878905ad009e013831101b908ce11988b28fcb49140b040dd81ba25da3f0c5db21f515a629280950ad116162c28cce8faf180c1ecc4fb25b9006600c83d88adf00642b741cb8032072a2bec0190af91f3e00c8e5282a700640a947b780322b8a3dac019151d1ec600c8abc838300640e0410b8032042a3d6c019254d1eae00c8e768f530064545402b803200aa3d3c0191a211e8e00c8c2e8f3f006455844a38032128a3c7c019175d1e3600c92e48f1300645ca478780322dea3c1c01925c11dee00c91b48ef30064742429d80320a72363c0190d8d1dde00c8a828ee3006473a476980322bea0b3c01902cd1d9600c91f68e9700648ca47418032465a065c019019500d600c80348e7f00648c1473d89f61b0239ac7c11e111cc63e487c08d6b447408680a28467045c48740dd8466037228bc01909f212bc28b42338466009c35a866d0e621cce1b8827300f11cc6266872f89b23342395cbf305c62e22394c4db09b2)) (q (ReplayFast.packedGroup 6 0x12e40118c170cfa1a6c3f98761062207c42e186a115ea178c2638baf20e20b6c18085f7933e2522263c97b0ade030c084442f8bd610bc51582c50d220c546fa80cb0d4219cc10480230d3247342f18787098e17dc50a812b0eee02840c344c7896e315c26385208bef008c2f5842f1456309433e869b0ff21b6445885f708b522c6174896509a222c2515c50d145528c633493d70211287e7f08b8d06b63152217c5eb004630942178a1f145f24cc514c4cd125d287e33e869b0fe62fac266894d13861bac5f68b368c230ba44e184cd194910be2f58b290ce610bc50a8fe1025615bc22d91cd08b2178c1f183dd030e14543084a1592661344456453d942a1344615442f8bd62ca40118c250cfa1a6c3fc86d9085e17dc29e867d0d361fcc1748a2f0a4e25942688a29143e10dc13845f78ce63f84095856f0bee473422c85150bc60f8c0c3442f88b610bc29ec2e91462134465b442f8cfa1a6c3f982e9145e149c6d7834b08a610bc138853c945f28bc2688cb2984b127c49882e912c52ca60118699182e12e4594867a978b303c2698c368cf72efc557867d0d361fcc8c787610cf64d0c44f913317892ca6515883d9fc204ac41e45eb89ee41dc18885c3104e0aac19481a50e4e13dc34890770d3210e44bd86670592091c1c28b290bd513de34886a1184a13dc6178c57058a37d4348831509f21a8433991cd0bc61e1c28f86c724f9315e162867303b60122617c50d0e4d13de6128e330d221a6425d84f726d22e2e5c68031070a2e2a614c385170d309621c8673184a3f840958459171a1a841ad9152984b40ec5154109858e2274084878894572e545154c17894e21aa601c2e912d92ffe1748c9497db1d848994beb8cfa1a6c3f9876117d34bcc4a4913324f12f161748c56975f2abc5d793070456267a5d7cbaf0456319c2658c68977f4c642698c2897674c5c6b24bafa68a35a25d2c9ab09b623224bdc6910d4215bc33982d70cd6076c4bd4b9585d222b426b8934952f06a454b8cc49713272c26b88be965311f499b4a8b970e0b5c0ed8b889137226c4d048a19afe2ca48998c6a8c23228430887b694d329a449e4a7595160aee12c82ba94d30bac4734a5582860cd421e8454944713444e249fb943629d44fd91331445291652284dd1a45126624c89b68c93192452a84d71ad5192626984db14d10f362f48dea813743a47a090e5079a026a224c5db1475068e0d184490c92425a5a5d3091a2e133c6ac47838f4e06943c1467b85d22f1465f46798cf219ea058c0b109ca365a512cb4b18fa44cc6f34851944a0ba45bd45b3858a214209bc5b3026e0b5a5c6c1db039a01925c5c43f18652e260a98296970f19a41648c3280cb1e2403282d694b7259c26989609427284c26b8a5a944b4b4c26d8a2495fb2bf41748b83925e136c4564afd8d32157c26d896089ef13dc1748afd181a135c5064b819f5a24b25bfc2d7248a49aa509ca0b09aa284a5bdcb7b17fe13745064b7b89b613645054b7785861c8233dc67b0cfa30825b9c2e912d52dbe26784d51b4d2da633785d7239a079a5b0c2e512712d0622091e294c324f4174896e948f2d0452384cf14c12d0626e84d11a4d2c8625389d0963324f41728920908b19c44224b1791a60ba44674b1589ba13446004a9f919e0b9446649f193e2137454f4b0f8f122bfe44e82d694b713746014a4594b6133c5224afd89b64bba57dc65715e92b8e9208cc895a70ba44b44ab19562303a568cd7309a63742560cc0f09b6285255ec4a513412ac62668c2a955f4f0c8704a8f820a04c2545c04f00a6061a541c4f90a3d299e33785dd2399073e21e81ce83bf134c67141cf83be073c01a4a57899a1364693416782ce148251ed0011f1a42546df90c494774b5c130453b8a6214ea51ccdf115bd025645f8993012a23fa51bc6a50dcd28d60198a33804207aa516c01d0155289e4ec89bf13be32b44c94a09887212424fbc73f0cd52276096889c933f13342698c7092f704943da46198c3211524a2c5030a3d240e42f8aea913b049401a489b89b6133452d4889896e1caa43bc4d509a6345a37dccc71c8a33221e9cb45058a07340ed81d50ce61a940a983d30f620704299812510c10f4e0a9931c80c7018c37d42b1971a0b9415843bf8cee1cac4518493050a1a6c06fcb3f0ff2138436c83d324a1018e4c2897f103a19dc03183251305018e41d86a501be22cc03183be81bf20ec339827301bd21d621f87b090db06ac431c2ab065105e60bc87f090c30b140ed91e3168a210608181308e530efc4208a388b0b1ca42c240df968a04ac06f485d8d4a2bd241ec56f08a920ee09e883b107905be0b78a3e907704f441d8d05099633e241dc0610046192a09ec13d1075212645984db12ed206691481ae8fcb282426d8bea869f10e41a747cd89560dd21a7cffd09560d3a24ec41f0a4104f601180610c961f34495897d093a24ac172813d0f9a19c40868023131219dc4bf890f1306017c62a47cd8046018432593ab12f9192e92488a2893b124c24e8b1b0256192a2fac3f709ca13b4675445b825620621e4c0a5030509a611587cc827b261c37d883b12561f3c09589450fca04f4249845508b617d41e4866107c62bd209ec9850cfa04ac011869b0fe61d8440e928923122cfc92986ff22fe17942608147044a) (q (ReplayFast.packedGroup 6 0x19cc98585c5063110a602f8bbf00be2e840bc81dd01120d2c21481d50cf21e6690589388cf31fcc3fc918f0db23ac43bd8be08853017c5d081790cf214347f0812b171a10a40ed80310da3484c6ab467981120d2c0ee884b126e4ddc6d7465181462ac202fc05f1805092e12589a680bf017c326c1dd1741191e20a85f880bf2b4c33e86470d361fcc02f918f113e018a2c3c22b0b0d191e323865100bd191e569805f0df62e840bc86470cfa028c1748b7311e2250c4b9822b0c99191e03482e90c8d19462228afc8c8f13644af405f9b3a2e84174867d05b22b4c323855f1962017c3e6464780be022216cc2d90da224ea16cc6510da22e840bc86790d361fe43e286d905b21bec2cd87e70c8e29842f589388df707545d042d9974205e433c869b0fe21e643fc87c50fe6463c36882d90d3212dc37d81d50fca24bc44f8c1f188610c426c9207180a138496f8bc48fcb1fd43f246fb8cf2018c37d86eb125d191e5fa8b050c8e2fe23fac13d01462fca3f3cc231842191c584477b988e2c2c3238c428da30ba4328cbdb0d361fcc8c78ba102f219445f181dd1ca22f82328d18f16e607747288ad28a6f2c5450584cf14210226044865085b314dc33c869b0fe6463c34c82d900c22e8462a81dd0da20d2c2a48ad28da30b6429b86790d361fe43e287f3231e022409581dd08b20d2c27987e70da224ec7588c1f0df60dcc646832d180a133c61546d198863ac462542d98a6e285434c80610cf21a6c3f887f90f8a0ba45b9896d12c614a41b9856705b21b4421b89648abf1a642af477789a2245a396ca1b141e17ac50b46fb988e310c62285eb183d1ba61c6834108a5042633481088a7714b429d42438bb2090a031c69900c5192635286e8827b1a6409e46358622209a242c41f274902267f0856e810b02140444307860e1212312c283232106366fa878c800b06340024611a4be49922f5c6850c6914de0bc8ba08a4713445c844f7866a34a40a144bf92c212944ae417983aa05e20dac6950cce06d43c4449986aa0d4c4c5442f8d221a8421741798b2205e2214c56f27ae2e320bcc59502f10f4e26e898c8637127c4b142cd8a6e2bfa02cc05918a905e60bc8699059a2ea4214831b09321a6c3f9876114c20f4c430888909ed0f4e26f84d309b6112c44489fa863710a40bc82cd17521a6425f907707a6148c031831b0d361fcc3b084df09b6192c4fd4523a0ee1a543248b8d00660e1425d8a8a89ef143432444df91423052214c4df085113060a491e2885310a425f907702f20b345d484c10d361fcc3b084f70256288c4fd44f78ade0b5c33182c915ea148c1234429897e41dc2b78179059a2ea434c83d300c610a4590869b0fe61d8422584d509ae27ec0958c55171a0d2c9eb8ed31a75130634c85c1027912fe0bc8a6088972d1c6ee8c3d226631ea166c2cd20ee170c0bc89c509962742166c179097e0b34266844a897f13dc0bc85eb097e0b142608b448bd719cc7f0812b171a1fd48e68523a7ae178a25fd055097e1a6c22587f309a21d844fd44bf8b82008a225c887197110be3da89f6805304ac3fa8028877f37d41628b45024a211218dc4a5134d0c1629a92ba85b7031c18d41b5870a162a0bcc1b50d32018c16d8305085e0b1425f844b02f20efc16b8861098313048f1417989061a6c29181791275148e2418c0302f21a6a225c69900c612fc26f84b708961cac43044df858a0b5c8f1812b098304940b044bf858a37d434c8493082e127c4dd89b1136a149c2f48f15131a15bc16b84530c3207340928822885f1a640318483085e1a6c3f98761097e137c1df92530a46130450c45239442134463a44c18dfe2cfc26089c289bf494c263cc03127512fe241842f13d234ac4ef442f893e26ec4a5893111f226c44da82c3045617a4293814a860b0b6c34c8063036a2ef425c8305085e494c9a1442f885e12fc262c5231bc112fe241869b0fe6463c44f89aa885f35dc2698dd4860b0c1425f90770ade1154095842e897f120c34d87f1230e494c49d82e919822a146574305860a41dc2b7845308aa04ac0928a4b06b6091a182c48315c634ac9e241b5836a1a6403182db085212fc182444b8896306462484db01462872225cad301462e92182c4c709be0c141df92530896136c461444b94a613446ae4305860a30642668c34860b19f434d87f3231e1d843e485eb0896227c6378b2d058608ac3968305098a358a2f5cd77099a36e226fc5eb11061fcc8c784df126e24ec44f892e89bf17ac44187f30c4a137c308462591061fc48c3867705d21bea2f5cae3128219f434d87f309be0ba466644df8ec2463c44f8be8898f129426f8abd0c4a24bc4a489ab045619f458944298d2a12ac21c8ffd0852114c0928297070a131c2f583188cf719cc12787b08bd719cc6fa877a898f41dc12341b58d2a1a640da84bb098e17ac83b8b8a8bd7131c28681b50d322d8c33d8062898f1c9c0dac1b5097f37d41e941b5887206d47f0812b18aa2e3416b93d71cfe4e520dac2db0d32018c0da842f94be494c53284cb09a229b20dac4390d2a19cc2498839094e2d7c58d8619126a23f44e789cb13aa0d2c09282970bd221f40da91a7070a12fc115877b12990b6e21790770b8617ac350869909720b6c57a85e3098e2efa16dc5eb085e41dc0a286990b86) (ReplayFast.packedGroup 6 0x784609894a905b20b42668834929719cc16b813124da0412398c58f244a1cc443447cb80461f2a434cb7f0cce0b1c519841c8e63096c3988c1305ad1cc60f0825b0d1a489433981310e6215b492581048e634ae432f8af48deb252c39846d390d23fda365cf43071e3d121bdd1190d961acc409826b05f61d641bd46cb9e923c6c7978f7713163e22205c023159a2b3c56186cb158d0b7e07c840b00462a745668acf158e0b7c192440b841a06ee369819b9ece16bc7a740438ce60b446518e091c22010c38b821304221bd47534043881603e450881bb033608343698ea71e52010c7b24a2ba1060d8a50dd225052a0f140108769083910a600d85a503c6154c0f284291436288e19390fb2499286e3398329142e47fc32b8ec8942f12d40d580a7143527ee77b8f211e663e2c7be8f9101aa1092424c06d10270844359c6b3073a0e5c87946b38d6643f201dcfd9073a3f5201cc03b00720002396ceed1de60e3c7774721a1be204c87443c79eae3e3c2d78f808667267c4fd432f9eb60e3c7ae419b9dd2083477540f99e7e3d1a00dc8490642285c436859d0b2e082c16881d510c2006c8ff91b309ee087c0ed822103e2197430a832905ae0ccc098831f071600c407c826306d201d4707842b24ae0f1c0cd840d01b20754430859d0b2e082c19082d105f61d5c3a182990e5a1c820cdc40b05f61d543a987750e06066c1c88a231e39066e7ba8f7b1e560cbc0cd4a23872244fc7c6401b942e006c28c923688173d447b985af1ed5006e50b886d08161ff450b840b0d3a21b42ce8597020e006c00e8021048d036e3c88bca80db0bec3ac86e300da142c06d8ff107263faa3c8c39d0eb70e4c843470b81a20682083c1d50ce6029c09882c9020e47cc10f807b0cd5102e3858a170642075443685050b3a082c33982d105ae198c83b821f03b6029c35585e3078e0f9c70487691bb2098c38b8a4b08151c5e51886f288171d0c16b82c903aa218410f816503e2088410b820b06420b4414982fb25161e443a184f704160c8450c8a2301aa102c14c87168e17285c10f83290a320c8410582d1149628ac385875b05f5292e3ab82fa9457285c19081d510da015c053820b05a228ac518c6e30eb20bea515c1d510c204dc0f887910b3a0d8c44a83c710da012c2cb84f30a0a082c1b4803300620ce409880b7043e1bcc2e1861514220fc4511c4f703aa21842ce8a1901aa106c4a5872094433d847978f5501fa3c1a50bc4b52366075450b4a1d8cc63b2250dc07b0d5528667718ee9233a3b92149d11917f60a4c7794a1790c2087c40c832894233e2c7bf85af1ea9283e7c38f63149a3e3a505cf0f1e6a467479146f38d5e142c3798000940f3704645838f1919218e6d08dc909da3802400c5e910011b6e045856f08b204b436d8863014d281622880f186b603c2501c9d3093626e2500c56f08a611541ad8125048d266e1af842689830b5c4cd84c10b4a1554654842713f70e2c03a44c185ae075410f8329098220624d0c68d0166335c0d7924c816719cc05948a183aa0b142608b44816737d41628b45059a2282047c0b3011d05562d9924d0a0206bc0aa80c5209d0b3633385350599266e1108b529297252c26d88b892972e0c218868913f6226a398c9ab13361b2c4d0472d929610c4398872d0d1227ea390c1d510c224bc4a482c30e41252e4d988f91262252c47fc5290bce2dda396c89f0f66136c3df872c9083136c26688ba8e63210447f89d70e6225424fdc52706aa111c26d82c3115d1cc639881748e43165c0ea89a311ee14a42f3872093ef08ac59549f589b61334531499f8afe26369438328811f36646f284ed011d02ce6c980b3011d262e135842491fb2d14162814911fa16ca4bdcd791ae23ab46c1495d86aa10c422348fd84ae0c32469c1d51187078c2d548b18ce61a941628b450a9a2286227866a90f3295c43c489996de34942658d2e91132444291c4cf122d12fe25f84dd0a45221e4438a05099a280a443c4db09a22e623e4d18f0f923ac49ce85b09083276c2f589d6907327d42688ae09047401c4ea47f59832136c50e47e791324c523f2c6db014e108429047998d322da2263cbb3262e2cc225fca01099e2812252c149061903c608482d680bf131c02f80f1097e24bc252892a897f03c402f8493142a116c5d040f185d203c425f805e8637143463440f185d20c6c5d081dd01e10c6e174831a8eef1ddc455431b92d21e6418d87cd20760d2c4b98eb10f660bac172918711a624340bc92c312d51e663cc805e8f8b093c5c3431b80be0c6c4ae479992ce129c4ae477b931a127c4ba46fb9172127c459467994620b5a204c58705b1017e02f8409155224a2204c05f08111946296847e8c9b12ec619458798aa3f841ae878e8a7b01fc53d8b53157110a60e982c5168a4cc40f2884088131a6420480f085b304ac3fb8c5481e30bac469405f80be24ec326805f174205e421480f105b21e643f9918f15fa1f341a58eb10a7910a602f80f1172a2f7c26b8a0681e32e840ee805f0cf21bec16c8ba108523acc0bc892f099a161c078869a8b0f19442c387f30ff2463c36c8ff70ef5161e5818be517c6161c5e846519d66194233cc05f05b22e8421486791d6624bc26c84cd180201a418c467985b22e8421486791d66017c2cd86508cf3)))) (q (q (ReplayFast.packedGroup 6 0x6c339810d003600140ee81db039a07540b7806d055e16120b7c36306d20ce42e9917d006214e42e5827d047d01b60b7838b06ee01d41c58347096e0ca400281d503b6006c25a82af015e073428a80b720ee21b434c81dd09ee082c1fb80cb06420b4417d87570e86098c13d8283061e04dc01b83d1052639b44fd403785f61d64371870b00da142c01b437b9e8a0e447a1416f800a165c00d859103b607340ea842506f6018c0b744258a660d8c1b483390ba61014018852b047f08fc0988b4486f70ddc00281d5039a076c2cb84b7003601d470485330d4619cc2b985770b9a2a3c7144377800a006c1bb82af10da10aa1bbc98d068f087c00242f980c6261a133c931128213b449941f39f124304848870d2289064609c8043212a443416e8a3c8273252c0f981391e623de477a8f631e3a3e340698267084904e61cb90b5211245ac89b8191027107ce8a18f87211e459c85f917504ce1abc21241a383463d241cf90f683470e841cd8f4283433d247ec86af1fc906761c591b30062050c03a91bf00863a1c84a82dd221900166cf80048317450c84790bf04ce020209ad1791a8e36142508de2800b006c339810d000a006c1628673168a014c0988103061a0d1c11e40d78ba22bd2068ce090ae62bca067cad523122b5a01ecf7122c63dea01bc03d05ba3eba002c005006e12dc2d5855303c6074c00d80730b520c9c20b80cf1c26171a067c5751316026e45484db11b100de00d8673006e47fc8d986590d1a0c7c8d68ebb04f6154c2e34037800a0c9c339803703c607942a98a16806f006c2d284b50356119c04d40058652006c75b8005096e16ac01b8555033a382403a888a800b00148d9924c800b09d409b84f70d323adc117801b0d460c8433982d1096a1a7428282af026a0ddc926922501a207942aa854d0b1e374c547838b234a001446a88b3130224ac0fa81a2800b0fdc067818b0e5a00145c080d703ea0bea068c5a50c1621a2002c71f086a0fdc067872d1e6e034406b81a106f60bec17c871505ba07cc0028f1e815b01541b4401b803602b44818d9e868706ac3cf40ad8686006c3a287cf082e37c42c4867305a213dc8f08edf111a166c10b8861026e10a42ec862b015a219c41d488d8ce6006c2c483430e8a1f3c20b8df1136a3b7c44685d70bb218ac5bf85a7015a0d8c334865d0cce0b146519225107638244c588d91fda235a446c01b06861d1421487cf8b3e223a3a2c3430036176c214801b0bb60d0c57d91fe868726d42c4801b0c3e0c8416884b7096a1a642cf85930b321a7428a851909ee488450591e1111a2dfc2ec862b058a0b1c16a8343015a413c1c581eb04c600841e1836309e21d143e74a0b8ce6176c2e28e2110aa21ba4dac01b055a0a9c31c888d0852223e2cc91ff0cba2dfa446c4b70b3228745bf48859c16450a2c4c88505ae198c2c4801a910b006c57582d514de22145bf488b91aa261c175892a910b166425b8417147118ee31d924b0d55219e105832125ce17641b1871910ce21fe38582dd1d2e423a38cc7191e95219e78e86f985ba1be2298c053238619ac00c853103d5213e447888b10fe219c427888511191c6687c839d22111c2e1088ea905ea1d64371850b1fbe0e747f140db8aaa2122067c3f7019e0b7406d43d784d609bc7ac40d783161d4c3ab87030e321c2c50540cf87ee08441eb8ea9019e035c7e4458991ea0ca21e8cf5b1ec23d747b38eeb07a215842c441bb841a08440dd421381f2084c3904993a77633f21cac9931e920e547a2499387320e8487e498b931608341088f6293173d2c10990ec8eb71d6c7a5494b9e9643fc1cb9108841f40ac87790a71fba03f487140d981b2083c72f82988e8b1d144a5820d05f61d4c3ab87030e860a6406c80d31431252e75380bf05ba0be43a987031c32376c804474581f223f406c821305321d1417d48fda1ca0e4c87348f58c722bd2359c663193d0fde35983f690bf26d44e184ed13d1006e00d84f090934f7c1b4483587da0f0200dc01b0442367c00d482d80620084098475ba1f20e4c87f4731818a06ba271d2290859006e00d86cb0aa61a6427146f985ea3aa43a98f111cf23c9a37ac6e30a150f5e40982f50eb21b8c1eb8bcb1f7e1d6a1ebc7590dc61d5c38c87530e060f5c70c90cf1f7e427a365c6990b4205e42d545f590be3e1200dc01b13ea26a2104c5770411138e25b8429882e302a01bc5ab24b2432425b84171be1006e00d8d9f006d102e28c832887ef1b2c7a442df958a133c55f40438bea0fdc2718d06806f006c33984290d1a163c8ff84b5006e0ca40d5809b03c2010c2b5828305be2d1418f882d0f4d0b7e098923b0209026e5bf8667058a0b5450d40438642006c214868d006e48948ff84b5065214642c7867301362d1416b81370cd2198c3338307210638f4515804281370784346922523fe12d4194851525ba163c09880310136197c20e409b83c204c40188369244a09243398af5020a420c71e825711fa418c37a840b05be0844109809b1fa51bd637a8a4688fb3e2c88590c321261abc37c427784b62bd201bc321003610a439882770ae615d411782850d1a47fc25a858f05a211f441a82b506ee2dfc66b904d058a0b1c16a87f700460f040f5803711ea212401248f5928e264c2a588f4906b0c9c2b5868d04b6) (q (ReplayFast.packedGroup 6 0x7c62682d5007e010404b8aeb047615bc22985150882478c1568673039a076c43680a700f6146410b8595242218ac25880e3161e03fc0ee820b09ee187c282832105a2011436083f702720b7401d4097807e08ec0208005003e025c02b819b060e015c9f082950fca189a0cdc45104ae2f3c16b4097a44a0104002809708a6196c3308665087647fc9088adf0c56496c2d340978082007c01f8005189a0b54092823b09ee19cc258888b244a025c22784b102de12140cd807b15be14c42d3857707ee0a944f8822f85ba04e65e587910271066e9258639242102f63bd84dd0df502a61e386af05ea1d4c3ab8ed50e861df48059112807700ec05e83fb07160fc423e403b892602a401d885f167e27a201dc03b1422009407c83d70336038414c87490835066e0cd8f5e80770bd438587590dea00ea054c9e705ee1d743ac87930dc602a450880251a7a106c6328b1f01c2152a054c70b0a1600ea04bc63b0815010601f80050082015c11d8307007e08ec002801f0082015c117823f10da280405485e315ea2d5c04b807b064e320a11fc057045e19cc8d6422f88a20b5c11d86630f12281457a835d0bc50106002803f008208ba11dcdf5078908be229865b23fe198457a85530b56178c83b8a0081ff090412280c503190106002801f007e31340b78125025a19cc0aa84f7045e07740e98553244a38848e68af503e20f140b2924d1a1e2d446458dc116ae2f5c1478c85190e2c3c28a92970082035436280ff04d606dc19586ce845f12c40aa84f7189a113c16a83210ce60b442d585a10d96082c83b8217043e21b42e1832907ca14548f0807b0ae21104065878d086a098c41d8037007a218c0c5822f071e3d743108f7c845f3d6c3108f7283171cb47c58f6105263c6c20080d30a1d05be1178a7c82ab146411d8328827344f478b401f800a05bc0e681db02aa2bac0d780c1161e062c19e856f003e12e413e8df1065a38ac01f80af055a07743398595042e04e4011883b0d2e415a09cc1cd03b606bc0608b0f066e00c40a184fb02c204e20c5c00502de055457581af018215bc00f936e82df007c25c827d1be2055456f8155000a007c25c827d1be20cb401f8a35223e007c2d3803f000a055425c827d1be208fc16a88f506521cc422084fb23c6181c18f401f82aa167c0aa803f000a007c8ff85990cb6195c32e8a35261a0b5c0969230803f05542c9803f0b3228d41c68155007e16640b7800504ae1a7433982df004613f40218dfd003e16640c542df8b32095c34e8673140e0b7c00fc01f2386113c14a42df8b32095c0c5c1eb025a313201bc3f7102600da0b7c63d06521cc4715923b261905560aa816f03160b2e0ee85a0831705bc0aa85a882df05bc0aa800523fe46cc32d865d098220fa0b7c15502de087c25c83290e62185c1ec88a1103105be002803f0ce6062c0e981e502de155c1ae8e21078a2c3a0b7c18b02aa001401f84b90716267c0f281d30d3a154c2a688b102de0ca439884fb20bd05be117816f161e1cfc41a8348831716940aac18b000a05e40aa833120ee2804524419189fa06420c5c155031615541bb427d84fa0b2a0c5c155007e062c1bb81d3000a08fc096835b015e0b541988673131a0d1c1f280750596262c16f43e580f608221adc4531f7a1cfa1a3c52d0ce615ec2bc8075059637c4335873f1bea3ef4427418b82aa0cc401f800502de062c02b85ab060f074c1ae8b0e8317001401f816f02aa0cc411f812d0b56074c39f91e682df030406382b482ab00fc00286730972165c346858f04ae05bc194873102aa1b1c350818b22a50a961fb820d10263d745fd838f1eb505be002803f0972165c2c782570d1a08bc0c585e302dd095e02b84510529062e3398c4d025a113c0f5803323861a9c9ad409191be132c46e403f800a07540f1803f0122062c2ed92110cae487c2d3418b807e078c0ea85a4812300fc0e881e303aa1694045c2a70bb629bc39881af0d8e03cc130863f1c3a2e3a01fc005007e0244045818b054e176c53792f903561da431f418b83c207440488b0f06721cfc22984b111a5022e01f800503a207840488b0f0672062c153822f0115062e00281d103c2024458783390e7e114c1a383290d4e1092045c2a504b64de41e0403f83c207440028673031600fc80985db14de1cfc04592111c4206ac3318b5d14760b5c1ad84788117176c39881af0d8e03cc1308bd50c7e0c1c2b8403f83c600140ea803f08520dda01fc1d503c60ddc0c583e501161784213800503aa1a9c0f081e3023648941b38337059a097c12b855904920c8416884b908a21a6495c8b45134204dc3568023104611ec01f871714423bca23dc40f082a265201fc03f041a1bf201fd0291fb243ac01f90a48117074400286730d560ca43318bd505ae022c072835b86b622721f2c18b03c600140ea83e50d4e0ca4212847b1c6e16aa23dc005085312c42d5442583c2074433981af01820b3423d873f05aa114c335868d09710f960c581d1000a19cc21286ab065238843308bd50fa62d742298a3b0a320f92212c18b03a20d1c0f181d506ef0cc42d54347800a12e4194868d0e621b1c1308bd501662d7213ecbbd140508fe61f845683170a9c12d81e303aa16ac0b7d24b1d9101b60c59108800b17d4002401b8f1a384c3b485cc800b) (ReplayFast.packedGroup 6 0x1e1c841869d043e0124298834507cd029e7f08a0518a902660028673013206a445180af024e029c15d855313c902be45181a914ea3312053c005024e048403980170132228c7f481a9008619cc16a82bb13ca096c2f18151114612c434e821f114606a40c18b1113ca19ac12d8a35088502660028017096a04ac62a858726e60b5c911866315ea02640d28e472551026609582d70cc62bd44158c5480e7005c0028673097206a47f488a3096e04ac62a818700ae492c3558a051cad005e00b91ff0cae0d9400280170e5647fc32e82d702560a6c27b91b30662010c33985a50416085c10f832902ee05f403983b309c60e2c0c84073802e47fc02183310b4a197416b800520ee1dc410b872b02560a6c0398427033902568478e971e3902067f0812b01e101ce1b1811b0dc204ac4298454802f005c2aa8043000a1cac13e80811be216ac83b8a010e562bd42e980728103010c002801700da1544395827d181501b62d5883d06c5005e0028637010247e424a8df100da4324036801703ba222a00bc06d000a02048fc8043002e1644199401780da00140f1823b0f1e020403a83410c6e47e424a84f71be2010c190867305a216a4104857b0aee034416287190caa005c3d381a50652039c43f80971f0d005e8fc80168103001439580050c6e12546f88043084e4324036c0050e5600140368637082e37c457a85d3008601ce365800c80db0014021806d035247e46a5842a80db010c2138673000a18dc20b8df10d5616ac2d09077171a087c0ea83290bc60694036807505f101b629a80331c12006a021c06d008601cc2cc806d000a010c0398081096a0d8c451924b261902067f0812b140a0b5c2cf86b327c101ce00284b7097201cc7f08a0480e704ac0d4818116d2325c339922327c2485488e404380da001402191ff0b32195c32e930d05ae04ac1b1404380da00145b480730256010c22a4073800a2da4036841706c637c4373406d80da001462a84b50352228c93688f480db01b40028c550e560a6c6f885fb15be01cc2ca838a80e728d48e0406d800a3154395829b1be22bd42ec86731dbe001462a872b00ea2f32021c6610876015c1968366807f0b1401bc1492661007e4c28975082625f2002c5f50ce6007c0868004802f13f404b8b1d22e90016002801f007e00dc00b804320ee15bc22a803700ae00fc0ea8005003e005c02181dd20ee280405781cd161e0cdc19c80310ade16842ac84f7043e085c039820b0d460c8433982d105aa1eac21785710cea173472c832901321ca4282834b088a02fc053851b09c201b404080950ef610442e040959da62cfc4ef40819f163cbc78d8f4904de0202036c06d0742035c769809480db02f403640a79c1e0d2c05e8ed3012a029a04cc501013220da021c0730d4612e41578af510da07540ee811b240607343d4801a802f00dc02b803f0b3a001400f8f2d06ce0cac911811b02a215bc37084a30b2e13cc10586a30b5a0c840ea8217043e02bc19484f7002e47fc8d9865d05ae010c436801a817f02fc06ac0d501f103f60c783f481f30bec3a987570e061d0c50c8a0f17020e5416e811f1e36293479040d585f61d4c3ac87030dc6142c06b80d51f69035e1d083971fe503560d0919d1f8902fe1a584031c1e02fc17d87530eba1c0c3d08a19012a15243dd8781074a0ea4254845f08c63c7a05fc2fb0eba1d643d086e30a16029c1cc84a91fea11847d840a7a0023f6c7db82dd04cd010e280844100860266213809703220e5458e81f2802f488c34c867305a212c4228869d084e1cc45a2809902ca005a04bc47b13a210444c84017802e1c5c17d87550ea61dd43818a1914420fbc1e583b4806f007c01b8073007e00140ee85a120ee15bc2298005007e07340ed9077161e15bc2ac84f7043e085c0ee81d50416007c35183210ce60b4425c815515ea21b436d85c3065231343c582d5004e05241f283490b7646ac186843504c620ec09c83f705ba1c2c396803d0316064c1f980d509d500de002801f1e5a00fc2ce85970d460c840ea81db039a085c10f823b015e1cfc19484f7161e14e401b84528087010c05340378d3219cc16884b10d3a109c335838b058a20647098037004500fe00f8673021a007c351803f01ae16aa01fc03f000a007c35180971b15029e479892b12ea3ee4459403782720fdc01b82dd17021cb204bd2250d4614cc34683310b1e02cc2588a35083a182c020c819249900fe00f86a30baa078c100403b8c56406200fc005003e00fc33980410476025c0ed81cd055a21b42b78b0f014e01ec01d859f0b2a3b7c05f84550a360b5419d86bd0d2d02fe0208097055a076c01f801f10da029c03d80050ce608ec0cd8edf242218ac27b81cd161e00ec19c80e300622bac07f820b0c3e0c8416884510a2a2d140b287a70196098c29b80bf01f20b741078ef91e1a3c4c77180fd1e21083e16e803910be036483c40f990be083a05fc0f905ba02fc11f8e7c81f303e4390823f8d5e3a64379419b839a06362ca80b68077007c0028097007e21b411d856f03ba114c258803b031a20ea01dc09700820ab433981cd000a00fc11d856f03b6007c43680a700f6313416a84530b2a12c40ee803b259e066c335403b812e0104002803f047615bc00f886d08a61654258803b033718d434b403b800a))) (q (ReplayFast.packedGroup 6 0x1ce00b812b18aa4dcc16b805701020b2415d92a8807b33c42668cdc807300f401c40539ba20d546b5404186a60d5468a403d898e2ebc3b793430bd2469a01ccdd10b6a31ec5a386a91bb900d6039864c802f00d433182d70cae19840028017206600f40ea81e30b560a9c5378ec5035600e42d38573150e04ea01ec0350cc60b5c0b780d880732ad44f740358ce6010456f911d002e19cc02080e3006a00149f087cd23b900d600b80530652033c0d58041013a19cc071800525ae07740ea81cd03b603ec16b8153033600d476f878d002e0ca40d5820b019e027400287a70c3e40cc19082d1026e0c7c709883b050618fc2e7803906960d8c8cf80ff069e0354270803d241220148c787610a9224dc5138a24807b266426789c88073005c19481ab0416001419082d10f9a04c40838031070e00e403a83f70e5a1e2c1e880d3007903ee00280170ce6010407182d51ffa4772029c32700820a9c339801701c6001411d80fb23b9010600b80052066234c00b8005206608ec02083290356033c02982d70cd2197416489ef01fa48943b4811d03ca042207ec005206607741238073870a1682029c017008208ec002903305aa014c07e811d00e616a208ed0330b5503f60298329019e001481981dd039a054c2d080358d2a00d2020c0fd043e2d140204109836a16a207ec23b002e001416a8053043e0c9c07d8b7f00e640cc2d440fb8956059a020c017000a09d419382b5249a03d45414035806a27ba00bc0170d421a9402040d9a49601ea00bc017000a02be0e28726813b37d443883c4811706ec10940738ce602ba01ac67300a60b540e6856d0069005e3938017000a1b9c039808b013a16a41c280d8813b37d404e83c481b30b34084847e811701cc00b8005087219cc83b8a01140a11dc79e812500320b540224073802e1b9c03985a90dce001404585aa813b1784716408b96660b543284073802e1b9c165801720ee28045028005087201cc1668349077605e45354017802e00140e28a4080e70b3423f82c9048d005e5208017000a022c04e81dd0b42076c83b821705ae1e241648072813b022c00b82d5024a04b483b800503ba21142d0408b802e022c46182d7059208ec04e85a7194e1d2a04ec2d7059200142d581e50e964894039c14100e5022e16a8017118604940968005002e08ec42285a8802f005c153823b0ec9005e0028017038a1a3c2cc83630ce63b7c2cf85931c2e0ca43988207019e02745a282d7063e0b1c01180d1071211c451a86c10c06022a068c3f702720b7415288ce813b005c2c980050d1e167c19487310d8e16643398edf038a0b54101867316fe014c04585db10de098454786030de21892042c6950f6a162a041c057049d010e96386011c7d005e47a8016807f22a426888dc80730fdc11780388077068c38c403987ee00e41cb839d222a1fec8954039a2321fec5fd4017807e12ec2228329035e030471587310d8e187c002845d064219cc16880cf002e015c07f8adf0bf6043457a8b4505ae0f049f1883b1d6a04dc127820b0b2a1c7c76e862b007600e402186f30dba1b7c371870324c61d6404e82f505ba403407d811c808700e437986dd0dca4a043a3804320d641a452690648087010c1cb826501b241ca021d08721263b64845403b810a0b4401d86f91e9a3d2479280fd1e8100ee77c8f131cfa3b8c786819f1e21005e002803f097610e419487310ce6010c18f8693002e48940e1818c802f0014021803f09760ca4398831f0d26033c21c81af018238ac33980170b3620ec0ed91c3161e00ec041804480770fdc09c82dd1425005e0028043007e12ec1948731063e1a4c06781af018238ac01d84710c0e005a041c2d508b100ee21c849123d618fc2eb803b059a169a021c3290ce60b145a285fb021a2d0201ec3f702720b74385872d227600f404180d10316428c997832e807f0ca40d780c10e62001401f831f0d26033c021805702aa1f1416b41558d26353421c8125052e19ec2464043800a0ca4398803f019e04dc71586c70ce60b441ba8b6315be17ec0868af5107607c403a862b008616549198033016e219a021d2251316010a067cab51a520502021c8d5119e055404a403f865206bc0608e2b0e621b1c0028673058a0c445a28ab5007e1d040ee85d70a7648942aa863f0cd617940c080cf0086222c0b2820d0345010e02188d4819f262c0b680ce83031fb48e2848882db235446781f702ab0b7438c403f86522d14715867302aa07540e6810d007d05960b2816d073e0e84897416d9ec20e6c7ad4165910a3d8a0aac1550bb6173c2d94155968a014c00286730c7e169c2b58695077e2a3a0a4c7230a19047e4ed8355134d03fe2288d4c81f315b493340f180ae2122057c1d30a5a00d2000c2271dce0e4c1438001015e05b48074035993621d401a40d7a1ea40f41c9904281a30ff41f98f76817f0e741cb912a817b3c0478340afa03a0e4c80f40998d062002039c65d036a0e148f58a08808723a425388de802f16a456f85a6800b17d400280170132029c25a81a900862d1416b8e7f0301010e0028073002e026405384b51146010c99c85dd1445010e0028043002e026405384b5114609d4057825901ce087c15a40af800a005c0398099014e12d409388a31e5a09d416a81211fd206a433981831622) (q (ReplayFast.packedGroup 6 0x38c42c583171c1209ec2de40fb800a017c00d867314f103e629c86a10d22182c0228217251903666cd8b9280b3174c02c40d5894a072401b40ab9e6e433c1ce86ba80db00ac02892a8808704d40459154808332041158b4c8037001402080d90036010c18e8673021a4c2c51b80c5168a1a9456f8419156a4dcc002805f06c64ab42cf8edf042e24fc290851f092612dc23886b5013a3422030c0d518c9006e03080430082001406c81dd03aa4dcc35286730156017c03690331d920e2c28185e30e6618544d8897f137e27644ed89df13ae006c8b7406d857201b2055c043058a2d14020800501b2302433980ab04e62ee42158944815703640ee806120661682054c519277102565ff87e680570b2401586d080c3010400280f90b2e010c9b981d503ba018402f841701462772030c04100864dcc2cb80610e7501b64f589dd1352241c4b880a905f1018607c84830082010c16281db03ba07546fa8b8d26e6165c0028673082e12dc0308bb901f645f403680ab0856025207dc5e5231226ac76b89de81f3010433980430d4a37d41628b45171a076c090887481b301040218df526e62e340ea850d01b245f468940e3887e4bd206cc0051d3d03566038b1f2266350a060c5250ac6393c2a1403b8182134c2da8bc900761312068cd8113ee31b2060c0c11af649d2067ce711d7e44a2063d21326bd03066c38d7d1b0502a61468872813b08bc1fb40958442087c1f280748117022c6ba835106aa34f2045c35306aa3472020c0410071021635188a48107231c26889c68103017c5e040738cba30a2032c1c5149101060028043058a2d14092804080570b143c4811100550166351921080a70fdc09c82dd009324b426a89348087001418c404182c2390a01ec8bd09aa22d2015c66700561e2201dc5ed1bad00e64208d0c806b19fc1d3402b8776101200dc5e70799005e6a084dd14e500162fa8017003606a49368017000a006c45190331fd21d940158035010e16aa01ac6731fd2228c3b282750e560ad407a80e724a2331454b846b08e60b54298402b802e006c012c8a304ea3fa443680ca8037005c00d866305ae1a84352924d02fa036200dc01b0bf6078c00d8017000a19cc01292011c2e46342138363006a030406390771bea168c3f7802b104a00e4068936305aa03e201cc327006a3e0c00b4035802e0014012801b0ce61a3c01a81d50062008421f85a50f621ed41c282c5194618bc92681a50ed100d60e881e100c900963eb801b8036005c86485871a25006e00d80170292009498680171a160012012c017004a006c19480cf034a001411d8783063e20ec3bc876904fe00d416b86690cba00e425d848a80730b5c32e82bd0cd2033c0ca823b0f06315416c870f065a1c8c04193950b2a124c248814709c200e469f8b3f1bda2d346f4885b190100e602c87b30f76461c3d7803b0a22103c21180391a92149c9bb93268077108c4ea40398846351201ac0170652033c30f83210ce60b44095817d16c612ec39186e71dbe262c1b180750076025402182dd015224ea00dc0250476005c002801b05ae048409380390a1a054401a81270ce61a3c194866b02ee06f40a94039802e006c16b812702560484012823b000a19cc01a868f1c2e0ca402481a502fa10b476480390ee200642d2922508da02143d38854807310fc84e866b07ce14e42f140358ce616ac2d088751719006e01e82c50cce197415e8669004a08ec00b80050ce6006c2d585a51c2e0ca424981a50c22489421686350ed206d4651802100ae0db40278035007201cc4c9804100a6077a039c3c311aa022c4c14053809e0f9c0cb83ab028e014c7fb86d30f6617a43af830318c5014e2698ce0808334046818d0717e21a0c192403980724c5c020841509a626ac52789a48083047c2a487b30ebe03fa01cc9cb129e00e41f383ab0082014c1aa854901fa1ecc3dd87c70f020e8c31085b1139d014e6b481091add01066b58ddd168e08ac1b540359e5a065c0a38bcd01f6010443b84990069010601c8aed16860a2c6e84039808200d62a493c701c5006e01e82c7058a0b2432e8669004a08ec00b8005171a00d42cb8329034a033c3d3801b2756340c6838cfd1d5a33fa00dc66700e60cfc00d8039262e134c6cd841512f6293c4d54039898e00e40298355181a35a46b38d6f0d0e0c92039c65d0cd213fc248403d858a0b2400b812b18aa0204410402591ea08ec0398215050a005c0028673004a0b5c0908127043e07ac424857f037e16ac70b846f24ce169404285e50452069404e8023249a0ecc3e5803d03be330c272872f19b5027609c83f705ba2efa012c073058e0b5410f81eb0afe1fdc027811d07ce027446a810712ea25f401281df003e200c4bf409d80e6087c2bf82d50fee0b1c0f5804f07ce0854333809d06da0a1400285ab1c2e124c06a80e30efe1e048c787e30a92272c9078ad0823b085433382c505aa087c16381eb009e027451a8eb70dde3a0a084c5e90da5041e4bb897506ae25fa07ec5490f661eec3af8781074603fc20a80fd139e0dac43e894f04562d2207fc44b09a6137a07ec31b164a152c6b440fb81aa038c3bf8781231e1d843f1854901f6483c62386ff18fd03ee1818c7881c7025c1d140d5893221dc6b283511a59027600b85ab0b4a4ae411481a5030d) (ReplayFast.packedGroup 6 0x114a05ac691016900de2928036828f001c6cf4141800e4892061c43b018504e605f8e8a826b37d414e409f854e1122033c09f00cd04b6167908c824f007409492a881f3484c51692b281cb06a444040e381ca0ca2024c0f9009203e402080e2824b2db42698b6681f303e4020812501a2017c4518fe90e560a142498127127a04b448485c319d904b606a84bd1275049e02f872b0926228c142867d05ca248448789110d361044755400985460022092c79901f104865508b66823b40445528a94821f2a7c17582f11211042e283862281fb4d5448f40f9808214dc17284be81c70b9499a40d58d3246ba068c5d1151903362e88dee816302c42f6808e8083001402040838676020a05ac5330d9202d2063c5ef038502d63508533016a19aa05fc0070ce63b2a05acc990b7902be58380a995522f9a04ac007047902264238ff68107470c05a40818c1e032a039c005008901b602782ba80cb001c2044061800e212c2044045800e2c1c020c04105e64e7a020c007162d00de34381f51b223942015c6a1038e2d72014cadb09a62b8200dc52714b21cd200bc4cb13e5004649982e712c9001e339800700220b1400d8029060a37d45c6801b0052005c0ea8011058a19cc00383050d2237d435280d50a66041412340298ce60044352800700361a4416280171bea00a40e0866b024204ac085844303aa00dc008802b0a1900de00882c5000e19cc07c402b8ce6004416280070d221a9484680331bea16548e6831503ba03e499885e302f61e1c1f34029802e001c00d869100220b143528673005220b410191b90cd614cc0ea8036805319cc00380111bea0b1400d8017025a0494032842e802f2d14008c0070b2e005c04a800d002e0254008812b14d5004604a8029000e00ac020801110622e3416b84bb00e500460158095002201060b28028805707740ea801b0052025481d8a6b143e01840444029800e165c04a8017001a005c0148045002f005c0158a1f000a02540af402b812a020a00bc005000e006c07e8080800f00143398041000e40cc0369369171a005c35282c501c607540154017808201b40028017000e40cc9b48b8d004200c4019859f0b3a006c35091b300462bd405b880f08ea399418b80c5036610b48d480c707c6087c053c0a7013a24a2053c093064602aa036c041000e40cc05740078082029c5a281cd058a07546fa86a5002e19cc00d83150d1601b48f188430206091c3d5908d000e0ecc25240078f0e001c1f340a7802e02a4020859d000a19cc00d86a10b3e46cc345838b0046029c8c68af5101e02fc0938121028a12d40888513242622548f88183171a46a41f18033016e027410f88ef125224f41468092817f0014020801b002e02a48d980a70d160b5c16484b5022220ca054c03900360104345800502a5024e5fd808b817e0cba042c78707d101b63398085002d019601982468083006c0208069002d011604a8a6a808316845338017802e006a015c5390a19005e020801700562d1409081dd039a0b146fa8b8d26e619cc2cf814104421a943458045236602dc1b180230fce21e40668b4b013a394420185bf231e1b043ed8d348083005c0159373028d00ae00d81d50d4200ac33981630081010e2a786168083010404a8d210086077400b812b18aa018609c88208087010400b80950972116c69040418ce6005c8e6802b012a07740ed85e3008604ac0208e3109f2182431690590f6d01060f88363082e022c25b911b01a2010409a87b30ebe1364030404385ae355c164921280571a8c38280431a26005c095802a8087005c02190331d66051a021c01b002e19cc02187a5171a00cc0ea811c808707740368065012a40dc021406d8036005c33991cd0baa00ac09081270ba204340328335002e00141b180230b4246cc345838b042e08849098111030602a404980ab013a32544778939064624dc292810e80570b5c0ed802a80cb005c0958c551fc207740ea82d7244601b200bc01b00ca2d140e681db058a075401b801702a2129435286730d162a3c2dc86aa82a30b146fa86a50ce6049439f81510cd61a2c00d4017812a160404a816d0ce6019416281cd03aa2d1401b81dd021a291c52281551d5a005a0b6c67300ca0b140ed8df5039a1cfc35281d5168a00dc09281510cd60774086848e81830dcc06041559a92137453b406580ca006a045c08b061501960b68a4102da055404a806482db05540b2c0051c6501060208dec80870d8c01184950966109c0214155800a05543f4816482cf46044b34165812a29220b1c59d0b3e454a0aac039012a03745e04153a36612c41d841498b9e48420a3c095156504760b18e130239035606a936b0277080c01b4139887213a209bc1571cf504d62a38eb10a4a37ca098c4cf138d047632c84648223145473d4097a57a147a015d36300550256002809500be006c2ea8e2e803f025c00f409583ba0252085c33b228101ee31e807a8213042c2e34095812a001402f85cf1c5e006a066d24f099a033207dc5f9242e219204ac005021204449b980fb0129044608482c5003607346fa81db168a1a643398111024a10bc2d04111800a03ec42841098036001402f867301fe29e48e68095025602247f082d7240601b2083c4e1259503fe002855f09a22594174893281fb1a44305853303f6))))) (q (q (q (ReplayFast.packedGroup 6 0x14345d786a10b3e167401d8089098d079e1728bbe83bf001408e81df05e200320efc0b90492082c68987271e5a3b2428681df175e367c643417b9a2602e439385d30bb21774007934301b2131c2fb828b0a9502e60f287271a262abc05c817b001a018c263410b8bd2042c88b417b955e1c9c68981e51e5a02e436184c703ce164c0bd80d883cf344c0f287271e5a1ae436180a51d8a0a9c01d88908013165c2cf86150011079652d81e505c22efa0f2c11d000e078e01482e7177d06de341826882b708cc4bb413d892e440207fc66f01fe39541e4810306e2484a07fc0a50bbe19bc5ea86aa817319bc38e8555222202e40d492870b32079a05cce550792040c6a8921280ef24c446d807705ce00144b1409f8aaa0d8a03dc92105c225ba03bc8db05c62452018c451114d00b60ff831c8007008401680330d4a1a8c350869f00ee03fc1e78c850062332c18c922b16ba001464381b701f248643b48249190e380c10e85550b321cdc6458b690c9e000c04f40318d460084018803323ae128c50380b900f503fe01983cf2496008434f8c8516b6380c35086a30d4a00cc644820d01fe332c18c8b5d000a321c2d7921915ee2be41248621006a1f5207fce03190a197c32b86a10d460eac8eb84ef0b161584578407783f604f4010869f0d421a8c3528031006601dc41d8593040a321407f815b17e62fdc5fe8bf50be619fc70183ad242a321c5a882ff0dae1b4c2648bee82b71a94010869f0066081464286a102b62b2418c80050e25056e35286a10d4607d45658acf0be621540ad40ff97a62ab40fa8c5e80ef1a942cc8cf916d228fc07f8076827b1a8c35280210d3204f402f800503f62da403b81e513fd01de35086a324c2078c03b858d171d07ee0fd81f783ee1bdc4c341fb83e6001448781fb0b2e24ac17188d483f72614495898105c607ec40e859d11a907ee1718ead11aa16744bf41f783e6001448741f38e0e001c0f98231153907ce00381f305ce23520f9c00704622ada0f8c12b0cf1079617888d483c7175c12a83bd0c7d07860c38183020644b209bc68b026d01be037863e83bf14340f8415382a649da0edc1db160d07763f591c083b7001c85441d58ae60e2a0e8c5ef2385073e0e788f105220a2448241cf85160a244b741cd89da0bf20e4d15f1cf5071e4d38497136d05ae773816b072e089a05dc0bb071907064c489e306e626ea00ec02f003a07ba0dfc24b237a17b40dc41bd800e16920ddc22d2231010e02192dc82d705ac84f816b1e7640520d0c4e7034106d6255805a834b2a2493b41a3a69a141c93b40fb8d361fe436c80fa83431a049818ebf25d9013e02792f6833f030c0e78ca8833b17b48f4419b89460fa20bdcd130ede4d0c2f080a502f636a205dc0bb07f1035e2f38088817b035c05e40cf8a4a033a0cbc18d1f9906461a983b906dd063e44989d2831b3ae43d941798a4a111a0afc4110ee50486090864682b3139c150400b809e002a0a9cb4f1f9904869c685ea8213105452740ff829e318207ec4d7117500a601484cb099a2b72072c8d9099a237206fc4d711bd03568c7825126361522013c0271d01019e12987dc80c70014023c0ff008e018c45182a3021d018e77f84cb0109011e07f853f008e043c06a88a30e56325c436828509262c6406f891100ce12ac03180e508220c440844067808e019c06fd31f099e021206aceff008e4cca033d30102bd011e07f804701be019c395805909262c6407e9253032e035206fc67126460cb43848a7f021d0216177893280cf011c02c806701aa2c6429f80fd24a6018c2538efe80cf03fc02386710e66043c1d78826808f03fc03381a90e56124c042804725c6054c6ca8178810b03fc033872b0926228c14280851632035406f888282133aac95b406781fe019c0d286b1032204842ec81a102b21e9c06a9189167e13840c6818f0bca0424827418d81fe035433b853f0a1a03f409e86eb02bd048607f80670d6204840d285d323da0632090cb19032203f4090925301a9048607f80670d62202a033c0ff0336019c1a580d50322220c3f9918f0a9104764268b9a80cf047407f81210ba60fac0cd80d51632067c0c89189251217940d18533033a3a0403391ee83472d845db419f81fe066c926412182420476575811c8243048406a8b19032219dc44187f1230e391407e412181fe14341e281210ffe061a090c53f01fe068c9d0802f033d047608e84d3024106be1f3817d08b1068e188906e83370c440cd906e834317648f641598cae05620cec0270339067e91a8b3a833b3a0411b80ca810b03fc29f819d1fd2174c31a80c5014210849068cc5010a01541dd8368833b01e4959819b814218d20cbc63506220284959404783524b8c20f85d91fd24b9c3b480a1008d03e601992ae81cb03e4072415382a6043a0caca1505ca221a0a9c5d9083e054c973419389b62d9a07fc0ff142a0b943bb41918d320ac20c7c5d3061e46242f282430f5a1de42e4418d8ed21de4740412182420b9454840179072135c00b418b93f2183418e4181968a025416284a482f7100c527417995560bc454c41098b9e09ec08441778a4a4d020b7cfcb122505b646e8165899e235a0b1c0071631057e2c1892e81df03bc215415585560a7c82e80ca82a70c4480d834315d5054622a861906f2) (ReplayFast.packedGroup 6 0x3b2432f85a501f22154912841c813701d42f086c301360024764409b8cda0dc4361831881230694894407580ea024481988f8812302443ca88f6812312c42cb890111de0afc04887b31f9a0d2c71b40918d0a14943b588fa80df01bc2cf8075802e0b8c477406f8cda14fc16880450b2640cc2cf801700ee0b8c49c8d9f06e603e41c68c8d2239011602281f3000a20ba022c1f70b3e07ea01fc0070295005e00b88eb01ca011406e8090806b17cc2ec84b1083e4b7c3e484e12609005e0728045006a238400b803f11ce3ab447183310962237c26a8f2d11ad00fe00b86a30292039200bc0e5008a071446d803511c2239403a88d1007e164c00b806f11c500fe01a805b0d5a2a6c0728045038a239403a88d101364b6433688e10bc61ccc01f409b806a23842938045119e19b41b8809b11ae239c9518f1511a901d601a88e10a4e0394022805b1536071446d88cf0d0601d4465809b11ce39144028271086e237204dc593193e488415381450d9a3b1203ac8cf0d5a011401a88e1036e0364951859311c5016e072805b02da205c0f8405b8136001405488e91152016c01a84d711be12c42ff405b919e001446a88a9038a164c46d88e306e6016c475821501bd016e06e9221028a0e2c0d8913120c20b74863404591d200d402288e0806b07bc46e8165006a299c4754035812200d446d80af11ce1a0402d88d70bba235427a81a709620d7c061858f07122374471807509da100c0ce41a7806a23642c788db11aa125c05788e711c60dcc2f681cd11b9016e01a88db015e239c34088d50822016c0ce858f11c5016e27688dc806b024405788e701ca12ac02d903b11aa235c475841102ee23a42c7803511c505de34c81ee827b00140a5406f82da1494342855908ba19b42ec841f00de0f5446a88d901360dcc4ae8e21071605dc4688af50582052a037c41f0bb2205c270803f027a127410e81a711d61e7c361806e827b12c446c88d506aa04f43cd8fcc843b1ab433685d91c42107c8fc855a842b1ab4454845d09ba026c46b84b1083e190a00bc649002d00263518008808b1a64022419f9f7a067a06dc05701b501961db806484271664011420192fe06d640881b511a907d6222800c836b166c0fd41a58a4a17b440288071012463c3e186d91f9a39c41c7862282ef14f4646417588a600320b1c2d3057e24fa031c16314d1011603180448297016448d80d19112299c068411d808a01fe44480591236177487d80d080b30344444805900fd034606881e1008f04740e280471242052c0ba9381123105d60a58403023a140c1ea414b924a011c490814b02ea246a0a5c047124224940a5891d165e0e020a5c14b1d2224620a5c68d02ed0346068814b0b2e24720a5c0d1023a0714492867f121e011c490814b123210545be819c82970344487811d008e248449284b10296246c2cb891d034a196c3478453122a0d2c2a041a581a205de90f811c82df17b40bb938d0c45052e08e80d10962243c0238921124a206c0ba819f08222442068c90f023a248c0a5891b01a222242c8816f036a0692068c923008e24840a5891b266a03443bb41a5923a24540238921124a245c59781a516b1011e0238ae9008e24444878925015e246c100814b123a248c33f852506de07143d989150f7e0dcc2cf8567121207d446642019236052c2c9892282eb163c01a891c80b3052c491817504022464006936d00b2052c491890d123e24241098919121e135c45586c300f223b44858d1f22661d7c3ec421382960804491420f83ca08220a5c6990295082634c80448403037408e4175921e19b440d8175123a165c08e88cd041e0804488871d11da0a2c1048919082a18a43ed918f1fee3cb448f4209862612c43d187870a4105d6345820f02ea24441a9836f23fe1eec249878109aa2c9c48c9033122905d63368175042623b20bac20f04123cb448c8249123e05d448584d70a1a22aa104c20f1036145c48a90fb0ba6247c2f587c1231e227c10442138a461c74488420f924201fc2cf82011221082606e8912840304740f084d501ba24620ffc3591c9e3f320a5c53f03ca011207fc1d903c10346487866f0bba05bc0a587f90db203446f7891f0bd2299c49240d181fe23b49c78623121a10545338919124a03440d48433123d05be4878493093e05bc02d891482b7056c0dc8373164502be05780050b3616640f040af8b36166405741ef808a00140f0417582ea4a6432341e785ce00144b341e580c6328209dc415033903a60228063127d01c609d8b44809b060c02680e900e1078608789ed1245011602290a883bf29ec0f0407b80f624f20bdc4212419052e34d867d121101fe49080479212011c85482350b3e2332023c0470b3e011c2cc891b0b26247429289090d0e23340fa807f048617942b28a590f8101fe2c9922100fe321498640479246043c023859b1235047681a8912821700cc01081ee81b314a42f98b7681af081c34890ac81731afc30e407187c201c470f408988ee11b442b400d801a079201dc10b187100a611585e90602052c3b38641101a3912007c2c10dd9003605c82490e4e344c002811d0076174c2ec85dd001e05ec9a18baf01b2131c01481e7001a165c06b826c8077001408e803b03ce003201dc1df0052344c39380b904923cb476485972686)) (q (ReplayFast.packedGroup 6 0x2cc05585ed0bce0e2c0fd80ab01e2044407085610286040481c855d2089044670282170b4a374c57c40f183f603c40708217244103c616e856121123c5c1cf907c81c31d6c1bd839f073243ca059c33123663aea055c38b015645b48ae83931f1d02ae055914f07323dca055c391073e3df2044d1ff0cb602240ba80b30b32167c1a5813d00e20cc4055813d06620b8c49c40ab954e02ac57740b3866202cc13c808923fe195c908800c81670d2c044813d00e20cc48d98e170b3a02cc07084cb1b6103862a487bd0ea21ecc8c382d3057e30845428c4e816730e46e780ab857e45da044c13d05a247fc32b865b0e560224055837d010e0542055d1ff0cb602241bf845300aa1cac09e82d1025e022e017908081131cac198808b06621cac044408b89b6133452e408994a213446ad4071811201c48ff865d022a0b5c198808b037101c603891ff0cba045416b8e17015602cc070859f01122b641718b9681c3385c05980ab00e247fc32e811505ae196c8d98455172e3554070859d05c62b62070cd5312f202446a740b381560454059859f0b3a03840fd91ff0cba0b5c32d83312366385c1b980f106fe115c48c84fd16fa13cc24d916a81e30dcc5d38ba3173a4cfc150816f020e2462070c11523fe196c07080b30b3e07ec08a91ff0cb61154395859d0156197416b8675066246cc45b81bf018240b2059c0ab00e247fc32e811505ae196c22a814b05c62362055c0b3015502fe1aa8540816702cc21881f50e56111403891ff0cba045416b8675066246cc70b82bf022e0b8c00b859f0b3a22fc0df815b0a4a29c2059c1f50e56385c0558117117102ae8ff865d022a0b5c0a5407385c6239a038c0ab00e64104055808900e102ae044808b8e560032044c11517b101ce8ff81150cb611548ff865d022a0b5c5b384db00e501c60388a0c80e747fc32e82d713fa1cac0924071a3fe197408a82d70326045c49740618e56017a00dc92d126e24a42b488ee802b01cc00d800501ba0054003872500b6011403082b3039e036c045406180e6006c00280dd0d42420c64a800700b60b9c3f3401b800e005c0038015000a1a8400d82770565006e0598005000e0054055800d00c201cc038858f004610540028141028e0054350801b0c36073c8418426803701cc00d84ad00c201c42c78023082a00140a081470d16001c0e4808881730d5405c40b380e601c400d868b0d4202cc00640ab91ce02a649e82e712dd01c600a800700e21692044c13b1ec101c633980698d42389a030c073015221ac00a81bc803746cc0394015828e006c030800d003601a4039859900c20d8c00a84030b2646cc1098005000e19cc350903315ea0e2c8fa86392442051496e8515014d006e039801b02921a84039868b0b32006c8d98673001a11342e2806580ae04e200dc0730b2646cc05582c5011202ac03983150b263b745a2801b002a100c8d98213000a1a840388335013a019403980dd125d02ae00a840300e6164c8d982130d16001400380ab24423a2409b80a7022246cc09b81b1014d01c603991b3095e12b403840ab803601cc2c991b3000a001c1c584ad00b62584173892e803701cc2cc91b30b26084c3458005000e19cc35080ab0716467c732846d01124b742a78189058a3a242f2860300b6006c05c82e702bd02ae22280ab00e61a842cc80070bf603c2055c00700e6164c00a84030426488422280712066051404e8b8280e3001c0398593002a100c10992210b3200140d880ab22620a9474482c5030204d403840b981723d6c10890e48173083438d4015802a19cc3508ede802b01cc8d985930172399410980bf02ae001c9108147013a05942568599000a00520b2c14700e6084c8d980bf0b2602e47328157000e48842cc80050d42027403280dd002b24bc49b892906aa0052032c4b500ca06c40cc80aa811319cc35080890715057e1aa8936803725a4494896d003625aa05fc15f000a059c0af800703c601cc8d985990d161a8422685c500ae02fa0afc0730293166406e806906c5005603991b30b26084c00392210172399400a914908ba0dcc0a28ffb127102e6039868b000a4b74315885d1cf5005603991b30b26399430f80070d5a452491090f7002a456430180b8802b0ffc13785610bfa1f4496486d5070600540fe82e703f1038622a800c811740cc04591ff0d1a0e2c206860481170384045413ba1d6084400b40e1a066001c02d821101c228d48e0922511f9038600381d30b1e08141c588fc8117022c8198c89000e3d842898f6506ca28d492291c102862dc403b408ba066001c04581d50716163c2bd856d146a1072069c6af01c2034c77940df895a0032037c67f027500d601a815f129d00d60b280df02da052c4a68955018606744ad84d1099a22bc4a484b1034e254403781b712ae00d40a441b79fee463c3ed819d12b617a4527938f080647e44a141a799521984572406f80de030a0b2c16501bd06764a6819d02be253c06e80c282db001c002816d002d0676266894882db250c173892682cb3cb4061415f8996253206fc0df128d05262c9895281872564061892681bf133c4a640c385ca0bac0a58007002d02a649a859d002e02a40f3814a815324d404dc2e30b3a005a03ac35302bd01be03a806f0cda026c38e90330cda0dc429f82d10bc2) (q (ReplayFast.packedGroup 6 0xdcc1a9848106dd023e013800e80eb005404782cf071101be18881ab08ce209a023ca7b01d646a409391b6804f009c0248a67004d00de00a86a1025a495a013c01503c9006e00b80118036052c002803700220bac173809b002a0b6c5dc8319008e003c05489730b1e1a0c0fd8969064a25b4299818b012a073c013807512bd011e04d801506321a943398e27006e082c2d240378136001400882eb001e026c339801105ce011c4b4859312d600544b98045006e07144b0835500de04344b6403792d648e401b406f8be607fa023c01105d616640074011808e00440028230808f00445b2801b85e201ba008c0110a0a02ac356801b014a028c023401b841607bc00286730156004410580b3015e02d404f855509624dcc8ff868d235a24e445683b7146e006a05ac011016a48745c140b58e2202bc5a281410156001405986ad02563b244978553126e130c05c40b38d5a2d52057c00501561ab418c409f81b6420c04f40ab8156026e105810f013502ae00a8940802334dc00840a5841607ba04dc14b00df026c10582ed00de46cc17180a5125e12c499640a58622207c26984db126a22b445192b301ce1e9a037c06f01461414171892b001a0b8c2cc8937014625042c98939038a24c40d08191127624b4351930c80df028c17181fb128224f4037858f126e042449d84d51e5a24b2037c1fb01460b8c49e8941127201bc27289328147082c17682e3002224d401782e3096228a204dc2e3127d004649982e3027a0042047c68b0d4219b409f40898d0a030203cc6ad00f2167c00a80890a7e07a2045c63125b9022635687e100f101fe03c89c9002a01fc0688bb480ff01e44df809b126501f64e480791b6a1674573801500fa2eea03cc0792766272400a807e80f3022c4e4801500f2052c171893280f3272400a807916f22aec5ee82bf014501e649989c9002a267403c82bf0586022203cc07909a626f407290330b2e023a051c079193a165c65a8633195640cc006408f935a18cc4e0408b811e022a048c4b1005d023e4e486a1011e26f41be8bc2811f03744e4408b8116271433689c911f602444b2828d011e03744de40918cda01e401784b1095a26f44d6808f051623742cb89c1032204844c78f2d1385023e03c8415139218a43ed918f0e7203547fb8e51049a19a44e189c1044a02d2045c9c9002a052a044c31116e901f61718c3080f327240118015036a2e1203bc2f105ca2a8a007c18f011225c403e800f00ee04545e085e10116142403c86711c42030a045c0a5198901e603e814b0582003c5e0865300ee022c4f3808f13ba149c46385090e9a271c3b1814f0dfe03a203bc07d029601dc03c87bd0ea2058a03bc09101861a940448971001e01f41be89a913ea06a403b8e54812301f40a5808b13ce023c4ee8527050101e604789dd0116279c758899706a6261a007c07d0296023c04589e713ba003c0b1874f0f723fda007c07d011e241c4ee808912e2022c4f3814b022a003c2848ffd137224fc3448bc7086e271a007c115198a01e4007803480f301e40518701092647e2047c08b13ce02bc4f5807d011e241c048803503c224fc2c888ff13c1024633785531c41023e03e80fe811704c44cb85d30d46484439d408980fa4d640a5407d800a076a03bc37d0266029459d407387c6060c0c38103006100fe172803e80e3488c8c5811b039501ae8db8328805f00140a5806b23fe196c229802f00e6261470b81c7005e01cc03b89850b3a01ac168807100fa1cac099808880fb00bc03980770b3a01ac8d98e1700f9022608f903e80fb261404784fd023e456a03bc073005e239c171893c80e716642cf82d123fe195c64f81e880d701cc2cc806b0b3e24dc17188e080e701dc035802f00e616744ed4073805e01ca03bc02f127901ae017806b127a47fc32b8c9f0b3e14fc16881e880d70afc0448525069601c49688544805f022403b834b005e065c70b808b0b3a26c4035808b0b3a00bc27689be80d7022c0358e170b3a26c2035c089005e49dc40387c30f3a01ac2f6861f23fe19d40fd807d06e60404738406b805e01dc1a58089015602440a9810700d502460488936815702ac29f802f0112038405940ab805e01dc1a580891c2e02aa070c201267e24d2059ce17011225e460e806f09ca306a055c1970402307c99f8c368117022c048c0ab00ed022e30f85fe805f46cc01789d51c2e46cc198861f00ee13cc01781fb011226ec1b9849b0a022c748b5405587ba109a017c08b0e56385c198807709e602441688071236602cc02a8335025e00bc0e0908905ba02dc87f408b8e5601dc16891ff0cb646cc70b855500ae225c1bf8151025e044c04540aba3fe195c6984091a366250203bd1ff0cb646cc055807701c2310439584530fe901de30f81fb011202ac8ff8077267e024407891ff0cae196c0ba84530e562b945bd40f18cb630dc395845315810246048808880ef02ac0448e1700ee024460f40779c2e167403b40e18a0a05d2055d1ff0cb605d4168833123fe022417180e1015601c432d8e170e56114c078410185ba191423440f18c3e07ec1688133002e051404d838b043603c41b98ead136103c681282dd2009038603891ff0cb60cc48d98e1708a6003439581330716225c059c1c1208902ae30f81fb011201c419891b31c2e) (ReplayFast.packedGroup 6 0x400880170b3a167c2cb800b013a0864451802d016d002e4a08931127224dc49780bf1279000634591b3096212bc0228001001614540188015006e0084047804d0056051445180a6804346cc00584af238200840198e65009202a42c781ea806f46cc001801b02aa011a00ac40701da46cc53d84b10006005401b81331146011a01bd1b30962000c01c8cc5008d00c68d980310962010c1b14031a366002c28a80010962012444a8031018a09d401d803722e6012c07b8078806f00c48d984b1000212bc024868b002a1a84021803700a20fb201bc68b0ba60c5401b80150d161a84030403ba36612c4000800b0a2a12bc024868b002a1a8401d80410bba013c030c3e700a3026c91a404f802a0f6c59d403ba366002c28a801500e60102018d1b30962000444a800b0a2a1a2c00a86a10196013c050805100e64b641f485f1067200c40bf80a51cfe468c297803a806302b4018852f00c1014605083e7030e05ec95885d324ad013e8d984b1000222540058515095e01240018043003602a42cb804f044615f4023404f802a04cc0228003009a0d2c24381610296014c0b5805102160da2026c01502661a2c05e8145208e00ac04e40438b3a006a005c01b0b3a1a2c8d984b1002a1a8403c83110016018c43d400b8a9e4b741888049078a006c000886d01023764928851f0046013c1f340018112002c00091b3095e12c400a92b1237204cc28992dd0a9e1a2c28c80490d424b647c1804d0f0e4df401d85b7008614b42f14089800246cc25880150266146435080890206013403e4089802a04cc9d0906e801746cc289808a8003002c8d9851325ba000428c81870c62400a005d1b30a2600042a785190d42002c1f0807c80f346cc0238002803b24dc1708968801705fc0468786800346cc289868b0a32025c00d85970086000404a80ee8003005402491b30a264b7428c84af03aa01e400d85970b3a1794022800b003a057400088c1117e022445c407980361a2c8d985130a32025c258859d0b2e0d8c04a8042809346cc39280ab0a321a8402485130d164b743188079085603d41948e7b0472023c02140ab895e02ac1c5858f095e02ac1c580152382165c07c40ab81561a84001807d0bc2008c023c4cd008d02ae3508049011e1a84257868b0962026c02280ab015e006c009802b043e051405340af86c6015c24385e1033502ae0ec801a808f12c402389608153165c1c54053917210dc02940a582fe484c8d1837f090d014e45688b9117e230415f868902f100de02980368057014c01540a380a604b2032c05300c9027e02988148107014c041409b80a6074204ac05314f1024e0298118810b014c09c407f80a61cca03cc0530e390066029801880eb014c139407180a60eca031c05323150186029810480bf014c0e1404980a638f2020c053239900ee029866a804f05dc038859b00be0034020805f00c201c40bb8079004e164459a87f90fe21b648c3803b123e0b9461d8c5318a2068c625403b808201d403c8027009201c40bb859106be017c03085dd00c62cd43f891870ff21b649bb80fb0076278a02fc06100e201242ee8079004e05dc020805f0b220d7c9bb814b16320b9449d80fb1271017e024807900be01c42ee8041004e06540298e210c950186038804900f205dc0208493033e0034030819480930124038407d80a61aaa03cc053019a01c6038820880ef014c96d813880e300140f2403f80a61aac0d4807280531334001c003010a2592001c003005213544de4029807e00bc258800309b22672001c003131e01c40d4802915d6006a014c053007e01c403f86ad0c961ccc99c89be80070034029807100060ecc4c74003807e00bc2568071008a263c79680030036165c1d7859f01261ae401486ad00f201f46d28d8d1b6604846d84029939226fc0148c3118ee370c6de80d9167900a602289c9000a01dc04a809b185a2ce46dd8c73057e00a204dc1a524ed025601f802f095a2c72049c0710cc21a8415489c909fa18548d48dfd0162380a03bc07716d5000e7968ae514ce17741af86610b3a1164926800302fa4d6a042c05b27660c8408e407797762c0448f8b75058600a202cc011002e001c02c403f801e0214499803f002201dc0028a92810b004400783df000e4f22038c05b00e2216408e407180e2016c042407585ca052a038c00f005e01c4258899d09b622ea038c0fd1379016e003801100b501be1ce804480d30e5c022405d86aa0112029c6730cde19b4107800e808f00543b64027804e017a015c6a1018e02da011c3110d16006c2ce8023005e01740478e650b3e1454213820b0cda01bc190815700d20a8c189804706c612d423586c70056085c11083f7013a024c0698035003e06ec2784047803601a4189805d005e1a2c04785150b3e055c2ce80231cca109c33680150d42011c0388edd00a501a6037801b0b3e1674336836080bb023c04a809b00d200bc737854f040e4b7402e814d0046005c03a82a480d319b4034409b812a023c96e866d0d4234c48fa85a4812b023c037859f0085023e2cb801a80df0054350806f0d220c4c29980c90c160c44047866d005e165c04a92b908e2077204ac6a1056e326406b406f812a009c007802f00de037a04ac01b011e16742cf802f00de124c011801f266627344e589af1322)))) (q (q (ReplayFast.packedGroup 5 0x226401b83d28057410c7f8817321ad009e0078027077a0064048806a804f003c047802f0d3a001404880070006006c2ce802709f6052c01c83110d8200d42f282c1005500e60078091000e167c213859d0071009e007801b0b3a000c047802f0d3a00140488007004e0c440a58035058200ac2f2873c804f003c001808f0032001404880070176009a01ccf2d0996272c4ea89d1139e24d435b8324804f13f401280388033006c392800f005e1a742ce808f000a0244003814b00320c4401a82c1004e1b042f280030057132c4e689af006e10dc4e585250055009e0078fc7005d0066001800f005e1a742cf80452422023c0138091000e13f401280190cd210f42278093008e01c401c83e1255100e601c8f711f1200ec7bd4039807201bc034914c808f109c00f8f890073455c01c91688033003c0488007004a13f42cf808f004e00640388427003e3e248ab8039071645a200cc00f004e1164091802f000a011434e80190146011c0078091075e167c2164019801e416c017869d0031011e007802708b204a4048802f000e009427e869d0b3a167c105804502d2087c194817d035e021400f82491f12399c7ff4045801e009c04880070cc21a84001801b08b213f41d787fd0089009e0078091000e009c7649227000613f400d83af009601160128dfc804f003c013800f011e09e4007802f0d4e11442a8808f0d3a1134002807703ae097c233837d013e06141848082804b009458689d4804b13b4012403f93be24dc4ed809913b1009627289ae802b258c4b3896f02b225a2000c001001900460168037007d002e2658002800f07140074001801e002c003814b012216742cf80010b2e004444d801500ba15243de8b830ea2290a00ac9a713463ab44d5400b8016001c04880250265004602280470036001c00a859f0092006c0038045008e0054017851903561e2c2cb859d0021012600d8047008a003c2cb8001000e46f40dc867f15d60ca40df824b050a1f7a023c1150036002e540807d001e001c66288a3001601b2022c091001d01065dc842c807f0e8c022403b871e011201cc393008900de1b9804480670b8402c40098d420022018c59f001d00b620a804480571a1453840278b3e006a010c6a100be02da00bc001001d00560138508801f009c007400b805e0114353809103523fa401f88a303be002c13a87868023000425892510055002e28f8157095e12c40008015001600848e0400b8022002c00b8203000e16742cf8597017a00ae0dc91bd20623ab41254021895e12c400080330017004400b859d0b3e165c732800b016e027200ac015011e399200ac4af0962) (q (ReplayFast.packedGroup 4 0x402d801b0b2e25ac03d800712c600dc00a91b3002629544b9801da2ce421c2308612802b0004007805b0036165c4b5800712c600dc49486870296007400c8525057e12c434e801512e60e2c0a2908705ba159c87e87c10f2e008200ec043001d0066000801c8027001c27986e8802300044b0801305c22e8c5cf80111739004e60a8c11181e004601b80ce801340cc00740058002003c4b0805b20660d32000c01b0002003c0028019004e00248b987d3005e20a41af844d006900260078005004e00640048ec906fa09740714005801e001c0178027005611441a58019000a0244008803b007200241be80872446006c00980230a02000c0b0814b003e009402990511ffe05c48604009801e002400d403b801e009c002859900620a9c02b81ec8073003c013809100aa4a1c9368ec88023003c0178027089a0244008801b0062266c54080358d3a01da015c08f001d004600d800f0b3e003c01580190b2e024401c800f005e024400c8027069600140a5835f0d3a11342498035000e2e2406a877f007600f44dd89e30022275201ec4d71d5a273201dc8c11d5a232201cc8c509ae274201ac6a100ed00ae007802f004e1134048802b1c0e00c400f8dc10d3a1674032402b801e00bc00c8007004e165c279845101222bac00f803d0056) (ReplayFast.packedGroup 3 0x3c01c800a801f00bc281800e804b00c43c280f3004a00f42018015006200bc03f8075007d009601780248087309c1708bb080830b845d6402d8076052c016803480030004020403d800206b201dc00100f5003e1ea800e807300045dc403580024d5a017d1b3001d00ae70b800e804f00044b1402580020c62011c00112d100860008972803f00044b5401d8b2e003a00ac59d001d004e258800e801700040d94007801e006c2cf8001001e016c0a5801b00f6165c00a82e1127228bc0038931006e002c8d9801314aa00744a0400b8002003c02d814b002a0b8451784b100164d5a00ac001002a00a44b04015801e))) (q (ReplayFast.packedGroup 2 0xc4017800d000e000400a800b0a3a0074270800f00b6052c00c80331282184c49c400f80b600c401d400d80b600c4201800b0a4200b2002c00d001e0174002400d804e26cc006800f1f9a06340214011802226aa007c027183e0b845d5400d804e0104611400b8056002c0068025005e190a005c025005e) (q (ReplayFast.packedGroup 1 0x600d8031002a000400e80090026005c02d800500520042000c01b00560004013800f001a005400e802f003e008c01080370a4a17b403386228003) (ReplayFast.packedGroup 0 0x100b6000c0a584cb0069)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35431 : (runProg 6 (evenMask 217) (s35431,get4 s35431 0) p35431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h91 h94 h95 h100 h103 h109 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s35431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z7031,(R u1 Z4 1)⟩,⟨(R Z964 u91 91),Z4941,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u7 Z1997 7),(R (R Z5456 u91 91) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z5872,Z2852,Z2852⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4392 u109 109),Z7267,(R (R Z193 u76 76) u100 100)⟩,⟨(R u71 Z1174 71),(R Z5065 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,Z5575,Z2233,Z2233⟩,⟨(R u57 Z3030 57),Z6332,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4779 u12 12) u76 76),Z7618,(R u65 Z415 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5200 u109 109),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5689 u100 100),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3415,Z6740,Z3415,Z3415⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4844 u12 12) u76 76) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1790,(R Z5353 u100 100),Z1790,Z1790⟩,⟨Z2655,Z5784,Z2655,Z2655⟩,⟨Z3658,Z6870,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3998 u12 12) u76 76),Z7076,(R u65 Z23 65)⟩,⟨(R u116 (R u82 Z1012 82) 116),Z4975,(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨Z2071,(R Z5476 u91 91),Z2071,Z2071⟩,⟨Z2888,Z6028,Z2888,Z2888⟩⟩,⟨⟨Z288,Z4668,Z7321,Z288⟩,⟨Z1217,(R Z5092 u91 91),Z1217,Z1217⟩,⟨Z2253,Z5611,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6470,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z472,(R (R Z4796 u12 12) u76 76),Z7672,Z472⟩,⟨Z1606,Z5268,Z1606,Z1606⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5725 u109 109),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3498,Z6763,Z3498,Z3498⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4862 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1836,Z5378,Z1836,Z1836⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5814,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3732,Z6894,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4034 u12 12) u76 76),Z7152,(R u1 Z42 1)⟩,⟨Z1072,Z5002,Z1072,Z1072⟩,⟨(R u121 Z2125 121),(R Z5493 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z6124,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4746 u12 12) u76 76),Z7389,(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5128 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2299 46),Z5634,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3258 u128 128),Z6612,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z4812 u12 12) u76 76) u91 91),Z7722,(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u65 Z1700 65),(R Z5291 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5745,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3546,Z6807,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u103 103) u109 109),Z5397,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z2761,(R Z5831 u109 109),Z2761,Z2761⟩,⟨Z3786,Z6925,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4172,Z7195,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5033 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,(R Z5530 u100 100),Z2196,Z2196⟩,⟨(R u121 Z2959 121),Z6244,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4762 u12 12) u76 76),Z7572,(R u7 Z344 7)⟩,⟨(R u28 Z1395 28),(R Z5165 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2401,(R Z5668 u100 100),Z2401,Z2401⟩,⟨Z3353,Z6713,Z3353,Z3353⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4828 u12 12) u76 76),Z7819,(R (R Z647 u79 79) u109 109)⟩,⟨Z1756,Z5312,Z1756,Z1756⟩,⟨Z2632,(R Z5766 u109 109),Z2632,Z2632⟩,⟨Z3591,Z6834,Z3591,Z3591⟩⟩,⟨⟨(R u82 Z907 82),(R (R Z4896 u12 12) u76 76),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1966,(R Z5437 u91 91),Z1966,Z1966⟩,⟨(R u126 Z2818 126),Z5849,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3830,Z6976,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3884,Z7048,(R u1 Z10 1)⟩,⟨(R Z969 u91 91),(R (R Z4954 u91 91) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2033,(R Z5464 u91 91),Z2033,Z2033⟩,⟨Z2860,Z5968,Z2860,Z2860⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4469 u100 100),Z7274,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,Z5071,Z1193,Z1193⟩,⟨Z2237,Z5581,Z2237,Z2237⟩,⟨(R u57 Z3034 57),Z6408,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4784 u12 12) u76 76) u91 91),Z7623,(R u65 Z424 65)⟩,⟨(R u95 Z1485 95),(R Z5213 u91 91),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2459,(R Z5696 u100 100),Z2459,Z2459⟩,⟨Z3427,Z6744,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5357 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2659,Z5788,Z2659,Z2659⟩,⟨Z3666,Z6875,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4008 u12 12) u76 76),Z7102,(R u65 Z28 65)⟩,⟨Z1025,Z4982,Z1025,Z1025⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5481 u91 91) u109 109),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6040,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4733 u12 12) u76 76),Z7337,Z295⟩,⟨Z1224,(R Z5100 u91 91),Z1224,Z1224⟩,⟨(R Z2265 u12 12),Z5615,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 Z3204 126),Z6484,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z484,(R (R (R Z4800 u12 12) u76 76) u91 91),Z7677,Z484⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5274,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z5730 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6768,Z3505,Z3505⟩⟩,⟨⟨Z800,(R (R Z4866 u12 12) u76 76),Z800,Z800⟩,⟨(R Z1844 u52 52),(R Z5382 u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2717 u100 100) 116),(R Z5819 u109 109),(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨Z3754,Z6898,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4046 u12 12) u76 76),Z7158,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨Z2151,(R Z5498 u91 91),Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z6172,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4750 u12 12) u76 76),Z7417,(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R Z5133 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2313,Z5642,Z2313,Z2313⟩,⟨Z3320,Z6636,Z3320,Z3320⟩⟩,⟨⟨Z602,(R (R Z4816 u12 12) u76 76),Z7798,Z602⟩,⟨Z1706,Z5297,Z1706,Z1706⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),Z5752,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3551,Z6813,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z5402,Z1925,Z1925⟩,⟨Z2769,(R Z5835 u109 109),Z2769,Z2769⟩,⟨Z3803,Z6934,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z141,Z4216,Z7222,Z141⟩,⟨(R u7 Z1139 7),Z5039,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2215,Z5544,Z2215,Z2215⟩,⟨(R u121 Z2963 121),Z6268,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4766 u12 12) u76 76),Z7582,(R u71 Z364 71)⟩,⟨(R u28 Z1401 28),(R Z5170 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2408,(R (R Z5672 u100 100) u109 109),Z2408,Z2408⟩,⟨Z3372,Z6718,Z3372,Z3372⟩⟩,⟨⟨Z652,(R (R Z4832 u12 12) u76 76),Z7824,Z652⟩,⟨(R Z1762 u100 100),(R Z5318 u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2638 u52 52),Z5770,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3613,Z6856,Z3613,Z3613⟩⟩,⟨⟨(R u82 Z912 82),(R (R Z4900 u12 12) u76 76),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1974 u110 110),(R (R Z5443 u91 91) u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2827,Z5855,Z2827,Z2827⟩,⟨Z3837,Z7010,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3974 u12 12) u76 76),Z7061,(R u1 Z15 1)⟩,⟨(R u28 Z978 28),(R (R Z4958 u91 91) u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2042,(R Z5468 u91 91),Z2042,Z2042⟩,⟨Z2869,Z5988,Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4560 u109 109),Z7284,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1200,Z5078,Z1200,Z1200⟩,⟨Z2241,(R (R Z5590 u100 100) u109 109),Z2241,Z2241⟩,⟨(R u121 Z3055 121),Z6428,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4788 u12 12) u76 76),Z7637,(R u65 Z431 65)⟩,⟨(R u95 Z1583 95),Z5234,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R Z2479 u64 64),(R Z5704 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3446,Z6752,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4852 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z5365 u109 109),Z1820,Z1820⟩,⟨(R u116 Z2696 116),(R Z5792 u109 109),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3691,Z6882,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4016 u12 12) u76 76),Z7112,(R u65 Z32 65)⟩,⟨Z1046,Z4987,Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R (R Z5485 u91 91) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2910 116),Z6060,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4738 u12 12) u76 76),Z7371,(R u7 Z302 7)⟩,⟨Z1229,Z5110,Z1229,Z1229⟩,⟨Z2280,(R Z5625 u109 109),Z2280,Z2280⟩,⟨(R (R Z3232 u61 61) u64 64),Z6510,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4804 u12 12) u76 76) u91 91),Z7708,(R Z488 u76 76)⟩,⟨(R u1 Z1672 1),Z5278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z5734,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,Z6775,Z3521,Z3521⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4870 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1879,Z5389,Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5823 u109 109),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3763,Z6910,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,Z7164,(R u65 Z68 65)⟩,⟨(R u82 Z1103 82),Z5016,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2177,(R Z5503 u91 91),Z2177,Z2177⟩,⟨(R u121 Z2951 121),Z6204,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4754 u12 12) u76 76),Z7462,(R u7 Z336 7)⟩,⟨Z1288,Z5138,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5655 u100 100) u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3325,Z6660,Z3325,Z3325⟩⟩,⟨⟨Z611,(R (R Z4820 u12 12) u76 76),Z7803,Z611⟩,⟨Z1723,Z5304,Z1723,Z1723⟩,⟨(R u116 Z2598 116),Z5757,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3570,Z6821,Z3570,Z3570⟩⟩,⟨⟨(R u82 Z895 82),(R (R Z4886 u12 12) u76 76),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1937,(R Z5418 u91 91),Z1937,Z1937⟩,⟨(R u126 Z2803 126),Z5840,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3821,Z6941,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z164,(R Z4256 u91 91),Z7234,Z164⟩,⟨(R u71 Z1158 71),Z5048,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,(R Z5559 u109 109),Z2220,Z2220⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6280,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4771 u12 12) u76 76),Z7587,(R u71 Z368 71)⟩,⟨(R u28 Z1409 28),Z5183,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2418,(R (R Z5680 u100 100) u109 109),Z2418,Z2418⟩,⟨Z3378,Z6725,Z3378,Z3378⟩⟩,⟨⟨Z657,(R (R Z4836 u12 12) u76 76),Z7834,Z657⟩,⟨Z1771,(R Z5326 u91 91),Z1771,Z1771⟩,⟨(R u116 Z2644 116),Z5775,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3620,Z6860,Z3620,Z3620⟩⟩,⟨⟨(R u82 Z916 82),(R Z4906 u91 91),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u7 Z1984 7),(R (R Z5447 u91 91) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2833,Z5863,Z2833,Z2833⟩,⟨Z3858,Z7017,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3986 u12 12) u76 76),Z7065,(R u65 Z19 65)⟩,⟨(R u116 Z1003 116),(R Z4962 u91 91),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2053,(R Z5472 u91 91),Z2053,Z2053⟩,⟨(R Z2875 u103 103),Z6008,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨Z269,(R Z4624 u109 109),Z7299,Z269⟩,⟨Z1207,Z5087,Z1207,Z1207⟩,⟨Z2245,Z5601,Z2245,Z2245⟩,⟨Z3071,Z6448,Z3071,Z3071⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4792 u12 12) u76 76),Z7662,(R Z461 u12 12)⟩,⟨(R u95 (R (R Z1602 u79 79) u91 91) 95),(R (R Z5250 u100 100) u109 109),(R u95 (R (R Z1602 u79 79) u91 91) 95),(R u95 (R (R Z1602 u79 79) u91 91) 95)⟩,⟨Z2498,Z5712,Z2498,Z2498⟩,⟨Z3471,Z6758,Z3471,Z3471⟩⟩,⟨⟨Z774,(R (R Z4858 u12 12) u76 76),Z774,Z774⟩,⟨Z1827,(R Z5374 u109 109),Z1827,Z1827⟩,⟨(R u116 Z2703 116),Z5799,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3716,Z6888,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4024 u12 12) u76 76),Z7145,(R u1 Z36 1)⟩,⟨Z1058,(R (R Z4994 u100 100) u109 109),Z1058,Z1058⟩,⟨(R u121 Z2112 121),(R Z5489 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z2917 116),Z6084,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4742 u12 12) u76 76),Z7384,(R u7 Z314 7)⟩,⟨Z1233,Z5117,Z1233,Z1233⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5629 u109 109),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3254,Z6524,Z3254,Z3254⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4808 u12 12) u76 76) u91 91),Z7717,(R Z514 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5287 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z5738,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,Z6786,Z3528,Z3528⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4874 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1897,(R Z5393 u109 109),Z1897,Z1897⟩,⟨Z2752,(R Z5827 u109 109),Z2752,Z2752⟩,⟨Z3780,Z6914,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4128,Z7181,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1114 82),(R Z5029 u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2187 u110 110),(R Z5513 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2955 121),Z6216,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4758 u12 12) u76 76),Z7474,(R u7 Z340 7)⟩,⟨(R u28 Z1343 28),Z5148,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5663 u100 100),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3335,Z6688,Z3335,Z3335⟩⟩,⟨⟨Z623,(R (R Z4824 u12 12) u76 76),Z7811,Z623⟩,⟨Z1735,Z5308,Z1735,Z1735⟩,⟨Z2613,(R Z5762 u109 109),Z2613,Z2613⟩,⟨Z3585,Z6828,Z3585,Z3585⟩⟩,⟨⟨(R u82 Z903 82),(R (R Z4890 u12 12) u76 76),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1957,(R Z5433 u91 91),Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z5844,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3826,Z6966,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4338 u91 91) u109 109),Z7245,(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1167 71),Z5057,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2224,Z5566,Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z6304,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R (R Z4775 u12 12) u76 76),Z7608,Z387⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5189,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2433,(R (R Z5685 u100 100) u109 109),Z2433,Z2433⟩,⟨Z3386,Z6731,Z3386,Z3386⟩⟩,⟨⟨Z680,(R (R (R Z4840 u12 12) u76 76) u100 100),Z680,Z680⟩,⟨Z1782,(R Z5344 u109 109),Z1782,Z1782⟩,⟨(R u116 Z2648 116),Z5779,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3647,Z6865,Z3647,Z3647⟩⟩,⟨⟨Z940,Z4932,Z940,Z940⟩,⟨(R u7 Z1992 7),(R (R Z5451 u91 91) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2846,Z5868,Z2846,Z2846⟩,⟨Z3862,Z7023,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7037,(R u1 Z5 1)⟩,⟨Z966,Z4942,Z966,Z966⟩,⟨Z2030,(R Z5457 u91 91),Z2030,Z2030⟩,⟨Z2853,Z5956,Z2853,Z2853⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4396,Z7268,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5068,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2234,Z5577,Z2234,Z2234⟩,⟨(R u57 Z3031 57),Z6340,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4780 u12 12) u76 76),Z7619,(R u65 Z418 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5209 u91 91),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),(R Z5690 u100 100),(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3422,Z6741,Z3422,Z3422⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4845 u12 12) u76 76) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1791,(R Z5354 u100 100),Z1791,Z1791⟩,⟨Z2656,Z5785,Z2656,Z2656⟩,⟨Z3661,Z6871,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7077,(R u65 Z25 65)⟩,⟨(R u116 Z1015 116),Z4976,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2072,(R Z5478 u91 91),Z2072,Z2072⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6030,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z291,Z4693,Z7326,Z291⟩,⟨Z1219,(R (R Z5094 u91 91) u109 109),Z1219,Z1219⟩,⟨Z2254,Z5612,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6472,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z473,(R (R Z4797 u12 12) u76 76),Z7673,Z473⟩,⟨(R u28 Z1623 28),(R Z5269 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2507,(R Z5726 u109 109),Z2507,Z2507⟩,⟨Z3500,Z6764,Z3500,Z3500⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4863 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1839 u52 52),Z5379,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2714 116),Z5815,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3742,Z6895,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4036 u12 12) u76 76),Z7153,(R u1 Z44 1)⟩,⟨Z1073,Z5005,Z1073,Z1073⟩,⟨(R Z2131 u109 109),(R Z5494 u91 91),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2941 57),Z6146,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4747 u12 12) u76 76),Z7391,(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5129 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2300 46),Z5635,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3317,Z6620,Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4813 u12 12) u76 76),Z7723,(R (R Z541 u76 76) u79 79)⟩,⟨(R u65 Z1701 65),Z5292,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),Z5748,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3547,Z6810,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u109 109),Z5398,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2764,(R Z5832 u109 109),Z2764,Z2764⟩,⟨Z3787,Z6926,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4176,Z7196,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z5034 u109 109),Z1129,Z1129⟩,⟨Z2198,(R Z5531 u100 100),Z2198,Z2198⟩,⟨(R u121 Z2960 121),Z6248,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4763 u12 12) u76 76),Z7575,(R u71 Z361 71)⟩,⟨(R u28 Z1396 28),(R Z5167 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2402,(R Z5669 u100 100),Z2402,Z2402⟩,⟨Z3355,Z6714,Z3355,Z3355⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z4829 u12 12) u76 76),Z7820,(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1759 u100 100),(R Z5314 u91 91),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2634 u52 52),(R Z5767 u109 109),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3593,Z6835,Z3593,Z3593⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z4897 u12 12) u76 76),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1969,(R Z5438 u91 91),Z1969,Z1969⟩,⟨Z2821,Z5850,Z2821,Z2821⟩,⟨Z3831,Z6977,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7050,(R u1 Z12 1)⟩,⟨Z970,(R Z4955 u91 91),Z970,Z970⟩,⟨Z2036,(R (R Z5465 u91 91) u109 109),Z2036,Z2036⟩,⟨Z2862,Z5972,Z2862,Z2862⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4472 u100 100),Z7278,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1195,Z5072,Z1195,Z1195⟩,⟨Z2238,Z5583,Z2238,Z2238⟩,⟨(R u121 Z3045 121),Z6420,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4785 u12 12) u76 76),Z7626,(R u65 Z427 65)⟩,⟨(R u95 Z1487 95),(R Z5216 u91 91),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2463,(R Z5698 u100 100),Z2463,Z2463⟩,⟨Z3428,Z6745,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4849 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5358 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2665,(R Z5789 u109 109),Z2665,Z2665⟩,⟨Z3670,Z6877,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4010 u12 12) u76 76),Z7104,(R u65 Z29 65)⟩,⟨Z1032,(R Z4983 u109 109),Z1032,Z1032⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5482 u91 91) u109 109),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u116 Z2905 116),Z6044,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z296,(R (R Z4735 u12 12) u76 76),Z7346,Z296⟩,⟨Z1225,(R Z5101 u91 91),Z1225,Z1225⟩,⟨Z2269,(R Z5617 u109 109),Z2269,Z2269⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6492,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z485,(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),Z7705,Z485⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨(R u57 Z2521 57),(R Z5731 u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,Z6772,Z3506,Z3506⟩⟩,⟨⟨Z804,(R (R Z4867 u12 12) u76 76),Z804,Z804⟩,⟨Z1871,Z5384,Z1871,Z1871⟩,⟨(R u116 (R Z2718 u100 100) 116),(R Z5820 u109 109),(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,⟨Z3756,Z6900,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,Z7159,(R u65 Z65 65)⟩,⟨Z1079,Z5011,Z1079,Z1079⟩,⟨(R Z2160 u58 58),(R Z5499 u91 91),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6184,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R Z4751 u12 12) u76 76),Z7428,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u121 Z1279 121),(R Z5134 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5643,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3321,Z6644,Z3321,Z3321⟩⟩,⟨⟨Z603,(R (R Z4817 u12 12) u76 76),Z7799,Z603⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨(R u116 Z2587 116),(R Z5753 u109 109),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3564,Z6814,Z3564,Z3564⟩⟩,⟨⟨(R u82 Z891 82),(R (R Z4883 u12 12) u76 76),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1928,Z5413,Z1928,Z1928⟩,⟨Z2770,(R Z5836 u109 109),Z2770,Z2770⟩,⟨Z3805,Z6938,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z160,Z4236,Z7226,Z160⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2216,Z5548,Z2216,Z2216⟩,⟨(R u121 Z2964 121),Z6270,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4767 u12 12) u76 76),Z7583,(R u71 Z365 71)⟩,⟨(R u28 Z1403 28),(R Z5171 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2411,(R Z5673 u100 100),Z2411,Z2411⟩,⟨Z3373,Z6720,Z3373,Z3373⟩⟩,⟨⟨Z653,(R (R Z4833 u12 12) u76 76),Z7827,Z653⟩,⟨(R Z1764 u100 100),(R (R Z5319 u91 91) u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2640 116),Z5771,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3616,Z6857,Z3616,Z3616⟩⟩,⟨⟨(R u82 Z913 82),(R (R Z4901 u12 12) u76 76),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1975 u110 110),(R (R Z5444 u91 91) u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2828,Z5856,Z2828,Z2828⟩,⟨Z3839,Z7011,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3976 u12 12) u76 76),Z7062,(R u1 Z16 1)⟩,⟨(R u28 Z987 28),(R Z4959 u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,(R Z5469 u91 91),Z2044,Z2044⟩,⟨(R Z2872 u103 103),Z6000,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z247,Z4562,Z7286,Z247⟩,⟨Z1203,(R Z5080 u109 109),Z1203,Z1203⟩,⟨Z2242,(R Z5597 u100 100),Z2242,Z2242⟩,⟨(R u121 Z3056 121),Z6432,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z436,(R (R Z4789 u12 12) u76 76),Z7639,Z436⟩,⟨(R u95 Z1588 95),Z5237,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2485,(R Z5709 u109 109),Z2485,Z2485⟩,⟨Z3449,Z6753,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4853 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z5366,Z1822,Z1822⟩,⟨(R u116 Z2697 116),(R Z5793 u109 109),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3696,Z6884,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4018 u12 12) u76 76) u109 109),Z7122,(R u65 Z33 65)⟩,⟨Z1047,(R Z4991 u100 100),Z1047,Z1047⟩,⟨(R u57 Z2089 57),(R (R Z5486 u91 91) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2911 116),Z6076,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4739 u12 12) u76 76) u100 100),Z7377,(R u7 Z304 7)⟩,⟨Z1230,Z5112,Z1230,Z1230⟩,⟨(R Z2289 u100 100),(R Z5626 u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6512,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R (R Z4805 u12 12) u76 76) u91 91) u109 109),Z7712,(R Z489 u76 76)⟩,⟨(R u1 Z1674 1),Z5280,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),Z5735,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,Z6778,Z3522,Z3522⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4871 u12 12) u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1893,(R Z5390 u109 109),Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5824 u109 109),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3775,Z6911,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4116,Z7169,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1105,Z5017,Z1105,Z1105⟩,⟨(R Z2183 u110 110),(R Z5505 u91 91),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2952 121),Z6208,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4755 u12 12) u76 76),Z7463,(R u7 Z337 7)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5142,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5656 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3326,Z6664,Z3326,Z3326⟩⟩,⟨⟨Z615,(R (R Z4821 u12 12) u76 76),Z7804,Z615⟩,⟨Z1724,Z5305,Z1724,Z1724⟩,⟨(R u116 (R u82 Z2599 82) 116),Z5758,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3581,Z6823,Z3581,Z3581⟩⟩,⟨⟨(R u82 Z899 82),(R (R Z4887 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1951,(R (R Z5419 u91 91) u100 100),Z1951,Z1951⟩,⟨(R u126 Z2806 126),Z5841,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3823,Z6960,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4306,Z7241,(R Z165 u12 12)⟩,⟨(R u71 Z1161 71),Z5049,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2221,(R Z5561 u109 109),Z2221,Z2221⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6284,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4772 u12 12) u76 76) u100 100),Z7605,(R u71 Z369 71)⟩,⟨(R u28 Z1412 28),Z5184,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2422,(R (R Z5681 u100 100) u109 109),Z2422,Z2422⟩,⟨Z3382,Z6726,Z3382,Z3382⟩⟩,⟨⟨Z663,(R (R Z4837 u12 12) u76 76),Z7837,Z663⟩,⟨Z1773,(R Z5328 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2645 116),Z5776,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3635,Z6862,Z3635,Z3635⟩⟩,⟨⟨Z922,(R Z4913 u109 109),Z922,Z922⟩,⟨(R u7 Z1986 7),(R (R Z5448 u91 91) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z5864,Z2836,Z2836⟩,⟨Z3859,Z7018,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3988 u12 12) u76 76),Z7069,(R u65 Z20 65)⟩,⟨(R u116 Z1006 116),(R Z4963 u91 91),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2054,(R (R Z5473 u91 91) u109 109),Z2054,Z2054⟩,⟨(R Z2876 u103 103),Z6012,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨Z270,(R Z4633 u109 109),Z7300,Z270⟩,⟨Z1210,(R Z5089 u91 91),Z1210,Z1210⟩,⟨Z2247,Z5608,Z2247,Z2247⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6452,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4793 u12 12) u76 76),Z7663,(R Z462 u12 12)⟩,⟨(R u95 (R Z1603 u79 79) 95),(R Z5253 u100 100),(R u95 (R Z1603 u79 79) 95),(R u95 (R Z1603 u79 79) 95)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5714,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3472,Z6759,Z3472,Z3472⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4859 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1829,Z5375,Z1829,Z1829⟩,⟨(R u116 Z2705 116),Z5800,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3718,Z6889,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4026 u12 12) u76 76),Z7146,(R u1 Z37 1)⟩,⟨Z1064,(R Z4995 u100 100),Z1064,Z1064⟩,⟨(R u121 Z2117 121),(R Z5490 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2920,Z6092,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4743 u12 12) u76 76) u109 109),Z7385,(R u7 Z315 7)⟩,⟨Z1234,(R Z5119 u109 109),Z1234,Z1234⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5630 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u95 Z3255 95),Z6532,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4809 u12 12) u76 76) u91 91),Z7718,(R Z515 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5288 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z5740,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3530,Z6787,Z3530,Z3530⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4875 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1903,(R Z5394 u109 109),Z1903,Z1903⟩,⟨Z2755,(R Z5828 u109 109),Z2755,Z2755⟩,⟨Z3782,Z6919,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4132 u91 91),Z7182,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1115 82),(R Z5030 u109 109),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z2188 u110 110),(R Z5522 u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2956 121),Z6224,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4759 u12 12) u76 76),Z7476,(R u7 Z341 7)⟩,⟨(R u28 Z1344 28),(R Z5149 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5664 u100 100) u109 109),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3341,Z6692,Z3341,Z3341⟩⟩,⟨⟨Z624,(R (R Z4825 u12 12) u76 76),Z7812,Z624⟩,⟨Z1743,Z5309,Z1743,Z1743⟩,⟨Z2625,(R Z5763 u109 109),Z2625,Z2625⟩,⟨Z3586,Z6831,Z3586,Z3586⟩⟩,⟨⟨(R u82 Z904 82),(R (R Z4891 u12 12) u76 76),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1960,(R Z5434 u91 91),Z1960,Z1960⟩,⟨(R u126 Z2813 126),Z5846,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3827,Z6967,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4362 u91 91),Z7247,(R Z190 u100 100)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5058 u91 91),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2225,Z5569,Z2225,Z2225⟩,⟨(R u57 Z3021 57),Z6308,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4776 u12 12) u76 76) u109 109),Z7612,(R u1 Z389 1)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5191,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R Z5686 u100 100) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3388,Z6732,Z3388,Z3388⟩⟩,⟨⟨Z683,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),Z683,Z683⟩,⟨Z1787,Z5345,Z1787,Z1787⟩,⟨(R u116 Z2649 116),Z5780,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3649,Z6866,Z3649,Z3649⟩⟩,⟨⟨Z942,Z4934,Z942,Z942⟩,⟨(R u7 Z1993 7),(R (R Z5452 u91 91) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z5869,Z2848,Z2848⟩,⟨Z3866,Z7024,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z7046,(R u1 Z6 1)⟩,⟨(R Z967 u91 91),(R Z4944 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2031,(R Z5458 u91 91),Z2031,Z2031⟩,⟨Z2855,Z5960,Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4408,Z7272,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5069,Z1182,Z1182⟩,⟨Z2235,Z5578,Z2235,Z2235⟩,⟨(R u57 Z3032 57),Z6348,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4781 u12 12) u76 76),Z7620,(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5210 u91 91) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,(R Z5691 u100 100),Z2454,Z2454⟩,⟨Z3424,Z6742,Z3424,Z3424⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4846 u12 12) u76 76) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1805,(R (R Z5355 u100 100) u109 109),Z1805,Z1805⟩,⟨Z2657,Z5786,Z2657,Z2657⟩,⟨Z3663,Z6873,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4004 u12 12) u76 76) u100 100),Z7100,(R u65 Z26 65)⟩,⟨Z1023,Z4980,Z1023,Z1023⟩,⟨Z2076,(R Z5479 u91 91),Z2076,Z2076⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6032,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z293,Z4709,Z7327,Z293⟩,⟨Z1222,(R Z5095 u91 91),Z1222,Z1222⟩,⟨Z2256,Z5613,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6476,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z476,(R (R Z4798 u12 12) u76 76),Z7674,Z476⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5270,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5727 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z6766,Z3501,Z3501⟩⟩,⟨⟨Z798,(R (R Z4864 u12 12) u76 76),Z798,Z798⟩,⟨(R Z1841 u52 52),Z5380,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u116 (R Z2715 u100 100) 116),(R Z5817 u109 109),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨Z3750,Z6896,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4038 u12 12) u76 76),Z7154,(R u65 Z62 65)⟩,⟨Z1074,Z5006,Z1074,Z1074⟩,⟨Z2136,(R Z5495 u91 91),Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z6148,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4748 u12 12) u76 76),Z7392,(R u71 Z321 71)⟩,⟨(R u121 Z1268 121),(R (R Z5130 u100 100) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2304 46),Z5637,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3318,Z6628,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z4814 u12 12) u76 76) u100 100),Z7724,(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u65 Z1703 65),Z5293,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),Z5749,(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3548,Z6811,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u103 103) u109 109),Z5399,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨Z2766,(R Z5833 u109 109),Z2766,Z2766⟩,⟨Z3789,Z6927,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4184,Z7216,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5035 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z5540,Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z6252,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4764 u12 12) u76 76),Z7580,(R u71 Z362 71)⟩,⟨(R u28 Z1398 28),(R Z5168 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2404,(R Z5670 u100 100),Z2404,Z2404⟩,⟨Z3357,Z6715,Z3357,Z3357⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4830 u12 12) u76 76) u109 109),Z7822,(R Z650 u109 109)⟩,⟨(R Z1760 u100 100),(R (R Z5315 u91 91) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2635 u52 52),Z5768,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3594,Z6836,Z3594,Z3594⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4898 u12 12) u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1971 u110 110),(R Z5440 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2825,Z5851,Z2825,Z2825⟩,⟨Z3833,Z6986,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,Z7055,(R u1 Z13 1)⟩,⟨(R u28 Z975 28),(R Z4956 u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2038,(R Z5466 u91 91),Z2038,Z2038⟩,⟨Z2864,Z5980,Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4484 u100 100) u109 109),Z7279,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,(R Z5073 u91 91),Z1197,Z1197⟩,⟨Z2239,Z5585,Z2239,Z2239⟩,⟨(R u121 Z3046 121),Z6424,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4786 u12 12) u76 76),Z7627,(R u65 Z428 65)⟩,⟨(R Z1498 u94 94),(R Z5220 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2469 46),(R Z5701 u100 100),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3441,Z6748,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4850 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u103 103),(R Z5361 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 Z2693 116),(R Z5790 u109 109),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3689,Z6878,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4012 u12 12) u76 76),Z7107,(R u65 Z30 65)⟩,⟨Z1038,Z4984,Z1038,Z1038⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5483 u91 91) u109 109),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2907,Z6052,Z2907,Z2907⟩⟩,⟨⟨Z297,(R (R (R Z4736 u12 12) u76 76) u91 91),Z7347,Z297⟩,⟨Z1226,(R Z5103 u100 100),Z1226,Z1226⟩,⟨Z2271,Z5618,Z2271,Z2271⟩,⟨Z3211,Z6504,Z3211,Z3211⟩⟩,⟨⟨Z486,(R (R (R Z4802 u12 12) u76 76) u91 91),Z7706,Z486⟩,⟨(R u1 Z1663 1),Z5276,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z5732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,Z6773,Z3517,Z3517⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R (R Z4868 u12 12) u76 76) u109 109),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1873,Z5387,Z1873,Z1873⟩,⟨Z2719,(R Z5821 u109 109),Z2719,Z2719⟩,⟨Z3757,Z6901,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4068,Z7160,(R u65 Z66 65)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z5013 u109 109),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2164,(R Z5501 u91 91),Z2164,Z2164⟩,⟨(R u121 Z2949 121),Z6188,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R (R Z4752 u12 12) u76 76),Z7438,Z334⟩,⟨(R u121 Z1280 121),(R Z5135 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5649,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3322,Z6652,Z3322,Z3322⟩⟩,⟨⟨Z605,(R (R (R Z4818 u12 12) u76 76) u109 109),Z7800,Z605⟩,⟨Z1715,Z5301,Z1715,Z1715⟩,⟨(R u116 (R u82 Z2590 82) 116),Z5754,(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3566,Z6817,Z3566,Z3566⟩⟩,⟨⟨(R u82 Z892 82),(R (R Z4884 u12 12) u76 76),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1931,Z5415,Z1931,Z1931⟩,⟨Z2771,(R Z5837 u109 109),Z2771,Z2771⟩,⟨Z3806,Z6939,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4240,Z7227,(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),Z5041,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2217,Z5549,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4768 u12 12) u76 76),Z7584,(R u71 Z366 71)⟩,⟨(R u28 Z1405 28),Z5172,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2413,(R Z5678 u100 100),Z2413,Z2413⟩,⟨Z3375,Z6723,Z3375,Z3375⟩⟩,⟨⟨Z654,(R (R Z4834 u12 12) u76 76),Z7829,Z654⟩,⟨Z1765,(R Z5320 u91 91),Z1765,Z1765⟩,⟨(R u116 Z2642 116),Z5772,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3617,Z6858,Z3617,Z3617⟩⟩,⟨⟨(R u82 Z914 82),(R (R Z4903 u12 12) u76 76),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1976 u110 110),(R (R Z5445 u91 91) u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2830,Z5858,Z2830,Z2830⟩,⟨Z3841,Z7012,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3978 u12 12) u76 76),Z7063,(R u1 Z17 1)⟩,⟨(R u82 Z997 82),(R Z4960 u91 91),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2047,(R Z5470 u91 91),Z2047,Z2047⟩,⟨Z2873,Z6004,Z2873,Z2873⟩⟩,⟨⟨Z267,Z4564,Z7287,Z267⟩,⟨Z1204,Z5081,Z1204,Z1204⟩,⟨Z2243,Z5598,Z2243,Z2243⟩,⟨(R u121 Z3058 121),Z6436,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R (R Z4790 u12 12) u76 76),Z7660,Z440⟩,⟨(R u95 Z1594 95),(R Z5247 u100 100),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2487,Z5710,Z2487,Z2487⟩,⟨Z3469,Z6756,Z3469,Z3469⟩⟩,⟨⟨Z758,(R (R Z4856 u12 12) u76 76),Z758,Z758⟩,⟨Z1823,Z5371,Z1823,Z1823⟩,⟨(R u116 Z2699 116),(R Z5795 u109 109),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3712,Z6885,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4020 u12 12) u76 76) u109 109),Z7124,(R u65 Z34 65)⟩,⟨Z1049,(R Z4992 u100 100),Z1049,Z1049⟩,⟨(R u57 Z2091 57),(R (R Z5487 u91 91) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2914,Z6078,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4740 u12 12) u76 76),Z7379,(R u7 Z305 7)⟩,⟨Z1231,Z5114,Z1231,Z1231⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5627 u109 109),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6516,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4806 u12 12) u76 76) u91 91),Z7713,(R Z490 u76 76)⟩,⟨(R u1 Z1675 1),(R Z5285 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),Z5736,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z6780,Z3524,Z3524⟩⟩,⟨⟨Z811,(R (R Z4872 u12 12) u76 76),Z811,Z811⟩,⟨Z1894,(R Z5391 u109 109),Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5825 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3776,Z6912,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4121,Z7173,(R u65 Z70 65)⟩,⟨(R u82 Z1108 82),Z5018,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2185 u110 110),(R Z5507 u91 91),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2953 121),Z6210,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4756 u12 12) u76 76) u100 100),Z7468,(R u7 Z338 7)⟩,⟨(R u82 Z1322 82),Z5146,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5658 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3328,Z6672,Z3328,Z3328⟩⟩,⟨⟨Z620,(R (R Z4822 u12 12) u76 76),Z7808,Z620⟩,⟨Z1726,Z5306,Z1726,Z1726⟩,⟨(R u116 (R u82 Z2602 82) 116),Z5760,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3582,Z6824,Z3582,Z3582⟩⟩,⟨⟨(R u82 Z901 82),(R (R Z4888 u12 12) u76 76),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1954,(R Z5426 u91 91),Z1954,Z1954⟩,⟨(R u126 Z2807 126),Z5842,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3824,Z6963,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4308,Z7242,(R Z166 u12 12)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5051,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2222,(R Z5562 u109 109),Z2222,Z2222⟩,⟨Z3018,Z6292,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4773 u12 12) u76 76),Z7606,(R u71 Z370 71)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5186,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2423,(R (R Z5682 u100 100) u109 109),Z2423,Z2423⟩,⟨Z3384,Z6727,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4838 u12 12) u76 76) u100 100),Z7843,(R u46 Z667 46)⟩,⟨Z1777,(R Z5332 u109 109),Z1777,Z1777⟩,⟨(R u116 Z2646 116),Z5777,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3642,Z6863,Z3642,Z3642⟩⟩,⟨⟨Z926,Z4914,Z926,Z926⟩,⟨(R u7 Z1987 7),(R (R Z5449 u91 91) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,Z5865,Z2837,Z2837⟩,⟨Z3860,Z7019,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3990 u12 12) u76 76) u91 91),Z7074,(R u65 Z21 65)⟩,⟨(R u82 Z1008 82),(R Z4965 u91 91),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2055,(R Z5474 u91 91),Z2055,Z2055⟩,⟨(R Z2877 u103 103),Z6016,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨Z271,(R Z4642 u109 109),Z7301,Z271⟩,⟨Z1212,(R (R Z5090 u91 91) u100 100),Z1212,Z1212⟩,⟨Z2248,(R Z5609 u109 109),Z2248,Z2248⟩,⟨(R u116 Z3105 116),Z6464,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4794 u12 12) u76 76),Z7667,(R Z464 u12 12)⟩,⟨(R u95 (R (R Z1604 u79 79) u91 91) 95),(R Z5256 u100 100),(R u95 (R (R Z1604 u79 79) u91 91) 95),(R u95 (R (R Z1604 u79 79) u91 91) 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5715,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3473,Z6760,Z3473,Z3473⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1831,Z5376,Z1831,Z1831⟩,⟨(R u116 Z2707 116),Z5801,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3719,Z6890,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4030 u12 12) u76 76),Z7147,(R u1 Z39 1)⟩,⟨Z1067,(R Z4998 u100 100),Z1067,Z1067⟩,⟨(R u121 Z2119 121),(R Z5491 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z2923 116),Z6100,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4744 u12 12) u76 76),Z7387,(R u7 Z316 7)⟩,⟨Z1235,Z5125,Z1235,Z1235⟩,⟨(R u46 Z2296 46),(R Z5631 u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u95 Z3256 95),Z6606,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4810 u12 12) u76 76) u91 91),Z7719,(R Z517 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5289 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z5741,Z2556,Z2556⟩,⟨Z3534,Z6788,Z3534,Z3534⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R Z1918 u103 103) u109 109),(R Z5395 u109 109),(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨Z2757,(R Z5829 u109 109),Z2757,Z2757⟩,⟨Z3783,Z6920,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4144 u100 100),Z7184,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z5031 u109 109),Z1118,Z1118⟩,⟨Z2189,(R (R Z5524 u100 100) u109 109),Z2189,Z2189⟩,⟨(R u121 Z2957 121),Z6232,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4760 u12 12) u76 76) u109 109),Z7478,(R u7 Z342 7)⟩,⟨(R u28 Z1349 28),Z5150,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5665 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3351,Z6700,Z3351,Z3351⟩⟩,⟨⟨Z625,(R (R (R Z4826 u12 12) u76 76) u100 100),Z7814,Z625⟩,⟨Z1746,Z5310,Z1746,Z1746⟩,⟨Z2626,(R Z5764 u109 109),Z2626,Z2626⟩,⟨Z3587,Z6832,Z3587,Z3587⟩⟩,⟨⟨(R u82 Z905 82),(R (R Z4892 u12 12) u76 76),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1962,(R (R Z5435 u91 91) u109 109),Z1962,Z1962⟩,⟨(R u126 Z2815 126),Z5847,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3828,Z6968,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4364 u91 91),Z7265,(R (R Z191 u76 76) u100 100)⟩,⟨(R u71 Z1171 71),Z5059,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,Z5572,Z2226,Z2226⟩,⟨(R u57 Z3022 57),Z6326,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4777 u12 12) u76 76),Z7613,(R u1 Z392 1)⟩,⟨Z1447,(R Z5196 u100 100),Z1447,Z1447⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5687 u100 100),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3390,Z6733,Z3390,Z3390⟩⟩,⟨⟨Z689,(R (R (R Z4842 u12 12) u76 76) u100 100),Z689,Z689⟩,⟨Z1788,Z5350,Z1788,Z1788⟩,⟨Z2651,Z5782,Z2651,Z2651⟩,⟨Z3651,Z6868,Z3651,Z3651⟩⟩,⟨⟨Z943,(R Z4937 u91 91),Z943,Z943⟩,⟨(R u7 Z1995 7),(R (R Z5453 u91 91) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,Z5870,Z2850,Z2850⟩,⟨Z3868,Z7026,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7047,(R u1 Z7 1)⟩,⟨(R Z968 u91 91),(R Z4953 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2032,(R Z5462 u91 91),Z2032,Z2032⟩,⟨Z2856,Z5964,Z2856,Z2856⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,Z7273,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1186,Z5070,Z1186,Z1186⟩,⟨Z2236,Z5580,Z2236,Z2236⟩,⟨(R u57 Z3033 57),Z6404,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4782 u12 12) u76 76),Z7622,(R u65 Z422 65)⟩,⟨(R u95 Z1484 95),(R Z5212 u91 91),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u46 Z2456 46),(R Z5692 u100 100),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3425,Z6743,Z3425,Z3425⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4847 u12 12) u76 76) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5356 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2658,Z5787,Z2658,Z2658⟩,⟨Z3665,Z6874,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4006 u12 12) u76 76),Z7101,(R u65 Z27 65)⟩,⟨Z1024,Z4981,Z1024,Z1024⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5480 u91 91),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6036,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z294,Z4716,Z7329,Z294⟩,⟨Z1223,(R Z5097 u91 91),Z1223,Z1223⟩,⟨Z2259,Z5614,Z2259,Z2259⟩,⟨(R u126 Z3197 126),Z6480,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z483,(R (R (R Z4799 u12 12) u76 76) u91 91),Z7675,Z483⟩,⟨(R u95 Z1640 95),Z5273,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2512 57),(R Z5729 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z6767,Z3503,Z3503⟩⟩,⟨⟨Z799,(R (R Z4865 u12 12) u76 76),Z799,Z799⟩,⟨(R Z1843 u52 52),Z5381,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R Z2716 u100 100) 116),(R Z5818 u109 109),(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨Z3752,Z6897,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4042 u12 12) u76 76),Z7155,(R u65 Z63 65)⟩,⟨Z1075,Z5009,Z1075,Z1075⟩,⟨(R u46 Z2137 46),(R Z5496 u91 91),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2946 57),Z6168,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4749 u12 12) u76 76),Z7416,(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z5132 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z5639,Z2310,Z2310⟩,⟨Z3319,Z6632,Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4815 u12 12) u76 76),Z7731,Z599⟩,⟨(R u65 Z1704 65),Z5295,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5750,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3550,Z6812,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5401,Z1924,Z1924⟩,⟨Z2767,(R Z5834 u109 109),Z2767,Z2767⟩,⟨Z3801,Z6933,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4208 u100 100),Z7221,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z5038,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,(R Z5543 u109 109),Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z6264,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4765 u12 12) u76 76),Z7581,(R u71 Z363 71)⟩,⟨(R u28 Z1399 28),(R Z5169 u109 109),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2407,(R Z5671 u100 100),Z2407,Z2407⟩,⟨Z3359,Z6716,Z3359,Z3359⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4831 u12 12) u76 76),Z7823,(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1761 u100 100),(R Z5317 u91 91),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2637 u52 52),Z5769,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3596,Z6838,Z3596,Z3596⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z4899 u12 12) u76 76),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1972 u110 110),(R Z5441 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2826,Z5853,Z2826,Z2826⟩,⟨Z3835,Z6987,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3927 u100 100),Z7060,(R u1 Z14 1)⟩,⟨Z976,(R Z4957 u91 91),Z976,Z976⟩,⟨Z2041,(R Z5467 u91 91),Z2041,Z2041⟩,⟨Z2866,Z5984,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4500 u100 100),Z7283,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1198,Z5075,Z1198,Z1198⟩,⟨Z2240,(R Z5588 u100 100),Z2240,Z2240⟩,⟨(R u121 Z3047 121),Z6426,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4787 u12 12) u76 76) u100 100),Z7636,(R u65 Z430 65)⟩,⟨(R u95 Z1581 95),Z5230,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2472,(R Z5702 u100 100),Z2472,Z2472⟩,⟨Z3443,Z6749,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z5363,Z1819,Z1819⟩,⟨(R u116 Z2694 116),(R Z5791 u109 109),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3690,Z6880,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4014 u12 12) u76 76),Z7111,(R u65 Z31 65)⟩,⟨Z1044,Z4985,Z1044,Z1044⟩,⟨Z2083,(R (R Z5484 u91 91) u109 109),Z2083,Z2083⟩,⟨Z2908,Z6056,Z2908,Z2908⟩⟩,⟨⟨Z298,(R (R Z4737 u12 12) u76 76),Z7350,Z298⟩,⟨Z1228,(R Z5107 u109 109),Z1228,Z1228⟩,⟨Z2274,Z5621,Z2274,Z2274⟩,⟨Z3228,Z6508,Z3228,Z3228⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4803 u12 12) u76 76) u91 91),Z7707,(R Z487 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5277 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z5733,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,Z6774,Z3519,Z3519⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4869 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1876,Z5388,Z1876,Z1876⟩,⟨Z2735,(R Z5822 u109 109),Z2735,Z2735⟩,⟨Z3762,Z6909,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4076 u100 100),Z7162,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5014,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z2166,(R Z5502 u91 91),Z2166,Z2166⟩,⟨(R u121 Z2950 121),Z6192,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4753 u12 12) u76 76) u91 91),Z7461,(R u7 Z335 7)⟩,⟨(R Z1282 u91 91),(R Z5137 u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5653 u100 100),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3324,Z6656,Z3324,Z3324⟩⟩,⟨⟨Z609,(R (R Z4819 u12 12) u76 76),Z7802,Z609⟩,⟨Z1717,Z5303,Z1717,Z1717⟩,⟨(R u82 Z2596 82),Z5755,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3568,Z6818,Z3568,Z3568⟩⟩,⟨⟨(R u82 Z894 82),(R (R Z4885 u12 12) u76 76),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u46 Z1933 46),Z5417,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z2800 126),Z5838,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3818,Z6940,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4252,Z7232,(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),Z5047,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z5550,Z2219,Z2219⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6276,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4769 u12 12) u76 76) u91 91),Z7585,(R u71 Z367 71)⟩,⟨(R u28 Z1407 28),Z5178,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2417,(R Z5679 u100 100),Z2417,Z2417⟩,⟨Z3376,Z6724,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4835 u12 12) u76 76),Z7831,(R u46 Z656 46)⟩,⟨Z1770,(R Z5325 u91 91),Z1770,Z1770⟩,⟨(R u116 Z2643 116),Z5773,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3619,Z6859,Z3619,Z3619⟩⟩,⟨⟨(R u82 Z915 82),Z4904,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u7 Z1981 7),(R (R (R Z5446 u91 91) u100 100) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2831,Z5859,Z2831,Z2831⟩,⟨Z3854,Z7016,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3980 u12 12) u76 76),Z7064,(R u1 Z18 1)⟩,⟨(R u116 (R u82 Z1000 82) 116),(R Z4961 u91 91),(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨Z2052,(R Z5471 u91 91),Z2052,Z2052⟩,⟨(R Z2874 u103 103),Z6006,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z268,Z4582,Z7294,Z268⟩,⟨Z1205,Z5086,Z1205,Z1205⟩,⟨Z2244,(R Z5600 u109 109),Z2244,Z2244⟩,⟨(R Z3069 u91 91),Z6440,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z459,(R (R (R Z4791 u12 12) u76 76) u109 109),Z7661,Z459⟩,⟨(R u95 (R (R Z1600 u79 79) u91 91) 95),(R Z5248 u100 100),(R u95 (R (R Z1600 u79 79) u91 91) 95),(R u95 (R (R Z1600 u79 79) u91 91) 95)⟩,⟨Z2489,Z5711,Z2489,Z2489⟩,⟨Z3470,Z6757,Z3470,Z3470⟩⟩,⟨⟨Z762,(R (R Z4857 u12 12) u76 76),Z762,Z762⟩,⟨Z1825,Z5373,Z1825,Z1825⟩,⟨(R u116 Z2701 116),Z5797,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3713,Z6886,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4022 u12 12) u76 76),Z7127,Z35⟩,⟨Z1051,(R Z4993 u100 100),Z1051,Z1051⟩,⟨(R u57 Z2095 57),(R Z5488 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2916 116),Z6080,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4741 u12 12) u76 76),Z7383,(R u7 Z306 7)⟩,⟨Z1232,(R Z5115 u100 100),Z1232,Z1232⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5628 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6520,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4807 u12 12) u76 76) u91 91),Z7714,(R Z492 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5286 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z5737,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,Z6785,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4873 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z5392 u109 109),Z1895,Z1895⟩,⟨Z2746,(R Z5826 u109 109),Z2746,Z2746⟩,⟨Z3778,Z6913,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4123,Z7177,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1109 82),Z5019,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2186,Z5511,Z2186,Z2186⟩,⟨(R u121 Z2954 121),Z6212,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4757 u12 12) u76 76),Z7469,(R u7 Z339 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5147,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5661 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3331,Z6680,Z3331,Z3331⟩⟩,⟨⟨Z621,(R (R Z4823 u12 12) u76 76),Z7809,Z621⟩,⟨Z1729,Z5307,Z1729,Z1729⟩,⟨(R u82 Z2605 82),(R Z5761 u109 109),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3583,Z6825,Z3583,Z3583⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z4889 u12 12) u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1956,(R Z5430 u91 91),Z1956,Z1956⟩,⟨(R u126 Z2809 126),Z5843,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3825,Z6965,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4334 u91 91),Z7244,(R Z188 u76 76)⟩,⟨(R u71 Z1165 71),Z5056,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2223,(R Z5563 u109 109),Z2223,Z2223⟩,⟨(R u57 Z3019 57),Z6300,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z386,(R (R Z4774 u12 12) u76 76),Z7607,Z386⟩,⟨(R u28 Z1416 28),Z5187,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2427,(R (R Z5683 u100 100) u109 109),Z2427,Z2427⟩,⟨Z3385,Z6730,Z3385,Z3385⟩⟩,⟨⟨Z679,(R (R (R Z4839 u12 12) u76 76) u100 100),Z679,Z679⟩,⟨Z1779,Z5342,Z1779,Z1779⟩,⟨(R u116 Z2647 116),Z5778,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3645,Z6864,Z3645,Z3645⟩⟩,⟨⟨Z938,(R Z4929 u109 109),Z938,Z938⟩,⟨(R u7 Z1990 7),(R (R Z5450 u91 91) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,Z5866,Z2839,Z2839⟩,⟨Z3861,Z7022,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3992 u12 12) u76 76) u91 91),Z7075,(R u65 Z22 65)⟩,⟨(R u116 (R u82 Z1009 82) 116),Z4966,(R u116 (R u82 Z1009 82) 116),(R u116 (R u82 Z1009 82) 116)⟩,⟨Z2070,(R Z5475 u91 91),Z2070,Z2070⟩,⟨Z2878,Z6020,Z2878,Z2878⟩⟩,⟨⟨Z287,(R Z4644 u109 109),Z7302,Z287⟩,⟨Z1213,(R Z5091 u91 91),Z1213,Z1213⟩,⟨Z2250,Z5610,Z2250,Z2250⟩,⟨(R (R Z3120 u92 92) u128 128),Z6468,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4795 u12 12) u76 76),Z7668,(R Z466 u12 12)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),Z5266,(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5718,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3475,Z6761,Z3475,Z3475⟩⟩,⟨⟨Z782,(R (R Z4861 u12 12) u76 76),Z782,Z782⟩,⟨Z1833,Z5377,Z1833,Z1833⟩,⟨(R u116 Z2710 116),Z5811,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3722,Z6893,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4031 u12 12) u76 76),Z7148,(R u1 Z40 1)⟩,⟨Z1070,(R Z5000 u100 100),Z1070,Z1070⟩,⟨(R u121 Z2123 121),(R Z5492 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2928 u128 128),Z6120,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4745 u12 12) u76 76),Z7388,(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5127 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2297 46),Z5632,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u95 Z3257 95),Z6608,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z519,(R (R (R Z4811 u12 12) u76 76) u91 91),Z7720,Z519⟩,⟨(R u65 Z1698 65),(R Z5290 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z5742,Z2560,Z2560⟩,⟨Z3545,Z6806,Z3545,Z3545⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5396 u109 109),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2758,(R Z5830 u109 109),Z2758,Z2758⟩,⟨Z3784,Z6924,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4171,Z7185,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1121 82),(R Z5032 u109 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2194,(R Z5527 u100 100),Z2194,Z2194⟩,⟨(R u121 Z2958 121),Z6236,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4761 u12 12) u76 76),Z7567,(R u7 Z343 7)⟩,⟨(R u28 Z1350 28),Z5151,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u46 Z2370 46),(R Z5666 u100 100),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3352,Z6708,Z3352,Z3352⟩⟩,⟨⟨Z631,(R (R Z4827 u12 12) u76 76),Z7818,Z631⟩,⟨Z1755,Z5311,Z1755,Z1755⟩,⟨Z2631,(R Z5765 u109 109),Z2631,Z2631⟩,⟨Z3589,Z6833,Z3589,Z3589⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z4893 u12 12) u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1963,(R Z5436 u91 91),Z1963,Z1963⟩,⟨(R u126 Z2816 126),Z5848,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3829,Z6974,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4376 u100 100),Z7266,(R (R Z192 u76 76) u100 100)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5063,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2232,Z5574,Z2232,Z2232⟩,⟨(R u57 Z3029 57),Z6328,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4778 u12 12) u76 76),Z7614,(R u1 Z398 1)⟩,⟨Z1464,Z5198,Z1464,Z1464⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R Z5688 u100 100),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨Z3413,Z6737,Z3413,Z3413⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1789,(R Z5352 u100 100),Z1789,Z1789⟩,⟨Z2652,Z5783,Z2652,Z2652⟩,⟨Z3653,Z6869,Z3653,Z3653⟩⟩,⟨⟨Z944,(R Z4940 u100 100),Z944,Z944⟩,⟨(R u7 Z1996 7),(R Z5454 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,Z5871,Z2851,Z2851⟩,⟨Z3875,Z7028,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35431 ok35431)
