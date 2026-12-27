import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s24529 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6862999537914772619308) (lf 155653) (lf 155653)) (node (lf 11879702699) (lf 1130507971215212582) (lf 11879702699) (lf 11879702699)) (lf 119311441748119) (lf 3187075)) (node (node (lf 3288473609) (lf 126455917625396) (lf 3288473609) (lf 3288473609)) (node (lf 991285) (lf 8781623031379431981064) (lf 991285) (lf 991285)) (lf 1585320401457348696) (lf 3391829)) (node (node (lf 729097) (lf 8855473095452583051340) (lf 729097) (lf 729097)) (lf 1630279) (lf 7315480619) (lf 123155772080156)) (node (node (lf 125906229436579) (lf 1130517864806744072) (lf 125906229436579) (lf 125906229436579)) (lf 5436465223) (lf 2023651) (lf 102266661453876))) (node (node (node (lf 1409359877) (lf 8486340038001930223660) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 1130507971886301232) (lf 11879702701) (lf 11879702701)) (lf 66526426882133) (lf 3326221)) (node (node (lf 3422773267) (lf 8412634131997808754742) (lf 3422773267) (lf 3422773267)) (node (lf 4094074909) (lf 6124994649384040972300) (lf 4094074909) (lf 4094074909)) (lf 15504023779) (lf 3457381)) (node (node (lf 10537361557) (lf 9150621005030519259220) (lf 10537361557) (lf 10537361557)) (lf 1712327) (lf 7315693645) (lf 98966515908636)) (node (node (lf 127005875364007) (lf 1130517865075179532) (lf 127005875364007) (lf 127005875364007)) (lf 14966972615) (lf 2007269) (lf 125356540198966))) (node (node (node (lf 9664798852) (lf 131952938975276) (lf 9664798852) (lf 9664798852)) (node (lf 12550824099) (lf 1130514570432561222) (lf 12550824099) (lf 12550824099)) (lf 16711885013) (lf 3326235)) (node (node (lf 99516339626131) (lf 9150593966940080570422) (lf 99516339626131) (lf 99516339626131)) (node (lf 2105535) (lf 7453367392674450538516) (lf 2105535) (lf 2105535)) (lf 56631493189671) (lf 3359091)) (node (node (lf 1564831) (lf 131956697071716) (lf 1564831) (lf 1564831)) (lf 113813212455107) (lf 132507192058063) (lf 9150422815860589019164)) (node (node (lf 102266259734699) (lf 1130493676490096662) (lf 102266259734699) (lf 102266259734699)) (lf 14027432081) (lf 16577781975) (lf 125358016593996))) (node (node (node (lf 918828892453707908) (lf 8264979113515059462196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691307031) (lf 7231754255613330292744) (lf 3691307031) (lf 3691307031)) (lf 1008927826794610844) (lf 3309887)) (node (node (lf 10256777044239291965458) (lf 8265096220299510841420) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 55531042086981) (lf 7453367393773962166294) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941351) (lf 3473789)) (node (node (lf 2885984291) (lf 138000521404464) (lf 2885984291) (lf 2885984291)) (lf 121510062301387) (lf 16175177905) (lf 136349911810076)) (node (node (lf 792728653582860428) (lf 1130511268944838682) (lf 792728653582860428) (lf 792728653582860428)) (lf 102762974726246480931749908) (lf 2105581) (lf 1835104)))) (node (node (node (node (lf 548883) (lf 8264952087519248678956) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 1130522264866586662) (lf 11745452199) (lf 11745452199)) (lf 135804250415255) (lf 3252619)) (node (node (lf 1187981) (lf 8486511179185817124916) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 6124985642184786214924) (lf 34638576050203) (lf 34638576050203)) (lf 15101321433) (lf 3424599)) (node (node (lf 1270046982769180699) (lf 8855401042256591503444) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1468229559387799623) (lf 1630363545496207434) (lf 6641602571436743295004)) (node (node (lf 125906229436549) (lf 666609718516678668) (lf 125906229436549) (lf 125906229436549)) (lf 6375989323) (lf 2056403) (lf 1474612))) (node (node (node (lf 9463472261) (lf 8412634126500250615852) (lf 9463472261) (lf 9463472261)) (node (lf 16174686381) (lf 1130522265537675312) (lf 16174686381) (lf 16174686381)) (lf 8120901719) (lf 3260687)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 4228341807) (lf 7453160222693544607756) (lf 4228341807) (lf 4228341807)) (lf 15504007331) (lf 3457383)) (node (node (lf 14832345237) (lf 131955757547606) (lf 14832345237) (lf 14832345237)) (lf 1630345) (lf 16175177933) (lf 8855247889082935050268)) (node (node (lf 126456052433063) (lf 1130488178797658132) (lf 126456052433063) (lf 126456052433063)) (lf 1712209) (lf 991351) (lf 112162668904506))) (node (node (node (lf 9887797121271134814221) (lf 8855464070661142249516) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 4094074901) (lf 1130517869235929162) (lf 4094074901) (lf 4094074901)) (lf 6510321749) (lf 3227943)) (node (node (lf 117108525670533) (lf 7896161328929044070458) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 8191327227616722354196) (lf 4765294659) (lf 4765294659)) (lf 13208400242012121219110) (lf 3375481)) (node (node (lf 14966579355) (lf 136355548954736) (lf 14966579355) (lf 14966579355)) (lf 13691871426) (lf 1080995317645164718) (lf 8412634117704157593628)) (node (node (lf 26941055131685) (lf 1130507970141470742) (lf 26941055131685) (lf 26941055131685)) (lf 15101206673) (lf 8121147481) (lf 1736788))) (node (node (node (lf 647215) (lf 8412634130898297126964) (lf 647215) (lf 647215)) (node (lf 100617327796375) (lf 7969660047360073564168) (lf 100617327796375) (lf 100617327796375)) (lf 12913153249393488019486) (lf 3211591)) (node (node (lf 117658348609682) (lf 117661435084876) (lf 117658348609682) (lf 117658348609682)) (node (lf 125907840311491) (lf 8191327228716233981974) (lf 125907840311491) (lf 125907840311491)) (lf 16175128805) (lf 3383707)) (node (node (lf 12013838499) (lf 138004682154094) (lf 12013838499) (lf 12013838499)) (lf 121509793849485) (lf 9445818464107209818288) (lf 8855464061865049227292)) (node (node (lf 1062946280693858444) (lf 1130522264061280282) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9003002018649834406036) (lf 1153058959936815324) (lf 2031736)))) (node (node (node (node (lf 1335429) (lf 9150395803058917769260) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 1130507971483648042) (lf 16040452263) (lf 16040452263)) (lf 122609976533143) (lf 3514795)) (node (node (lf 11879456905) (lf 9150611980239078457396) (lf 11879456905) (lf 11879456905)) (node (lf 1126004372998078634) (lf 7231790286609372577804) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15101305041) (lf 3375457)) (node (node (lf 86871888846994) (lf 136353669906516) (lf 86871888846994) (lf 86871888846994)) (lf 15503909063) (lf 1941613) (lf 94568469331996)) (node (node (lf 1026919682161262724) (lf 1130488178260787212) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 7449862223) (lf 1728691) (lf 131953475846196))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 1130512370872401982) (lf 3959873587) (lf 3959873587)) (lf 8120967257) (lf 3227927)) (node (node (lf 14161207443) (lf 8486466144289054965814) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 8191029990041315360788) (lf 12819325111) (lf 12819325111)) (lf 13134604257418382426148) (lf 3457387)) (node (node (lf 2080595991) (lf 8486529212276024311894) (lf 2080595991) (lf 2080595991)) (lf 1613961) (lf 15906480301) (lf 7822239228152575868956)) (node (node (lf 3959808043) (lf 1130500273425743892) (lf 3959808043) (lf 3959808043)) (lf 12396716473473078771728) (lf 974951) (lf 125356808634426))) (node (node (node (lf 95118293049477) (lf 6863008549512073887796) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152566751396) (lf 1130534362313244752) (lf 134152566751396) (lf 134152566751396)) (lf 6241820701) (lf 3309867)) (node (node (lf 954848892909928580) (lf 9150548933142830039098) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 6493992586751244533782) (lf 13624713411) (lf 13624713411)) (lf 16040911047) (lf 3473785)) (node (node (lf 1302685) (lf 8855473106447699329120) (lf 1302685) (lf 1302685)) (lf 51132727140427) (lf 1657386792662171728) (lf 8265096193911231774748)) (node (node (lf 26941055082509) (lf 1130522263792844822) (lf 26941055082509) (lf 26941055082509)) (lf 14430150867) (lf 2056379) (lf 131955623329876))) (node (node (node (lf 1695889) (lf 8412670159695316156468) (lf 1695889) (lf 1695889)) (node (lf 1107989974220161190) (lf 8781325793804024987656) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1008928926440472734) (lf 3342663)) (node (node (lf 1543675913) (lf 126457528238156) (lf 1543675913) (lf 1543675913)) (node (lf 15369674949) (lf 8781650096957661364312) (lf 15369674949) (lf 15369674949)) (lf 1974503) (lf 3506559)) (node (node (lf 15235080355) (lf 1130488177992351752) (lf 15235080355) (lf 15235080355)) (lf 8707854109071898132676) (lf 811059) (lf 102266124582956)) (node (node (lf 4228259887) (lf 1130496975964553252) (lf 4228259887) (lf 4228259887)) (lf 1761367) (lf 210014640652350) (lf 136354475212896)))) (node (node (node (node (lf 1597603) (lf 8486322023603420708908) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795126800) (lf 1130517867088445482) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9076770979996205891734) (lf 3293449)) (node (node (lf 14027202705) (lf 8486340043499488362550) (lf 14027202705) (lf 14027202705)) (node (lf 4094124085) (lf 7969660049559096819724) (lf 4094124085) (lf 4094124085)) (lf 1859683) (lf 3514795)) (node (node (lf 1286173) (lf 8486529211176512684116) (lf 1286173) (lf 1286173)) (lf 14564253893) (lf 892973) (lf 9150359765465805717532)) (node (node (lf 1324114368627269666) (lf 1130500272888872972) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 16040730831) (lf 958565) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 9150548925446248644652) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 1130525565012131902) (lf 12148170899) (lf 12148170899)) (lf 15101272279) (lf 3195163)) (node (node (lf 3557007381) (lf 126456051843126) (lf 3557007381) (lf 3557007381)) (node (lf 12819292319) (lf 8191093040436098662420) (lf 12819292319) (lf 12819292319)) (lf 15369789605) (lf 3441009)) (node (node (lf 6375596055) (lf 9150666042126304673878) (lf 6375596055) (lf 6375596055)) (lf 1777801) (lf 925807) (lf 102265050841116)) (node (node (lf 102815948431523) (lf 1130517865612050452) (lf 102815948431523) (lf 102815948431523)) (lf 16174948559) (lf 7986798647) (lf 116561923440716))) (node (node (node (lf 774704907479523460) (lf 8855256909476329340980) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1499191) (lf 5460866824533992112136) (lf 1499191) (lf 1499191)) (lf 15101304989) (lf 3522869)) (node (node (lf 954862087519248516) (lf 8412724206189379584058) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 14161633475) (lf 6494019608349008805910) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 3375485)) (node (node (lf 1843345) (lf 9150666049822886068324) (lf 1843345) (lf 1843345)) (lf 44535388872717) (lf 16175194289) (lf 117658213859356)) (node (node (lf 95119232770189) (lf 1130494776270176282) (lf 95119232770189) (lf 95119232770189)) (lf 14430134419) (lf 1711431637323710524) (lf 125358687682646))) (node (node (node (lf 113261375897744) (lf 8412679166894570913844) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076653868811560468630) (lf 7453367386077380771848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843297) (lf 3178833)) (node (node (lf 729111) (lf 8855446073854818779212) (lf 729111) (lf 729111)) (lf 117111747289221) (lf 2040037) (lf 102265050841116)) (node (node (lf 55528894341157) (lf 1130500272620437512) (lf 55528894341157) (lf 55528894341157)) (lf 8707854107422429315212) (lf 2007267) (lf 123156845821996)) (node (node (lf 7449468971) (lf 1130525563267301412) (lf 7449468971) (lf 7449468971)) (lf 52232641470535) (lf 2105593) (lf 131956831289446))))) (node (node (node (node (node (lf 286725) (lf 7527082324569524437036) (lf 286725) (lf 286725)) (node (lf 11879702695) (lf 1130512369261789222) (lf 11879702695) (lf 11879702695)) (lf 122610110881991) (lf 3195139)) (node (node (lf 5435957257) (lf 131953475846196) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 5534689831825006821388) (lf 1531963) (lf 1531963)) (lf 1585320401323098192) (lf 3424597)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 1468220762757849154) (lf 7449894955) (lf 125354795368476)) (node (node (lf 99517413499013) (lf 1130522262853320712) (lf 99517413499013) (lf 99517413499013)) (lf 6376005711) (lf 2023635) (lf 112162266251316))) (node (node (node (lf 2483101701) (lf 8855274919476792344620) (lf 2483101701) (lf 2483101701)) (node (lf 132503030849709) (lf 1130512369932877872) (lf 132503030849709) (lf 132503030849709)) (lf 5973401685) (lf 3162383)) (node (node (lf 5570256915) (lf 8486421108292781178934) (lf 5570256915) (lf 5570256915)) (node (lf 4094009373) (lf 6272568601973985820684) (lf 4094009373) (lf 4094009373)) (lf 15369789635) (lf 3506533)) (node (node (lf 10537361549) (lf 9150666041026793046100) (lf 10537361549) (lf 10537361549)) (lf 14027382921) (lf 7315693613) (lf 8264952078723155656732)) (node (node (lf 100067236438178) (lf 1130525561656688652) (lf 100067236438178) (lf 100067236438178)) (lf 16040714439) (lf 2007253) (lf 126456051843126))) (node (node (node (lf 1155085) (lf 136350985551916) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 1130517868967493702) (lf 12550824083) (lf 12550824083)) (lf 16711950553) (lf 3490077)) (node (node (lf 117108525670547) (lf 9150620988537844842550) (lf 117108525670547) (lf 117108525670547)) (node (lf 2105521) (lf 7674728321559367811092) (lf 2105521) (lf 2105521)) (lf 61029808136231) (lf 3391859)) (node (node (lf 1826975) (lf 136354743648356) (lf 1826975) (lf 1826975)) (lf 113263389532354) (lf 131957436235982) (lf 7822338307344378200092)) (node (node (lf 102266125508770) (lf 1130494776001740822) (lf 102266125508770) (lf 102266125508770)) (lf 132506252353741) (lf 16577781943) (lf 126457528238156))) (node (node (node (lf 253969) (lf 8412553066105004310580) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 7453115184498247565320) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3350935)) (node (node (lf 118209782145171) (lf 8412670172889455689804) (lf 118209782145171) (lf 118209782145171)) (node (lf 14295802051) (lf 7674728322658879438870) (lf 14295802051) (lf 14295802051)) (lf 131407143297191) (lf 3506557)) (node (node (lf 2886000675) (lf 138001460928574) (lf 2886000675) (lf 2886000675)) (lf 114912724082829) (lf 17248952529) (lf 8412724189696705167388)) (node (node (lf 1062946280693907620) (lf 1130512368456482842) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 102762974726248130400518164) (lf 2105565) (lf 1867876)))) (node (node (node (node (lf 548899) (lf 8412526040109193527340) (lf 548899) (lf 548899)) (node (lf 12819226795) (lf 1130525563401519142) (lf 12819226795) (lf 12819226795)) (lf 122609976631495) (lf 3318163)) (node (node (lf 11879456909) (lf 9150593965840568942644) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 6272559594774731063308) (lf 32439015923739) (lf 32439015923739)) (lf 141302345490641) (lf 3490135)) (node (node (lf 1270046982769172498) (lf 9150548947436481200212) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 12027736550504854511682) (lf 1630363545496207402) (lf 6715389547731715719196)) (node (node (lf 810742502000967812) (lf 1103463281961631756) (lf 810742502000967812) (lf 810742502000967812)) (lf 7449731147) (lf 2056371) (lf 123157382692916))) (node (node (node (lf 10000343173) (lf 8855355984270085161004) (lf 10000343173) (lf 10000343173)) (node (lf 132503030833297) (lf 1130525564072607792) (lf 132503030833297) (lf 132503030833297)) (lf 66526963769429) (lf 3293455)) (node (node (lf 14161191059) (lf 8412670160794827784246) (lf 14161191059) (lf 14161191059)) (node (lf 4228341791) (lf 7674521151578461880332) (lf 4228341791) (lf 4228341791)) (lf 1035953273856082082) (lf 3359083)) (node (node (lf 14832345229) (lf 136353804124246) (lf 14832345229) (lf 14832345229)) (lf 1712325) (lf 16175177901) (lf 9150395794262824747036)) (node (node (lf 1035927981531652258) (lf 1130493676355878932) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 62128917192781) (lf 8121147495) (lf 116560715481146))) (node (node (node (lf 95118293082253) (lf 9150611975841031946284) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557072917) (lf 1130525565817438282) (lf 3557072917) (lf 3557072917)) (lf 6510321741) (lf 3309863)) (node (node (lf 117110136348821) (lf 8855392020763685584954) (lf 117110136348821) (lf 117110136348821)) (node (lf 5033746499) (lf 8781623037976501747732) (lf 5033746499) (lf 5033746499)) (lf 15504007367) (lf 3408249)) (node (node (lf 12819095703) (lf 8486529217773582450784) (lf 12819095703) (lf 12819095703)) (lf 13826089154) (lf 131407076245678) (lf 8855355975473992138780)) (node (node (lf 33538393350187) (lf 1130512368188047382) (lf 33538393350187) (lf 33538393350187)) (lf 16174948497) (lf 1693419988264583256) (lf 123159530176596))) (node (node (node (lf 1216014783430770704) (lf 8486421107193269551156) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015642742935) (lf 8191020976244990836744) (lf 105015642742935) (lf 105015642742935)) (lf 123710025162959) (lf 3227975)) (node (node (lf 117659959222418) (lf 8412679180088710447180) (lf 117659959222418) (lf 117659959222418)) (node (lf 125908377182403) (lf 8781623039076013375510) (lf 125908377182403) (lf 125908377182403)) (lf 16711999717) (lf 3408255)) (node (node (lf 15235063971) (lf 1130480481410842632) (lf 15235063971) (lf 15235063971)) (lf 130305886871693) (lf 974947) (lf 9150611967044938924060)) (node (node (lf 1433647) (lf 1130525562596212762) (lf 1433647) (lf 1433647)) (lf 9002984002601856041108) (lf 7986733119) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 6863008545114027376684) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 1130511270018580522) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061571270) (lf 3383707)) (node (node (lf 14026940553) (lf 8855473082258443518004) (lf 14026940553) (lf 14026940553)) (node (lf 1126004372998078618) (lf 7305577262904345001996) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15101272273) (lf 3408225)) (node (node (lf 102265185861787) (lf 8486511196778003169364) (lf 102265185861787) (lf 102265185861787)) (lf 118211393151171) (lf 925805) (lf 8412490002516081475612)) (node (node (lf 1026919682631049348) (lf 1130493675819008012) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14027448523) (lf 9224480056518695862450) (lf 136351522422836))) (node (node (node (lf 11074117765) (lf 9150539918246993887276) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 1130514569895690302) (lf 12282405043) (lf 12282405043)) (lf 123709622509781) (lf 3277079)) (node (node (lf 14161240211) (lf 9150548930943806783542) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 8781325800401094754324) (lf 12819325103) (lf 12819325103)) (lf 13134604253569890156580) (lf 3285391)) (node (node (lf 4228112411) (lf 8855464093750886432854) (lf 4228112411) (lf 4228112411)) (lf 1777873) (lf 1080994217999302828) (lf 8412535038512355262492)) (node (node (lf 10994520702001000833058) (lf 1130507970007253012) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14027448525) (lf 974935) (lf 126456320278586))) (node (node (node (lf 112710479093893) (lf 7896026217641687826484) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152566751380) (lf 1071975466422616152) (lf 134152566751380) (lf 134152566751380)) (lf 6241755165) (lf 3178801)) (node (node (lf 954862087519248530) (lf 123157785346106) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 14161584323) (lf 7969741119849947774998) (lf 14161584323) (lf 14161584323)) (lf 16040911015) (lf 3506553)) (node (node (lf 1843359) (lf 9150621011627589025888) (lf 1843359) (lf 1843359)) (lf 44535388921869) (lf 1657386792662171696) (lf 8412670146501176623132)) (node (node (lf 97318390292645) (lf 1130525562327777302) (lf 97318390292645) (lf 97318390292645)) (lf 14295916739) (lf 893021) (lf 136353669906516))) (node (node (node (lf 1433759) (lf 8855392017465150701620) (lf 1433759) (lf 1433759)) (node (lf 1107989974220161174) (lf 6272631650169745866760) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123160269340830) (lf 3195211)) (node (node (lf 188437) (lf 131955086458956) (lf 188437) (lf 188437)) (lf 14295801989) (lf 2040039) (lf 94568469331996)) (node (node (lf 12013887651) (lf 1130493675550572552) (lf 12013887651) (lf 12013887651)) (lf 8117504253868195217548) (lf 13651122103079349665842) (lf 116559775957036)) (node (node (lf 7449485359) (lf 1130500274499485732) (lf 7449485359) (lf 7449485359)) (lf 52232775721031) (lf 210014640521278) (lf 126459138850916)))) (node (node (node (node (lf 106663500726404) (lf 7527109346167288709164) (lf 106663500726404) (lf 106663500726404)) (node (lf 11216124826914795126800) (lf 1130522265135022122) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9076798001593970114710) (lf 3326217)) (node (node (lf 1204243) (lf 7822338321638029361206) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 8191020978444014092300) (lf 4094124077) (lf 4094124077)) (lf 6913040483) (lf 3375461)) (node (node (lf 15944730714125) (lf 8855464092651374805076) (lf 15944730714125) (lf 15944730714125)) (lf 1630405) (lf 7584194661) (lf 6862999529118679597084)) (node (node (lf 1324114369164197927) (lf 1130507969470382092) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 13893198023) (lf 958549) (lf 117659958689846))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 1130534361105285182) (lf 12550856883) (lf 12550856883)) (lf 16711885015) (lf 3244315)) (node (node (lf 5704491029) (lf 131953610063926) (lf 5704491029) (lf 5704491029)) (node (lf 860289795624386718) (lf 8781388850795878055956) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369543845) (lf 3457393)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (lf 972891882010476680) (lf 7584211047) (lf 8264979100320919928860)) (node (node (lf 102816082649251) (lf 1130525562193559572) (lf 102816082649251) (lf 102816082649251)) (lf 132506252353743) (lf 7986667575) (lf 117661435084876))) (node (node (node (lf 918820095555379332) (lf 7527109350565335220276) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3691405335) (lf 6051162634893771505672) (lf 3691405335) (lf 3691405335)) (lf 14832804045) (lf 3391803)) (node (node (lf 1237015) (lf 9150593969139103825978) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 7969849206241004863510) (lf 15235375299) (lf 15235375299)) (lf 131407143526567) (lf 3391869)) (node (node (lf 123155906789520) (lf 9150666050922397696102) (lf 123155906789520) (lf 123155906789520)) (lf 51132727140365) (lf 141303419363537) (lf 9150548916650155622428)) (node (node (lf 97318390243469) (lf 1130496975293464602) (lf 97318390243469) (lf 97318390243469)) (lf 1744981) (lf 2105595) (lf 126458199326806))) (node (node (node (lf 1187857) (lf 8855401024664405458996) (lf 1187857) (lf 1187857)) (node (lf 450613) (lf 7674728314962298044424) (lf 450613) (lf 450613)) (lf 53332690051153) (lf 3244369)) (node (node (lf 172041) (lf 9150593979034708475980) (lf 172041) (lf 172041)) (lf 125907840311429) (lf 2040049) (lf 112160655638556)) (node (node (lf 10773348923200854310916) (lf 1130507969201946632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8707854109071898083468) (lf 2007251) (lf 126455380754476)) (node (node (lf 4228243495) (lf 1130534359360454692) (lf 4228243495) (lf 4228243495)) (lf 65427317907527) (lf 17248952545) (lf 136354877866086))))) (node (node (node (node (node (lf 548869) (lf 7822230229749414133804) (lf 548869) (lf 548869)) (node (lf 12819243183) (lf 1130514568285077542) (lf 12819243183) (lf 12819243183)) (lf 122610110881943) (lf 3219847)) (node (node (lf 5436219409) (lf 136351522422836) (lf 5436219409) (lf 5436219409)) (node (lf 33539064422427) (lf 5682263784414951669772) (lf 33539064422427) (lf 33539064422427)) (lf 123710025212113) (lf 3490133)) (node (node (lf 10404224882845128286226) (lf 8265105231896812109908) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1468229558850871362) (lf 7449698347) (lf 131951865233436)) (node (node (lf 125906229502117) (lf 1130525561388253192) (lf 125906229502117) (lf 125906229502117)) (lf 7449747535) (lf 2023603) (lf 116560312827956))) (node (node (node (lf 4630585349) (lf 9150422824656682041388) (lf 4630585349) (lf 4630585349)) (node (lf 16174686383) (lf 1130514568956166192) (lf 16174686383) (lf 16174686383)) (lf 66526963769431) (lf 3211535)) (node (node (lf 10134659219) (lf 8855355989767643299894) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 6493929530858903093260) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3408231)) (node (node (lf 86322065875085) (lf 125358687682646) (lf 86322065875085) (lf 86322065875085)) (lf 1777863) (lf 7315497005) (lf 8412526031313100505116)) (node (node (lf 126455515504802) (lf 1130534357749841932) (lf 126455515504802) (lf 126455515504802)) (lf 16040845519) (lf 2007221) (lf 131953610063926))) (node (node (node (lf 42334217805837) (lf 8412724198492798189612) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1130525565549002822) (lf 1482805) (lf 1482805)) (lf 1117015867454570708) (lf 3309861)) (node (node (lf 117110136283283) (lf 112162668904506) (lf 117110136283283) (lf 117110136283283)) (node (lf 17181425840) (lf 7674755343157132083220) (lf 17181425840) (lf 17181425840)) (lf 65427854647335) (lf 3473779)) (node (node (lf 10671579287) (lf 131956831289446) (lf 10671579287) (lf 10671579287)) (lf 113263389532354) (lf 131957436235950) (lf 112160655638556)) (node (node (lf 102266259726498) (lf 1130496975025029142) (lf 102266259726498) (lf 102266259726498)) (lf 132505178579089) (lf 16577650871) (lf 136353133035596))) (node (node (node (lf 385055) (lf 8486340042399976734772) (lf 385055) (lf 385055)) (node (lf 105015642841255) (lf 7674476113383164837896) (lf 105015642841255) (lf 105015642841255)) (lf 6510338135) (lf 3547567)) (node (node (lf 118209782210711) (lf 8855392030659290234956) (lf 118209782210711) (lf 118209782210711)) (node (lf 15369543875) (lf 7969885235038023893014) (lf 15369543875) (lf 15369543875)) (lf 135805189808295) (lf 3539325)) (node (node (lf 11208532131) (lf 138001997799494) (lf 11208532131) (lf 11208532131)) (lf 121509793849541) (lf 17248952497) (lf 8855446047466539712540)) (node (node (lf 1062946280693907596) (lf 1130514567479771162) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 119311307415701) (lf 2007261) (lf 1884262)))) (node (node (node (node (lf 1161964990027153412) (lf 8486313016404165951532) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040452267) (lf 1130534359494672422) (lf 16040452267) (lf 16040452267)) (lf 122609976631447) (lf 3350935)) (node (node (lf 14026940557) (lf 8486529193584326639668) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455804051498) (lf 6493920523659648335884) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 15101321425) (lf 3211615)) (node (node (lf 102815008792731) (lf 123159530176596) (lf 102815008792731) (lf 102815008792731)) (lf 14430036163) (lf 1630363545496010794) (lf 6862963500321660567580)) (node (node (lf 1026919682631049378) (lf 1130484879725854732) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6375989319) (lf 1859795) (lf 125356405981236))) (node (node (node (lf 11074084997) (lf 9150503889449974857772) (lf 11074084997) (lf 11074084997)) (node (lf 1080961229026328720) (lf 1130534360165761072) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6510288981) (lf 3326223)) (node (node (lf 10403111059) (lf 9150539923744552026166) (lf 10403111059) (lf 10403111059)) (node (lf 4228309039) (lf 7969669056758351577100) (lf 4228309039) (lf 4228309039)) (lf 1876069) (lf 3391851)) (node (node (lf 990878240020267148) (lf 8412724221582542372950) (lf 990878240020267148) (lf 990878240020267148)) (lf 1777861) (lf 15906676941) (lf 6863008536317934354460)) (node (node (lf 1400875) (lf 1130494775867523092) (lf 1400875) (lf 1400875)) (lf 12396644407632502292496) (lf 8121147479) (lf 1523770))) (node (node (node (lf 112710479126669) (lf 9150620983040286703660) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661720085) (lf 1130534361910591562) (lf 33538661720085) (lf 33538661720085)) (lf 6510321693) (lf 3326247)) (node (node (lf 117110136283269) (lf 9150539925943575281722) (lf 117110136283269) (lf 117110136283269)) (node (lf 5570617411) (lf 8781650059574266019860) (lf 5570617411) (lf 5570617411)) (lf 15504007335) (lf 3424633)) (node (node (lf 14966579351) (lf 8855464099248444571744) (lf 14966579351) (lf 14966579351)) (lf 1679437) (lf 1974385) (lf 9150503880653881835548)) (node (node (lf 26941055131661) (lf 1130514567211335702) (lf 26941055131661) (lf 26941055131661)) (lf 1728595) (lf 17249018073) (lf 125358553464916))) (node (node (node (lf 1302673) (lf 8855355988668131672116) (lf 1302673) (lf 1302673)) (node (lf 135801968320663) (lf 8781316786604770230280) (lf 135801968320663) (lf 135801968320663)) (lf 123710025162911) (lf 3260743)) (node (node (lf 117659959279767) (lf 8855401037858544992332) (lf 117659959279767) (lf 117659959279767)) (node (lf 14295867589) (lf 7969849215037097885734) (lf 14295867589) (lf 14295867589)) (lf 1892581) (lf 3441023)) (node (node (lf 11476983971) (lf 1130484879457419272) (lf 11476983971) (lf 11476983971)) (lf 114912724033677) (lf 974931) (lf 98967589650476)) (node (node (lf 3288719403) (lf 1130534358689366042) (lf 3288719403) (lf 3288719403)) (lf 9003002017000365523092) (lf 7449862207) (lf 126458870415456)))) (node (node (node (node (lf 1335443) (lf 7822239236948668891180) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 1130512369530224682) (lf 1450033) (lf 1450033)) (lf 8191327264458147414166) (lf 3178761)) (node (node (lf 1450129) (lf 9150620987438333214772) (lf 1450129) (lf 1450129)) (node (lf 1126004372998013082) (lf 7453151215494289850380) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 17248821457) (lf 3440993)) (node (node (lf 102265051635858) (lf 8855446078252865290324) (lf 102265051635858) (lf 102265051635858)) (lf 1035945575865442498) (lf 893029) (lf 8486276978811053899804)) (node (node (lf 1368103) (lf 1130494775330652172) (lf 1368103) (lf 1368103)) (lf 14027448519) (lf 2007157) (lf 102266795671606))) (node (node (node (lf 13221601413) (lf 117659287601196) (lf 13221601413) (lf 13221601413)) (node (lf 12550840499) (lf 1130517868430622782) (lf 12550840499) (lf 12550840499)) (lf 14564384981) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325087) (lf 8781343814799604269076) (lf 12819325087) (lf 12819325087)) (lf 13134604257418382180388) (lf 3375473)) (node (node (lf 6375596059) (lf 9150611998930776129622) (lf 6375596059) (lf 6375596059)) (lf 14564335753) (lf 1957999) (lf 8486322014807327686684)) (node (node (lf 96218878664867) (lf 1130512368053829652) (lf 96218878664867) (lf 96218878664867)) (lf 132505178595533) (lf 974903) (lf 131953878499386))) (node (node (node (lf 112711552835717) (lf 100067638165556) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098977826827436180) (lf 1130534362850115672) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101305045) (lf 3244337)) (node (node (lf 954862087049461892) (lf 126456320278586) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15235326147) (lf 8191102048734865047574) (lf 15235326147) (lf 15235326147)) (lf 16577781959) (lf 3187075)) (node (node (lf 1286289) (lf 8855473108646722584676) (lf 1286289) (lf 1286289)) (lf 42336231399437) (lf 1657386792527724592) (lf 8855392004271011168284)) (node (node (lf 97318390292621) (lf 1130534358420930582) (lf 97318390292621) (lf 97318390292621)) (lf 14295916691) (lf 892989) (lf 1753174))) (node (node (node (lf 1695903) (lf 9150539922645040398388) (lf 1695903) (lf 1695903)) (node (lf 1107986125593821334) (lf 6493992579054663139336) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123160269275294) (lf 3342667)) (node (node (lf 188425) (lf 136353133035596) (lf 188425) (lf 188425)) (lf 15369543813) (lf 16712081637) (lf 98966515908636)) (node (node (lf 15235113123) (lf 1130494775062216712) (lf 15235113123) (lf 15235113123)) (lf 8707800064226900869260) (lf 2023669) (lf 117659287601196)) (node (node (lf 3154468903) (lf 1130507971080994852) (lf 3154468903) (lf 3154468903)) (lf 52232775720983) (lf 17249018097) (lf 131956697071716)))) (node (node (node (node (lf 1089541) (lf 8264979109117012951084) (lf 1089541) (lf 1089541)) (node (lf 1369155862660497424) (lf 1130525563669954602) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 1777753) (lf 3178765)) (node (node (lf 1812111379) (lf 7896125297933001785398) (lf 1812111379) (lf 1812111379)) (node (lf 4094124061) (lf 8781316788803793485836) (lf 4094124061) (lf 4094124061)) (lf 827491) (lf 3391845)) (node (node (lf 51129237069837) (lf 9150611997831264501844) (lf 51129237069837) (lf 51129237069837)) (lf 13356277897) (lf 7584194637) (lf 7527082315773431414812)) (node (node (lf 10847144912193109418018) (lf 1130512367516958732) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14966972619) (lf 958517) (lf 1490998))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 1130512371275055172) (lf 12282388643) (lf 12282388643)) (lf 15101272277) (lf 3277083)) (node (node (lf 5704687637) (lf 136351656640566) (lf 5704687637) (lf 5704687637)) (node (lf 1564849) (lf 8781397857995132813332) (lf 1564849) (lf 1564849)) (lf 9003074083391570215076) (lf 3482023)) (node (node (lf 1302683) (lf 131956428636256) (lf 1302683) (lf 1302683)) (lf 1663051) (lf 909415) (lf 8486340029205837201436)) (node (node (lf 837765199746654370) (lf 1130534358286712852) (lf 837765199746654370) (lf 837765199746654370)) (lf 15101206733) (lf 16712130775) (lf 1671244))) (node (node (node (lf 918828891648401540) (lf 7822257255745224917044) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228309031) (lf 6272523563778688778248) (lf 4228309031) (lf 4228309031)) (lf 14832803997) (lf 3244351)) (node (node (lf 3691241495) (lf 8855473085556978401338) (lf 3691241495) (lf 3691241495)) (node (lf 8338874188302428700867) (lf 8191210135125922136086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 127008828350631) (lf 3416479)) (node (node (lf 1335331) (lf 137997837049864) (lf 1335331) (lf 1335331)) (lf 100344827939107644646129676) (lf 132507191877809) (lf 123155772080156)) (node (node (lf 130304007577765) (lf 1130500273828397082) (lf 130304007577765) (lf 130304007577765)) (lf 102762974726248130400632900) (lf 2056429) (lf 131955757547606))) (node (node (node (lf 1140957193) (lf 123157382692916) (lf 1140957193) (lf 1140957193)) (node (lf 8120623157) (lf 7674755336560062316552) (lf 8120623157) (lf 8120623157)) (lf 53332690018385) (lf 3342673)) (node (node (lf 5972860937) (lf 8855464088253328293964) (lf 5972860937) (lf 5972860937)) (lf 125908377182341) (lf 136355549855972) (lf 116558702215196)) (node (node (lf 99517413499043) (lf 1130512367248523272) (lf 99517413499043) (lf 99517413499043)) (lf 1695823) (lf 2007219) (lf 136350985551916)) (node (node (lf 7449468967) (lf 1130496976098770982) (lf 7449468967) (lf 7449468967)) (lf 52232641372183) (lf 2105585) (lf 136355548954736))))) (node (node (node (node (node (lf 286739) (lf 98967589650476) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 1130517866820010022) (lf 16040468655) (lf 16040468655)) (lf 119311441649815) (lf 3227907)) (node (node (lf 9731940489) (lf 8412724202890844700724) (lf 9731940489) (lf 9731940489)) (node (lf 34638576115755) (lf 6051198665889813790732) (lf 34638576115755) (lf 34638576115755)) (lf 15101321437) (lf 3359063)) (node (node (lf 1270031589472165906) (lf 8486466160781729382484) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1468229559387742274) (lf 6644391979) (lf 136349911810076)) (node (node (lf 125905692565637) (lf 1130534357481406472) (lf 125905692565637) (lf 125905692565637)) (lf 5302214727) (lf 2056419) (lf 117659824472116))) (node (node (node (lf 2483134469) (lf 112161729380396) (lf 2483134469) (lf 2483134469)) (node (lf 11879686289) (lf 1130517867491098672) (lf 11879686289) (lf 11879686289)) (lf 6510288983) (lf 3244303)) (node (node (lf 10403094675) (lf 7896161326730020814902) (lf 10403094675) (lf 10403094675)) (node (lf 4228341815) (lf 7231799293808627335180) (lf 4228341815) (lf 4228341815)) (lf 15504007363) (lf 3424615)) (node (node (lf 10537312397) (lf 126458199326806) (lf 10537312397) (lf 10537312397)) (lf 14564253833) (lf 16175177957) (lf 8486313007608072929308)) (node (node (lf 126456052375714) (lf 1130485979774369812) (lf 126456052375714) (lf 126456052375714)) (lf 8781650092566125297862) (lf 2023543) (lf 136351656640566))) (node (node (node (lf 9887797121270329483268) (lf 8855446056262632734764) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4094074917) (lf 1130534361642156102) (lf 4094074917) (lf 4094074917)) (lf 1810525) (lf 3162407)) (node (node (lf 99516339626117) (lf 8486421110491804434490) (lf 99516339626117) (lf 99516339626117)) (node (lf 1597507) (lf 8781587009179482718228) (lf 1597507) (lf 1597507)) (lf 13208400242012121219142) (lf 3252619)) (node (node (lf 12819095707) (lf 136354877866086) (lf 12819095707) (lf 12819095707)) (lf 13826097355) (lf 131957436039342) (lf 8265060165114212745244)) (node (node (lf 1417261) (lf 1130500273559961622) (lf 1417261) (lf 1417261)) (lf 16175079633) (lf 2039929) (lf 117661971955796))) (node (node (node (lf 647199) (lf 8855274923874838855732) (lf 647199) (lf 647199)) (node (lf 105015642841239) (lf 5534689829625983565832) (lf 105015642841239) (lf 105015642841239)) (lf 53332690001951) (lf 3162439)) (node (node (lf 100066162565266) (lf 9150539935839179931724) (lf 100066162565266) (lf 100066162565266)) (node (lf 117111747289283) (lf 7674755344256643710998) (lf 117111747289283) (lf 117111747289283)) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 11476967587) (lf 138002668888144) (lf 11476967587) (lf 11476967587)) (lf 112713566560397) (lf 16174948529) (lf 9150593952646429409308)) (node (node (lf 1062944631225090188) (lf 1130517866014703642) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9003002018649834406084) (lf 1941725) (lf 1966192)))) (node (node (node (node (lf 1204357) (lf 8855247897879028072492) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 1130500274902138922) (lf 12819226791) (lf 12819226791)) (lf 118211661586583) (lf 3482023)) (node (node (lf 1187977) (lf 8855464075059188760628) (lf 1187977) (lf 1187977)) (node (lf 105015911276715) (lf 7010429357724455305228) (lf 105015911276715) (lf 105015911276715)) (lf 15101305049) (lf 3318163)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 15503843527) (lf 1630362445313294378) (lf 7822194192156302082076)) (node (node (lf 1026915284114751620) (lf 1130485979237498892) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7449731143) (lf 1859763) (lf 126455917625396))) (node (node (node (lf 13221568645) (lf 7896161321232462676012) (lf 13221568645) (lf 13221568645)) (node (lf 3959857203) (lf 1130511271360757822) (lf 3959857203) (lf 3959857203)) (lf 8120901717) (lf 3211543)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (node (lf 11732412989545260630046) (lf 7969669061156398088212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 13134604257418382426180) (lf 3441003)) (node (node (lf 1302559) (lf 9150593984532266614870) (lf 1302559) (lf 1302559)) (lf 14564237449) (lf 15906676909) (lf 7527091322972686172188)) (node (node (lf 3959791659) (lf 1130496974890811412) (lf 3959791659) (lf 3959791659)) (lf 12396716465226540220432) (lf 8121147447) (lf 123157785346106))) (node (node (node (lf 112711552868493) (lf 9150666019036560490540) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025196665124454420) (lf 1130525566220091472) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6241820749) (lf 3195179)) (node (node (lf 810733704834072708) (lf 117660227125306) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13356277955) (lf 6272631657866327261206) (lf 13356277955) (lf 13356277955)) (lf 16577847527) (lf 3449251)) (node (node (lf 14966841503) (lf 9150612004428334268512) (lf 14966841503) (lf 14966841503)) (lf 44535388921925) (lf 62129856716849) (lf 116558702215196)) (node (node (lf 24741897609229) (lf 1130517865746268182) (lf 24741897609229) (lf 24741897609229)) (lf 5839167571) (lf 1153058410315284696) (lf 126458065109076))) (node (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (node (lf 855784546461073558) (lf 7969669054559328321544) (lf 855784546461073558) (lf 855784546461073558)) (lf 123160269340878) (lf 3293511)) (node (node (lf 963870386419851410) (lf 123158993305676) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 15369609413) (lf 8191210143922015158310) (lf 15369609413) (lf 15369609413)) (lf 16712081639) (lf 3473791)) (node (node (lf 12013854883) (lf 1130485978969063432) (lf 12013854883) (lf 12013854883)) (lf 130305886822541) (lf 811091) (lf 100067101294636)) (node (node (lf 3288719399) (lf 1130494776941264932) (lf 3288719399) (lf 3288719399)) (lf 9003002018649834291348) (lf 210014640652382) (lf 131956428636256)))) (node (node (node (node (lf 1597587) (lf 100067101294636) (lf 1597587) (lf 1597587)) (node (lf 1369121227842879504) (lf 1130514568553513002) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9076798002144061571222) (lf 3227913)) (node (node (lf 1712273) (lf 102266795671606) (lf 1712273) (lf 1712273)) (node (lf 1126002723126591642) (lf 7674512144379207122956) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9445746397716005191888) (lf 3490145)) (node (node (lf 102265185853586) (lf 9150593983432754987092) (lf 102265185853586) (lf 102265185853586)) (lf 14027382981) (lf 893005) (lf 8855211860285916020764)) (node (node (lf 1324087980348203042) (lf 1130496974353940492) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14966989007) (lf 991349) (lf 112162400469046))) (node (node (node (lf 11074183301) (lf 8412679162496524402732) (lf 11074183301) (lf 11074183301)) (node (lf 12148170915) (lf 1130522266477199422) (lf 12148170915) (lf 12148170915)) (lf 136903762043093) (lf 3162395)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 7010501419716539875348) (lf 12819292335) (lf 12819292335)) (lf 15369789637) (lf 3408241)) (node (node (lf 4228112407) (lf 9150621006130030886998) (lf 4228112407) (lf 4228112407)) (lf 1712265) (lf 7584211047) (lf 9150404801462079504412)) (node (node (lf 102816082665643) (lf 1130514567077117972) (lf 102816082665643) (lf 102816082665643)) (lf 15101206735) (lf 7986798679) (lf 136351925076026))) (node (node (node (lf 112711552966797) (lf 8412535051706494795828) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152566636692) (lf 1130534363252768862) (lf 134152566636692) (lf 134152566636692)) (lf 15101305037) (lf 3309873)) (node (node (lf 7822230220957683957892) (lf 131953878499386) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13624729795) (lf 8781397859094644441110) (lf 13624729795) (lf 13624729795)) (lf 15503777959) (lf 3219847)) (node (node (lf 1843357) (lf 9150621013826612281444) (lf 1843357) (lf 1843357)) (lf 59928820162629) (lf 16175194321) (lf 9150539909450900865052)) (node (node (lf 130304007577771) (lf 1130493676758532122) (lf 130304007577771) (lf 130304007577771)) (lf 14430134467) (lf 761917) (lf 123159664394326))) (node (node (node (lf 1695919) (lf 117659824472116) (lf 1695919) (lf 1695919)) (node (lf 1107989974220062870) (lf 6494019600652427411464) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 122609909481630) (lf 3490125)) (node (node (lf 5972877321) (lf 8412724216084984234060) (lf 5972877321) (lf 5972877321)) (lf 125908377247941) (lf 1974501) (lf 100066027552796)) (node (node (lf 1351717) (lf 1130496974085505032) (lf 1351717) (lf 1351717)) (lf 8707854109071898132620) (lf 2056437) (lf 1409068)) (node (node (lf 4228243499) (lf 1130514568150859812) (lf 4228243499) (lf 4228243499)) (lf 48934106488855) (lf 17249018081) (lf 136354743648356)))) (node (node (node (node (lf 872488965) (lf 8412553061706957799468) (lf 872488965) (lf 872488965)) (node (lf 1369155862660481040) (lf 1130534359763107882) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 53332287348821) (lf 3244301)) (node (node (lf 1812127763) (lf 112162400469046) (lf 1812127763) (lf 1812127763)) (node (lf 4094074925) (lf 6051207673089068548108) (lf 4094074925) (lf 4094074925)) (lf 843875) (lf 3424613)) (node (node (lf 10478164998020038557708) (lf 8855473099850629562452) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 14564335815) (lf 7584194605) (lf 7822230220953321111580)) (node (node (lf 127005875298467) (lf 1130514566540247052) (lf 127005875298467) (lf 127005875298467)) (lf 16040714443) (lf 2040053) (lf 123157516910646))) (node (node (node (lf 145136608681988) (lf 126455380754476) (lf 145136608681988) (lf 145136608681988)) (node (lf 12282388627) (lf 1130534361507938372) (lf 12282388627) (lf 12282388627)) (lf 136904298930389) (lf 3293467)) (node (node (lf 46732801187861) (lf 8412724203990356328502) (lf 46732801187861) (lf 46732801187861)) (node (lf 17248542897) (lf 8781505944386189901844) (lf 17248542897) (lf 17248542897)) (lf 1892455) (lf 3506545)) (node (node (lf 1302679) (lf 136354475212896) (lf 1302679) (lf 1302679)) (lf 1486230763086635074) (lf 909391) (lf 8855274910680699322396)) (node (node (lf 95669055742114) (lf 1130488178931875862) (lf 95669055742114) (lf 95669055742114)) (lf 16174948557) (lf 16712130743) (lf 123158993305676))) (node (node (node (lf 918828892453732493) (lf 102266661453876) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228309015) (lf 6493884492663606050824) (lf 4228309015) (lf 4228309015)) (lf 14832738461) (lf 3277119)) (node (node (lf 5838921751) (lf 116561923440716) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 8781505945485701529622) (lf 1613893) (lf 1613893)) (lf 135805726941383) (lf 3441021)) (node (node (lf 2617548835) (lf 137998105485324) (lf 2617548835) (lf 2617548835)) (lf 114912724082885) (lf 16175177937) (lf 131951865233436)) (node (node (lf 130303739076749) (lf 1130507970409906202) (lf 130303739076749) (lf 130303739076749)) (lf 102762974726248130400632852) (lf 2056413) (lf 136353804124246))) (node (node (node (lf 5435957261) (lf 125356405981236) (lf 5435957261) (lf 5435957261)) (node (lf 991287) (lf 8191327221019652587528) (lf 991287) (lf 991287)) (lf 12986944728738600517712) (lf 3375445)) (node (node (lf 729109) (lf 9150611993433217990732) (lf 729109) (lf 729109)) (lf 8412670172895966150788) (lf 7449976875) (lf 1277980)) (node (node (lf 125905692565667) (lf 1130514566271811592) (lf 125905692565667) (lf 125905692565667)) (lf 5436465227) (lf 2056439) (lf 100067638165556)) (node (node (lf 7449600047) (lf 1130500274633703462) (lf 7449600047) (lf 7449600047)) (lf 103367511432038939215151126) (lf 2105569) (lf 6715425585324827770924))))))
set_option maxRecDepth 524288 in
private def p24529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2c1fe830a977f00540e24bbd8ba2065c5b3815d141e2eee10581c49773104423b4bb787160e3c317ca25164a288a1b6cb2514890c9e1b68b8f16f6083c2e8832702820aec13589c501ea25dc047862e976b2c2c50e4ba38136027c5bf89da8c5f03cc020802b135d12264f18b2513c90c9e1938b8906da2e3c10785dd0bb617440a082bb04d612244c7862f174615a44d0854f035e1ed25d1c0f5066e25aa317c1f90c5e2e8c4d0809700f214141c9899e974702141c28bae8437086c035462f826226445c0812101e62632244c1cd0eed0c9e5c4836d041e17444cc8141057609641358327138e07e45858a2700fe0e1431789dd174e027c03586270c1218c407083f101f211bc2448a28864f271c0fc8a2b07220c9c4ee862f970204845d143278272027c19386310c5e182408d8627136201ac03d807d12f22ece0158040864f04e407083fd07ea03d45118a29064e25e2317c62f0c0a18e40834bb1872601e21b6c14106d92e563638630935718c44d4c6c70c4d0db6107808906da00cc5ca8b890ba20aec03c826b024626a40e389aa975f01ac2a7821b8c56086c32bc60b0cad26ae4d58ba517520e745d58131175b14144e64bab8a0a27925d4c9c113d604e44df49c1826204d44e949ab935627044e34b9f800a0c124e0c04101ea25e24d5c37d1382021404089ab12ee0cdc50c49ab810201044d583930a0a25fa4e0c1f316c526ae0428081130126a60b280330b1615dc5af825303150db61078b95171217742e8858b0aee078c5cf8141057609ac128808900f2048c5af89c113561db4125858b0b1202d44d889a7135207cc098837d16c6021404080f30b12161c4b689b900520e4c1ca805d00360db416e4ba793ba04c44e34ba593b604c44e249c18bba078c5af8ba5138226aa5d2c9c7174703cc4d84b5f824e2d7a4e0c1c9138a2e9c02c8031174926ae2ee81e313822e8c02c812713552e8e01889ab81e626aa5d0c3fd01c118f6359863c973f00442ee820f172a078c5c48b9f04d6067c5d08ba3138a022402c8ba7824e2e9607989ae974717440d7853d0f652e8629e877a973f083c2e8814105752e562e88b9e971317742e88b89172a0cd410782bd03c62e7e0b681c4971b12fc1854335972a27ec506815f1712071c2ee85d1066a018c032812f057a28b40f1820b17360aea19ac335057a28b219acb95141a2e345c481c70bba17442c585890afe08540f1820b038a00545cf8b9d010a0204528898702822c2c19a82bb00f209d41ca841301d12e7e1058b8d06fa2d7403c814f14ad2e760f78b62972b05045ca812313da2e7c12c8b8903b628b45ce89870102076450f81ed171a071c15b8ba100f218041be864716c62d9c0988a0d04d62752091c12317012e860408653042d2e7e5ca8b8903b628b45ce89870102076450f81ed038e174415d820f141a058c10b86530c02191c0cb826113aa039c05280fb13792e765ca8033171a01025cdc2591733085c3368196972f1b543234b9597122e4e15e8b8e97231b5c31c4b8f8bba17440f281e904162e2a5c6cb890bba17440378227011207940f48b8b82ce07125c4cb7b143e1ddc15e8a2d039a26940448b7b143e0af45168777039a26940e489fb0066016409389bd006603ec0208986970f295c1bf8b76970b1b543334b8380d618e436b862496eb2dd43154b818ba2044a5bfc14716952df605280e696f717440c94b7986c60d1a5bbcb0b14a12dd60cb8b738c16192a5b8c20f04e92dbe2848b6d8dd61ab636e86ac96d7192c035860b0c552d962e88b648327082c0e0418d831a00440c94b6980ca2d9e0b1819696cb02b408b4b63842e2d8603586530daa188a5afc03100b12d761c6838916b7291c5928a4c96b31744036806f05752d5e0b281a296ab083c5a9c16503491aee2a9860f8c1e1aea5a8c5a90be22bde57b85ca969b177c2c4857716992d3e0478040969b0bc41f34b4b8ba2045a5a4c3a108ed05c62d182ed08b60f9a0b7c16f02e2164a308c6110da52d1e2268480809b01341bd4b458b5217ca5a1c5a50466094a59dc5bf16752d06240859b079e1a5434183de967f16d42f94b3d8b7a10ec59dc5f90b9f167c2e746838d9e1a0a59cc09700f11a1e3748686966f17441498295048206fa255c015002e12aa59ac209037d2cce22d852d05ee0dc2598c5ef0aa21b9c37486b4965f1b343678694965b0a4c14b81671657082c0df4b298822102c05a4b27812201021a1c2d706852c961cd82d706952c8e2d282509643033c00a8190963f0864336c6470daa194a14bc5d1052d18ce038807502b5135633686b30c65132e26584d50b252c7611a82509637166425a8b198bb21a7c36786de82d305a40b58592962f261458ac39d06952c4e1d2807888e3050c2384b11811e04fc0ad4b0f814a0342586c45706f52c1e33384958daa19e2248c2070a910d0e1cd83428917125424885e8890b122c24285e8890f050c0ad85ff090e17a220ac317082911ce1688b0688df11cc03a846e9617050c2468b09872e11d2583c35f07260d0a2bdc3d707b216442bd8251160b06240c0801a960716242bd8b0188be17a257fc6e90db106f60b681bc95fb1b2c34ec6dd0d392bee2c4857b15f314c41e4c4570bd10ede1db83c900f12bde3648af58dd21b9a579c3d307aa006a2e5c5970b95) (q (ReplayFast.packedGroup 6 0x28440fc8a3a98af284451d8c57192f14145194c57989a30ec64b812f195a315451d8a1103f201ac03a807318ad32b664b8c55027a313461d812f18b601ac31286d70c7232b409f8143186732cc085809f186532ce6248289193132c603a806d0bbe177402c805f002600d41a58370995f326450f4cad992e3154626807500e6327c62bcc57069532ae1a683469953008c01f4ca780d618a4359865f0c4e1b1c33582c9194b0c1425f81a904b20aba651c011034932861fe89cc993f313461d813d193b2eac4f64c9b8bda293264cc5ed1439316e0fb8c5a98af189c363866b058e006462b8304992f31541c7838d0286295a62acc55189931660a1814114712d765ae8c590282288264ac2a30d81324e1448009021531665ae8c4d18aa28b40a18b8d8bda28aa5aecc4d18aa04f46268c3b064e32345ae814313be28ec5088a39027e272404f850517192d766268c3b064e32345ae8c590716324a62cc143027e31341938c3b191a2d7409e812f00d618a4359865f0bda31bc50e89d30512097c1574b5d827a313461d812f189204fc0a189d514ae2d7403586290d66197c62c82ae99270e441c7814306d932165928a4a971b04bc642806b0c4e1b1c3358a33171a2c9412c8a3119230ff44d54b9f973e291c1c38a4c991f188c0354c8d98c607c45084c4d827e3132645c9db1913058c5b5448987120e342444c8789a2288a642c389071a28cc641cb25146131fe63f81fd03fe280263fca0d03f628ea1b6c36d149531f60358c6d8c461b5430a803e989f17b45084c4d828603d409780730ba2270c4e98c6d189a31fc4e281c5003231f44ea81fd19062dac040807d189e271a641c0750afe162425f84c31396320618a8325082d31f607a814313a601d403989c3189a31b4097854b0a8e12fc6408b6b03f631f25b5cb6b033131fe07a814313a631344e18c6d025e01d403981f518fe27542a58547097e0664325868f0c5601ac640c0810106271c2ae89ce98ff03d40a189d300e617b463ecbf3139131ee347864b033131e603a80730c7d31b603985d102ba058c0e289c48cbb19746364c7598ea066a63bc5d1112d31d6336821c98e71b74361c6c30ae531c60b18289038e06ca637c14313d531b614482ae98d72fdc32a4c2580e617440ae8163184931a61f8847908dd319e25f854a98cb287c61f89fa98c707dc0f68a2098c301d403983870716291452b8c5f89c6152a62ec5051495316e0ff8a1e971b01d40398a33164a0d2c5188019058e0ff45c681aa98b3097c51d4c57897e069262ac07500e6314e269854a98a30e445ae49a99352066a627c1d5131d31361c4838d139a2c944e54c199442098c4e34b958ba2081460c463b972a18ea328c68f0ca12e2e2ac854493e717444f98b8b141d312662489ec987f059c61f4c4b829a10140744c498512287a082c1330209311e331867083ab17440ea81c08c7f15642a34105855e0414330868f0c7d31165ee806a9887059c0c54c41941e0a245104c3f8ba2074c0e140fd81fa03dc4d34c3d8402071261dc5d11869196e36e865a8c43198c3104be38116076c5f14c39857a277261bcbd7180930d60b68209038930ce4e985ed13a930c610181a2985f176436586dd0db530b61658302980f15742a346118c221a125abc20316ad2dfe0a082bd0aee162c6038b7f0246094c00a800f171e062a366c6cf0d9930ae315806a9853277c5b289c8984f26fc60389a68d171a2c34c86f08d031b743404c25838a2842611c4bf184308742a68542983f15342a24c1d8b6611942f94c1b94660e2c51d4c178ba2305a60cc1470575305e0e181c1002a01cc5a54c15804a00fa609c5db05892d960a28b64982302245af4c0f84260e645a2c5570a8d1b9e37486e716892eae5d589da981b07b40f789fc9817000c01f4c09874a11d25d1ca1d142a2e8c5d0c1391741301e0538b7e97f3152c2788546973b15142a5854d06fa086a58fc21303de2e741be854b0a8e12fc2a68b1f1789264e5fc8993132d301604380408c13285c5928a148c0307cc03586270c12192431186010ca62f1429d821c9807082c2e881c1038e2e72600c163098606725ffcb670336130c50a4bfd93522d9a5fdc6c70c912fe60e881cd13e12fde363861697eb141450249ab80d626ac0704363964a0d1c4ce83631485264e0e4899297e717442c5857f028209d415d4bf1940a130c5204bef84b22d9a57fc9d913ca130c59289e28d8315cc2ec8aff0d812fb65f485f297d7165c5a28be98bb22bfc37346138c261b9c2f94be795ea1a6a5f2ca4317c2293a5f1c03300b12d665ac814b17c2287409a8b6302962f8450e81350c0a01ac5acc0850102286419189768c0b071c31286270c0a182431c86730c92066c0cc8259000e002c5ac8107067e04641a6804500be265a4d4c9a90c912f861d08bb897bf28144bf8bc501022c7a5eec6230daa18725edc03500b92f66014805897af177c014802b02592f5600f860b007e066430a800b0c02199c1824b7987262de25cfc38b071e2902306c67100d61834316460b8c8e192c300860b0c2a19bc5cf4bd38c4e01aa5e8ca190a9e25125e7c06b0c46189c30086090c2a19ac5cfcb9f007d2f3603583050c4e2f2e363866a83b307640e04bc98c961a3c3374bc782ba07125e2c16303312f0e16583049783) (ReplayFast.packedGroup 6 0x19ac6a483029a9709c40774d4982660024165810b051227da6a3c4390831351633c83b09a870ea42ed85dd0ad2161c2bf8d151445321e5188be10806272407b8a3698eb0d8c2e882130576151c2a582590a9a12fc2688c8718ea280a6a0c3bd068d34fe16382cb0696292269ec06b0c46189c36a86c70c2a19ac1818d3b800a00fa69ccb0b146934ce1c08d3303d6084c1068a111402058c69b8303058e0b2c1a58a329a6f199c33786d50d1e19e432583b10332153425f85429a6b09ac15d4d338702151c2a5854d160f12fc5834ced961633b2685c38f06020d8c23b83f11a160b1c165834b17e20c22685c38f1a152c1e1848b07076134562a784e70ff314f43fc4d078c4e1b1c33586230daa19e41658cdd0606130c1f889ff08de153c68a48dd8ba214e446e4baf9a62341c5d78a249a6307cc0fe89fe97a3283c4fe84c317a134be2ef85dd00860d4c1bb85d10a7a231a696c3970742290a695c20300f134a65858a269a4f2c2c692c9a103aa2862691ca1f03aa2692690c38518a62d6a68fc34b05a20d1c2ee820319d201e40458b0c98bf084462f4d1d86c6346c23b8a471a3a100c07b8a5497cb2f944e74d1d948e2f844ea4cf1826633c268dc3a1074a291a68ccbf11911345e1d28c538422314a68ac4790761344e1cb83a514a131a61818c69075934461ce836308ea0d1c19e860907020ef450c4d0f8596343c685c3631a15343e1658c3b072e286466e830307e211bc23c853b076128261b18a0317c20e844e18477080603dc5044d0d8386071c10b4a29945203dc4e34d0780d6189c363866b06c60b2c6838d0900ee342e23b83f10605342631186d50c2a17440e28167195227ba683c2cb00d6189c363866b06c61744261830b07e211dc03b81c502ba2daa682c3a11a07025403c49fb83fe04cc03586270d8e19ac1b18a1713fa340c50a8be1074227ec4e24d0386c60b2c261830b19ba0fc450c839708ed27ee23b809f04c60fc44d541d985960d8c2e88303007e0fc400f802308ee26944fd807703b133ee31386c70c92287c61d8a0d054a31fc1b185d118ca08040af81c5032e005412c826301ce275267ac13306c60e9423a847919f630ec1088c5f0a8e285467f854d19ea199c33586d50d8e19e431383b100d607c462b4cfb86c60e9423b8cf319fa33ec67f8be1080633e4680ca1b01ee271267fccff148228541bf8b45148533fe1c38381142e2d145244cfd83e207ec4ff4cfb86c60e94099806b0c4e1b1c335864919ea33ec50a8cf7041a319a67dc3a508ee0fc40998be119f227f467889c499f30834268854a99ef17445018a15041a07140ae819899eb0d8c1d2847707e230b44fbca17168a27da679c3a50c7f081c31f4cf1813e098c4d54cef89862daa65cccb9026633ba65cc07d010632e2677ca5703f22c94522838f0a7a2f3a0eac20103a933261b185d11876082c5bd8a0b038a0aec0e381fd02ba09640cb86470daa194c10b8cc899db0af451a4ceb878201e2674c39319cf026403c4a3b971228ea5ffc64903fa0d8c2e882bb04b22ffa60acc15147d339600f804699c7130c5e74c9f8102327a670c2bd064d33161cf8cc50a8d337e0408387179d19b610e866d16cd33761bf8bc299b72d9c323860b19b31b5425f86531997332c2a24cd7838e2f6a4fcc5d118760714505816703f6124c4fc45578aae150a4ccc08100fa26620e5c1cb0d81335603586230daa334e33c83ae998b33141a3408d8bba17440e081c500f2059c0464cd18606333e1f880e8999b29241c189f69997153410e4cc9857a28aa5bacb7500d533161e28078996b022403c4c9f857a2892046c08d03d131b62e88c55841a071400c8c4d873e0d2a5aec4bf16d527de2e88a17149230ec106808313ed2d161cc820d168927de0e28a0502ce07ec4fb849380d6008c636436380e601d409e8b5d010201f4041836313ba26444f38b79180e327a1b1cb5d010601f40408c4d00ea01cc0a18c5506c6157466284931496141452b4493998a2d7403e808300ea31541b18141092617b464b44938ba233240398075189a2d74040808318aa157409f89d514a232d446783f508ca295424988d2996b313409f807300ea2d74040808318aa15745288a47028632d2664ccc500e601d46268b5d0102020c62a855d00fa0d8c0a08289198f325c51d4cc580e601d46268b5d0102020c62a855d02860504660cc3b197532d62bf8589063e105a2aec54718be288c2ae8a4298ab050c0a0813f16ba020c03e8c4d187615fc2e885890602106c62a8cbb19820a244678cc30a0a32d46304cc394ae0ff44ea4cc1947628d44cd8cbf96f2325a65accb50bda32e64d18b79149d32d64d28b7914a1318665c8a4c98af283c2ae8a1896bb313409e807500e6315c5ae89e3164a317c64f4b5d98ae2d746268c3b025e01d4039813f0282050c65a8c6100d6189436b86391982317c6608b25197632fc5d6809f02160a2464b4cbf93aa32fc51d4cc1939628545188cbf813e0a240854cbd8bda317265dccaf142118b6316806a997317b45254cb7948e17b45224cb5996a07dc0fc8a3118be28ea65acc3b1422285462f8c5a8c0f1b1c3034cb38c120e2c50f4cad98b632ca630c07500e632b46288a4518c23212656c54718be157452283831485315e6568c55189a30ec0a08c569967))) (q (ReplayFast.packedGroup 6 0x1b1c33586250dae18e466e83051a9228ca08ec2bd023926a66648a1c8c4326a4035422383ea2d9a08ec3630c42047451a809913f60df45bb8c1b0446320a4fdc621023a27ec5f2cd39147127ee310811d146a02641b1813513f62ddc51d822314622c945198079040235725d6c4530d81088e51d8a010b0e15fc2e883010986139c46a80790a7208044a28a11044606bc41f4b77840e301a4fdc621023a28d45008393072a0e645198a3118fe28ec16584c317990476310811d06fa27ec31f853f16ed28261be836308ea2e7c6a08a4293f727ec6288a57071e0e2c6428cb693f70df431f411d8266188408e89fb0c7e31fc03586270d8e19ac5d68d0b1412047431089fb02660d8c31f8c7f00d6189c363866b175a342c23b83f108c633c45858be4975b0d8c23b83f11aa634724fdc5870afe174403b839707420e941ce8d131a5a281c52484e70986141429c89fb128a265611481c0823b265431f8d57026618844ca863f18fe01ac08e8301164a2eb465e8363186717b45278a1d013228f25d6c13300d6189436b86730c9e18e45288cfb16b60264144816319260cfc08481b3069a011408c81c700be269208ecc7f06c6161c2bf85d109ce32dc08e84c311aa0a242f68539143a358c4a2411d8c4a1b5c32786390266174452b896919f60a240b18109021606cc46a85eb013a028c05081c70546146426086c1137a047460889a4932b18844ca8c7f175a32dc1ca8bc7949e17b45284bad8b0e15fc18084e71aae04cc03586270d8e192403b85d1175a130c46a8289054e17b450e8bc703392eb6099806b0c4a1b5c339864f0c72295c4b48a5119f60e4c64d828914ab058c6498109021606cc4cec33f0a02141c2f584530146028464a499580ee04cc310839f07320e8c5248a0714860b2c0fd806b0c4e1b1c3358d4e8c4326744ca8a010c420d8c52a847708ea18fc1f884791476321c6a986670daa14e46a24a5587420e941ce8a31147628cc26182cb19ba318433486d70ce526564ca899d86fa0e041c2837f0c7e2d6a4cac1330c420d8c4ca847707e218fc63f806b0c4e1b1c3358d53133a34745048b2517c233c45d689fb012a28f61008078933b0d8c23b83f10c7e04cc03586270d8e19ac6a986230daa19e423a8479148e0eb41a6899d068e29024cec3530a0a26740ea8a14932b04cc31083a1074a0e7463f806b0c46189c36a86c70cf219ac51e8a03140a2834165899518d128f6099806b0c4a1b5c339864f0c461b5430a857f074a161c1d084e7073a29545208a3d1a760cfa52ac13300d6189c363866b0c4a1b5c31c83630ba22954144810b11aa026c004809f09860c0c66789d494ab04cc0358ce319f518863108a551ab230cc51c8a01146204d45928a331ad231fc51d806b0c46189436a86d70c2a19cc69d8c609ad30d8c10385470a9608ac25f8a1103ea357a6acc38306fe0db2619ca550c4218fc63f8cb7026601ac31286d70c72188c36a8615026630cc6ac8d67851235960858001007d356659286250dae19cc67d85ed1ab1358e100822a9ac311941d84d5f80d6188c36a8615007e000c5b5422b8ba2070411580789ab702540ad4a558c4201dc1be8a55147228c409a8b25074628cc63f8a3b00d6188c31286d50dae18743398c61000a356c6aec5051421356e2e881d50382266c0e38353008d3186282833f14220d4c0ea899a94ab0df4310813314aa31fc0358c61196d35665258a1d067e07541a989a29a97189436b8639026633ec6498d4a9aaf282c6aac5ed141931865928c331a9617b4099837d00ee31826a5c6250dae19cc31c813306fa01c45ad8cfb067e0a241a6834f06a6042451f89a5023231c601a805a98c327e45258505143930ce31186d50c2a34ea52ac13306fa01dc2e8839f0746290450181fb00d6188c31286d50dae187431c864f0ce628f419f8005192628540ea81c1133a071c0234a3d83f601c41a6834f06a628f44ce81d5006a2854638805c8c430e04310863f18fe295451c8a3b026a01ac31186270a721b5436386790cd60ec42328d5294ab188431f8c7f0702040c1b1858b0afe04cc03586250c4e1b5c36386390cd6354c1f8809514aa0d2c00b80790402352c6194a558c4e1b1c33586250dae19cc180838118c20c1452a8bf109860cfc4cac50506a627f40ea899494ab0e0463086250dae19cc52b8a4d07e60cfc52a834f065a28fa630c2cb18c1354e180830306120b1c165834b17e22932310c3810c4228e450081351aa628ec63f84c300d6188c31385390daa1b1c33c866b076211941844d5380ee0e041cf8a330596354c6728cdc9aa719a433586d70d8e19cc313833f00d60d4c0fa8d5193360754508462187020c041d483630266188463f83a700d635441f889f7026601ac31286d70c7201dc08185d11866330c4fc81c507fa057467789c29aa3189c363866b0c4a1b5c31c86230daa19e4099807107020d8c18182c700120d24083834d02320eb423c815a8c4304cc03b838106c6174431083f11aa201ac0fb81fb141627f41fe81c5138600540744d51873e01dc1c086250c4e1b5c36386390cd635246a7c30519cb12fc5c549f78b1615fc338c27101d918861cf813300ee0e042e88d4d00d607dc0fd89f713fa0b2c0ea81c1060626540e3867106a618846724d4d8c4a189c36b86c70c72) (q (ReplayFast.packedGroup 6 0x4741b383a90bb617742b4807706c6174403581d90c4e1b1c324861705760cd412c8c0113fe27ce2a787e68c2f027408e836703b206b403583010afe161c27383a90bb617742b489f30c2e282c5008a0d073a0a246838bf111b927ce0d6809d06ce185c6aa8a008c2f01ac31286d70c72188c36a86150206357c01f84c3000228ec624810a86cf31fc698833483b3177404e80770ba20ea408e89f3038207140b381e9038e0064180806b0c46189c36a86c70c2a19e4335861706ce0e9c5d781d914990d9e1a4834d06ce0ebc2a78c1493e70c042bf858709ce176c2ee856917a2287a30bc9ff19c628b208ec077013a0d8c2e883a5023a019409a8637141628ac15d8259043e336c50e421f80ee17440e281c102ba071c5cc411d874a01dc04e83630ba2047415d8259043e282c51581ef00d62ff45af421f813a087c0d68617181a27be0fa89fe8c2f087c1b180770ba2047415d8259073e027403586270d8e19244fc849316ce2812249c06b0c4e1b1c33586230daa19e41658cdd060612fc1f88545173a15340d783b108f2234a10fc5d100ee04741cf809d092607140e0801502ce071c5af89f303de28144f78023007e185430b86d50d8e199c32a8cdd043e12fc60f49f380ee02741b18a2513e60b2c011803f0c2a1b54333830307e20ff407489c696bf01dc2e884930382071c03586270d8e19245b189f986c601dc2e882bb04b22ef44ff4493941e27f40f7806b1abe3364311411d874a01dc2e8811d147227e450e847385121eb208ec39f00ee02742e88473023a07140b38a3f140228844fa81ef092528fe04e8cfd00d6188c4fd8d4d0daa12fc33c85450a9a3582239c39f00e201dc04e8c6300d6188c4fd86d5097e19e42a2854d07620ebc634834d146628841a9834f0436266c66b8a2e823b01c403b809d141e28444fe81f100d6357c31184bf0daa151430a86530a9a00fc10c801f0042071c4cb8b5f135d02761b18215023a30ec101809d06fa11cc51f855d18a20d8c52b8d05141128fe239837d04060c041c3838d12d233a45bb8b9e92d3293c5248d1f08e911ce1be8381070a0dfc6ac8b5b08ea317c68f8a40813b02742398133057a33b431b4473857a11cc04e811d040630ec10a836312d215745e68a3f196d2f366738a3492d334b44b38969179a17b452b4bcd946a0e54518496992ce29441ca8a4692cf0e641d18a4288e70af404e811d040630ec1b1847312d232b40358967190a047461d8203013a11cc4b48363147f17b403c809914a125a610a85470a962ddc62b84bf146a34fc0fb8bcc88e7027408e8c3b08e61904656806b12d228d41cb8a3892d30274320811d1876321c6528397073a344c2828a488c830e941cc8a4e88e7027408e820318760d8c3208cad08e6259e5088a35147633a464b447380d6189436b86730c9e18e404e811d0406301c1448ca7021604242f685eb147e002400380a3014225a452884730366326c15185190a0e2eb419f4641873e0e645248a3512ce286416581f7051201ac31285010a0e17ac36b86390c9e19cc0858641021132e623b8d4708e932de1018c3b06c6295c23b84751a3a347c62e85051a0a290262eca150822100c6804a57948a287452b8b2518b9321631386c70cd6189436b8639023a30ec1b18ca508ee11d41f88d1f0606324c6424ca594ae287465c8c5c813b0474101809d06c6340a04ec2bd013931861818009059603844e648d38ba2234c23288ce87cb08a402e409d813a0f940998637074228c21f2c09d023a30ec1f28c61192b28445188a3b164a325a630c11d18760f94656806b013a17446a585ed0d660a24282853d11aa135c522839d14811ace50e83a1142902761f2811d1876027432fc1330c6e284451d839d192d027608e8c3b07ca32b4035809d0c4a1b5c339865f147228ec1ce8a330596318232fc11d18760f94656806b0c521acc32f86270d8e19ac31286d70c7202741018c870512042c0048ca4990f30ec50e839d190b189c363866b0c461b5433c8c3b19f6343c50b409d87ca0474101806b0c461b5430a809d179e12fc0d28165195227d204ec06b0c4a1b5c31c83a90602118c1d3811d0406301c1448ca70212042c2f68a3f0232026c04e82d1137a0d2401c82ed01a1301e2f68cfa87cb047461d83a5073e0e8c31b83e51462259450a8a4514820a240fb806b0a02141c2f586250dae18e432786730212042c6498641867e114c00380a3014232540d94637826604d451c43e5874a047461d8c8500d6301c642806b073e0474101836307ca07dc51982cb0c8215142a68c870daa199c31b830307e20ff40d889c90216026c0744c878c2a19e401f83b101f6007c23c89b31336049c3194641897e337433386690daa1b5c30a8639007e00040d8810a87cb047461d8c8500d60e7c1d482031422333416583e50a8a15343208479190e185436a86671905321e01f80fb003e18cc4d78127132d19061d8867b0cfa1b1c33186170c8200fc00082a902150f9661d84bf19ba199c36a8615007e03d408080fb003a007c01289c5143626bc4cb8a13024e0f945874c85873e0e9408e82031876188c31289fb0daa1b5c25f86150cf218e42a2854d0762321451c8d67143932161cf86270d8e19ac6348a330596320e232830298d311946a64c07947207dc50e49fb8c4e) (ReplayFast.packedGroup 6 0x30ec10880090ab906c6000809d144e0e64510813312c233f44ff806b0c4a1b5c31c864f0ce606c4511862f19f207645078c4114aa28aa0d8c09d144204cc0008a27168a00260048a0e800302741b1858b0afe1744000837d00d20e041c2837f1ab22d6c6908c7503962c945f08a33140a06c467a41cb870a0e041bf8b5b1ab217445188a4118da11cc68841b184f2273408ec28904c6225a000c3a9013a176c2ee81b10ad20004193833513e6047404e81b100020c9c19a8d4306ce040c1b189ff039601ac09a8ba717c228aa0e5c3630ba2189c36386490396283c10581c50576057412c819683972c942828a2480030ea404e85db0bba06c42b4811d06c617440e58635000230ec64a84930a9e17b446b8a570512317423b44938362000461d8cad023a3254099806b0c4a1b5c31c86230daa18540818630800318d40e583a9013a176c2ee81b10ad204741b18493000204cc09885030c6d00060d88c7f00d6188c36a86530396000400fc54f043900060d88c7f00d6188c36a8615023a072c5ad803f00d6189436b86730c7200740028001003e0cfc0838b63134a0d3408c81c700c118d60e581b1023a197c61d8cad192a04cc03586250dae18e431186d50c2a30ec1d4809d0bb617740d88569023a040c36183a10c691b0e2e88a47142a153c14488d68cbf072c1d4809d0bb617740d88569023a124c1d08637023a06c41d4809d0bb617742b481cb09262c9463f80770ba2197c51d8a330a9e086c28281c70382284232fc11d03620ea404e85db0bba15a424983a100ee174432f81c10d4b071c5b1465f80d6189436b86390c461b5430a81b1023a040c31aca570bda18c66248d648927161c2bf8d15148d072e04e81b1023a28845118a2d03960d465c681d986c611dc20884031451072e04e83a1171906c608e83630ba206c410982bb0396314c13583a301ea272a0e5c09d0396076463a8c0d03de33e450141d986c6174410982bb04b20e941d18a03148a07bc09a8c0300d62ff450a41cb94460e8c67c8c5f18ea27bc50741b1823a02740d881d91876314c64683a5073e0e8c31b8965148229145188a1500d60a2431286d70a02141c2f586390c9e19cc649810b067e001c05180a106a2072c0d941d9823a06c41b1849303b204cc09886371462140e5dc89c883b304740d8849303b228c45008cf903de284403581630c4a2d7436b854b0a8618e4037854d0436071c0e681c9133627d40198059023206bc08441d9823a06c40f8806b0c46189436a86d70c2a18e46b3811d036207c403586270d8e192424981d9041a33e42a584bf19ed124e03b83a5074618dc5018a3103f601ac31186270daa1b1c3298649092612fc665449394062f1467b41b18a6a02742e88a21144625840998b25074633e45128c5f141e31044ff8cfd02c62d74035850711aa18942d886d7098e18e4352810b0dba028c05086c2823b0ea404e85870afe176c2ee8301036215a408e8327066a139c29c87f8823b0ea404e85db0bba06c42b4811d06c6140c61d84930c6a04cc31b8a3b08ee11d42a7863107e211e458346358362140c61d8cad013a0ea42ed85dd0ad2124c08e806b0c461b5433c8635147628442a78505075e32ac51946358362140c61d8cad00d6189436b86390c461b5433c8615013a0ea42ed85dd0ad2124c08e83631ace287c2a783b10bda11e423a8a1c8a070ea404e85db0bba06c42b4811d0602161c2bf8c7f09ce140c0358133147618c45104503860215fc2c384e718fe0ea42ed85dd0ad20d8c31186270daa1b1c30a866b0c92354c1f8847709fe140c318c54f0ff1140e1f88363141a330c01f8003032e096407644ff94420b365c68a2c836304740d8821317f106c608e8c5306c606c4099863708ee11d41f884791a6506c604e83630362318c03586230c4a189c36a86d70d8e185431c866b0c9235941448a0116ce00fc12c800506060fc406f80ed1391002604e8c6300d6189c363866b0c4a1b5c31c81ad06c63104085809b0012027c1818ccf138d06c604e81b1059a33f40f78a00859b06c408e806b03b231b41068c6713f5076603586230daa194c4fe8c231abd06c604e8a21141e31b41068cf5147e28aa08ec09d023a30ec0d883270cbe027408e8c3b03620c9c1d485db0bba15a42498cad00d6188c31286270daa1b5c36386150cf218e433581d91aca0a2414582851476258c2a783b1075e140c27f853d08960c1418485b3059a1b02249c5d1188228b429c88d683b3284450f85ed0a7a287466e839d142d06c608e807706c617441d281b10c6e34d44e041b1873e0e9408e8c3b00ee0c0404e83630afe17442c481d905760964135841b0c6a124c0f689f90362233a249c09d00d6189c363866b0c6231844fc849301ea274a249c493194127e651583fd138d18d61808a1d142e27141658ba307fa18d430bcc47060507661cf83a5023a01c403b809d03b2318c03586230c4a27ec36a86d7097e19e431c8545194615341d883af069a185c5258a3906a60a244d181090232016a30bc47d18d228dc519834f065a28ba0ecc39f074a047461d809d142228745078a1703e20b2c03586251a9a1b5c1f9867314360cfc1a7832d1425047618083a9013a161c2bf85db0bba04742b484e706ce07640998a3b0ff2153c51089ff13f2130c30541d9813a)))) (q (q (ReplayFast.packedGroup 6 0x6c60d8830f00ee072c61d89a116ca17441b18117002a162c2bf8502934300041b189e713da33a45d5430f800206c44b2807703960d8c2e8830f13422d9408b8015014e07144b48b2519d2290a4d0c9e7072a278a4b2c07700020d8c2e883971a260e744f38a49022e141400a81c514310c3e0e581b100ee0d8c1878ce9178d0c3e0008103039631fc03b83630ba20c3c5b28117002a029c31ac1c512d10c3e1be8077000217444f689d9175607540e2899102ba01f467741b180ee072c00083630ba218d40d88103134a30ec62d896516ca045c00a80a709fe26841d4830f074d269600086350362040c0e58c7f134906c603b83631a3634141ce81b10a0a29024d2c07706c617444b28b65022e005405381c512d22686592836786ce272a4b4c60912c2259e282861c92cb020c1be8077000217444f189ed164a2eac4f28c3f03aa07044eb8991038e01ac011835317ba011a31ac58b0afe072c31a8b65009217441b18117002a140e1398c308093174403b8363022e00540e280a716ca01241ce8503026e27544e689638a0a2712281cc5b0fca197c28184c312c3275446bc0f113791f96041837d007a18764e680f1136d01265b2857f0602161c27385d100ee0d8c08b8015038a316c05380171702046404183a906fa00042c48103074e106c1a4834d0d8632ec03586230daa187433c83af075a11e446981af00921f9429b88d5824626923f2c465124d1b0e4e980f11375197e50f84c313f918d600089ed0c6a30ec32f4635800227b40ff808306fa276426186350cbf2eac320c39d0c5518d600081d517aa2642318c0010c5f27b4315c5ed13d5072e0e5800107cb30a44ef85d106c60aa608b80a701e226ca0e5c63f03b2124c00083630afe17442c4837d074a0e8c081862b0396279c3208b65022e273c20d809b07fa233c15483e48c5700041d183630ba218364f18b65022e272c053836781e226d20e5c001074a040c1d1839f06fa0764249820706c615fc2e8858906ce072c4f28a4b03ee2d9408b89cd0836026c1fe88cf07cb0a9c4d5436786ce30ec00083a502060df40ec8493040e0d8c2e883e516ca045c00a80a709fe12fc01e81f70c1327142aec0f1135d13fe2c5857f04e606aa1f2c367187600041d2810306fa01c40ec8493040e276c0fb809d007a0d341a78353097e27844c88545006a0f921b3c001074a040c1cf837d03b2124c1b185d109fe28144f28a4b03f60d9a27fc001074a040c1be820706c617442ae8117002a071427f81f70c0b07ec4fe44ff83b2124c10384fe8abb00041d2810306fa0764249820713b207ec27fcce50079124e000836300fa020c4d0812313cd11ce07889b886cf2d9408b89cd0136098c6484335860608765c2861483b30e645bb41b180020d8c2e889e3036228520e5c00106c617444f28a1703632efc08b4103826e04ec4e98b6513d5027601e806b097e188c2a286d50a9a334a01ec60d19b900061b1800100f60204041803d013a26645138b79193e040c5c481cb03b2288a081c213073201e204ec2bd007b040c1b18001010201f4041803d013a06c44cd8cbf147506c62e88473020700040408083007a040c69484fe8207000403e8083007a349c6a88cc1000201f40418d27007a348c1b18c3306c60004040807d010600f404e85870afe0e54273853907721fe204ec5870afe17445138a3514a2349414485ed149e141429e8a4911aa2c941ce896909cd00f601e839916ee304a046cb910cd100f6000808300fa02042e88a27146a11cc6924009946a162c2bf85d1140e09c412e889680030d8c04e800906fa01a40d8800117120c9c10e8367071e0cd401e8cb2800306c4004837d06c6084c59c809d000200240d8808d06fa019c2e88a2718a6281c58f81af0f590236109837d06c60234081855d198a285c1c48bb486cf0024628800114a2293c1c7838b14122c94524421d976e28b2081c37d18da33e467f408d944e283c106808c8013027400481b1043a2e241938367020600f601e85870afe17443d6853d035e141429c87e517be2c942734103813a06c410e832706ce2e24004800102060d8c2c3857f0aba124c19a89fd0a7a14e43f284e7060218245ac8ba500d6181410d4493800200240d8855d013a0874193836717120e5c249806b026a26a2249c3630362174403b82bb04b20004004855d072a027410e832706ce2e2431386c70c56087c249462b97fe27f22aeca190416157210ec1b1001200041b185d104260aec31781ed043a18ac1cc8b388c570964503826b18a6273c4b38641013e04c4648421d801218bc0f683630362174410982bb04b200045b3864b0c8e1a3c36a862b0ca601ac10e81350a9a19042a3462f801200040d88213181e15761b185d10576096450c8c3b16f6071450381c702ba07bc5cc450397ea28320e1c1c3038e086a249c0771a110d4603586230daa194c5ae8c20836302746094009800202741b18a27001206c451681cb144618bc0ecc39503b20cd6105808c83970c9c4ff8a2d0b0e15fc18084c309ce1f920d8c009000202746078a268013000404e8a27036200240e58a2283b3141450741cb872a28841a88a2c801302745108133036228b40ff806b0c4e1b1c3358001039630ec00441cb945a289c27f83971a1506c604e8a210266000451383990362) (q (ReplayFast.packedGroup 6 0x3f45b2827481fb008400089d903de30e202ec0fd0042017429f8b8880bb01740d8c02116ca084c5f940fd8092008402e809d0416084c1558b89055214143008a04813b2d945f9802080bb012400089dd13ca276402e838906fe02744f5405d800200841b185d100d6300c313830f13b61b1c109864917de0aea024c2bd004300041f281b100020d8c0108b25009230ec0e580f100ba018c0338103073a11dc23a834b068e13fc1f882c7069a2d944ee89e313da123418189e70cce125419a405d964a0cf400083630ba201745ad89e3022e005c1a5839d06d901761b185d1038603f408b8493002e029c1a5834906fa0e4c1ce834d059a258403586230daa19e402e83358a9e0eba07ec00106c627744df89ed01020e3c03586270d8e19ac07e834b058e0c0c1f883fd08ee27aa0e1c00106c62d944ee89ed01020e3c03586270d8e19ac07e834b002e0b1c66840fd800219044f640f1873e314a024c021164a00041b1804900c6019c081839d08ee0d2c27f83f1058e0b445b289e113c6009419a803e80930084592800106c6174430681b1004233f401a83630ba203c408b8017069601241c9839d178d03c667e8035067a00044f689dd13b22bfc1c780811abd00d6592800106c60e7c636834b002e0b445a589e113ba278c4ec89db004a020401f86150daa188c323806b178a0e0425f855713cd008601a802118760c3c2e88363022e029c5b2861d006a008461d830f0ba20d8c08b80a716ca30ec1b34021804200d40d8800106c6174463f81c316ca045c05380f1026e040c4e583a101f903c60d88035004231fc0e185d106c6045c0538b650c3a00d463f81b10042070c28180f107120e2c5c340f1982e17441b18117014e124c5b286a5138e03c44d845038ba20d8c08b80a716ca23544b041c380020d8c4f6830f13ba27944f189d90716070c09b810317c226fa0e1c0810002174403586230c4e1b5436386150ca6192428189bf04c618840cb853702ba070a281c0810ba2140c00a8d0c8a070d8c244c0e704b211ce6058196804300d40108c3b061e17441b18117014e2d944b4436786a2157428288d686a3258c4ea42ab944a283c2828a2c80430c0401a81b1000231fc1558b650042040c27f804912c900860d8803518fe0aac2e88363022e029c00a857f16ca0c042c48351197200d463f81b105562d942e88363022e029c2398035036231fc1558b650ba20d8c08b809b09260c045cf802106ce1a9460b43679832271c4fc89aa80430aac2498301173e00846578d190c610d462e880770c690aae180857f0b0e139c5cf80010bb617744f689d909860d440818b0b0ad20aac46e4351898600044ee8081007b09743104035806a314c01e8035036200041b185d106a22d9408b80a706ce04dc08184ff01fb11dc20180fd13a10d9e01a836306ce11d40d8803d06a2055c5c04367836200d401e835116ca0d8c2e88117014e11cc0d88035007a0d445b283630926174408b80a70912083400b8cfd0c120d9c31785030c3918be2bf85891901140e0b18b5d07121b0a244c54b09a20d9a1a8ccfd00020d8c4f189d906a211dc2088403137e03dc4f443518002278c67c89db02c62774040810313d612241a8403d806a314c01a8301007a2d9427f81b1092617441b18117014e2fe410680210c3913fe00083630afe162465c810289270d8c091899880430b2c1c38cfd0ba20d8c08b80a716ca01ac31286270dae1b1c301864905520084239c9c301e226b2010c5d106c6045c053809b16ca058c0068021134e098c5b342a98ba20d8c08b80a716ca182201ec0350002279462982cb070e06c400089dd03e202044ec8bf9041a276c0b1803d06c611d423c847707e200041818d37013b2c2c4f3403d800227645fc820d13b6058c1c381f10102040c1a8403583620d8c2e883a3006a2d9408b80a706ce06c42e8807706c600d408b8015038a072c0538b6500020e940818399007a13fc25f809c8397318c6468a0e813b1f945248cdf144d00f62e88363036200d408b80a716ca0e6402e803d0c39017623989ce807b0b2c1be81b119fa00041d281030732124c2e8807706c600d408b8015038a2d94053860900d6189c363866b0afe16241d1841b17021f9404e8303097e0d4c4fc8b9d035e048c0ab88d3134500d600083a502060e6424983a306fa01c403b89dd13ca279c4f181f1013a00f41a6834f06a612fc4f08991006a01740e38b9c836300041b185d10362277c1548c2883630d8c0d881cb0406340a0e5c1b100020d8c2e8850303962c941a589e3002e045a0e5c503039606c41b185d10c5e2d9408b8d03014e08044b0896711aa285a1b6c5ed06d923562e88363022e029c5b285050c1118c62e88363022e029c5b289608c5f00041b189e313da0c3c100862b9a0a18aa281c1cb18fe06c400083630ba2140c23b83f10c5e0cf41a58019002e0b1c5a589ed13b22bfc1c7830b0cde1a3c3258c3d00022f144ed462f83620d8c281847707e211d418081cb18fe15fc2c4862f16ca351a317c301173e00044f689d913ca0c3c26182cb187e0c2c4eb866f02be31ea281c1cb036200041b185030696005c5a5862e8a07072c1808c7f03620d8c5cf86311a0608046578cbd0ba20d8c08b809b16ca000408189d51986283413189ab00fa2352187c0011939) (ReplayFast.packedGroup 6 0x11e00381430042001c03a863f00da01cc2e8805d01fa042465d4021827e001e00382010042011c4ef89ed0c56011c01089ed13b2277c2c585870afe139c4f184c3014609e407889be808f0004023897b0652001c0d680471aa230fc4fa80271402008460d8a3b146631fc2e88201038a057451882cb0986028c4e4809f0262003430186d70c4a19a40358bc100fe2f92023c0210ba2001c10081c1038e075461f8133008e02441948001006a25fa048c099072a01e201ac001130e0e2c01a40478042001c100858b0b0e15fc27380a304f202440918047140a27345268bf101e3098c45c404783aa08042e881c1038e07142bf858709ce05740d68047036203c413189cf131e0a9c69741b18a7a22e2023c9d514a2348c6328a47013e011a048c5d1000e080461f81d50382071c01081330362024403c8337074d06c65cf800112fe00d407e8123813204761cb80788147174400382010146071207ec001130e17b44c24021800e03f41d183a50bba177c0ea81d906ee174410081c5035a15fc2c48021146628d46a88a391462028c1a989c908360ff447440fd840208ac2a340218042076400382010ba207040e381d5187e06b467f80fd0c7e01c42e8820102130714082c0110081011e165802706a601fc023800d0c0e187a081c5dd0bbe0ddc2e889cf131e0d4c46282a7113d03f6000803512fd028e00a858b0afe09c40734035800225d44c0897312d607ec013835300fe31140234007800e008464e8133146603f450840218042277c6798102804333cc31b4007800e00d464e802101460414000832912f504162c5857f04f2041412e80f0813b295c2f6809c820b0a2463b40a3804200d40518cc681fb141451d40a38afe00d42c384e7004232742c5800704f2174414480a3140a27345268bf104c62262051c021006a32742c5857f000e09e414485d1112e028c078c25f1385028e131835080bb0a242c5857f04f2162420d80f0804300d464e858b0afe001c13c8021000225dc5088a1713fa271450f82630716017464c83a108ee0fc46788323000225dc2ef85dd143201fc4cb80a3063a0dc2051c029012230dc02d405d8b0e15fc50a84e70cbe22e201ac58b0afe001c13c8001040e01744ef8971012202844ec89bf04c615fc2c48cf313c6106c01a89ea80bb001c02e80fd0746081c051809100f103f62c5857f04f21624679841b01fa28045188a3913920ff413088ae81fb16242bf8cf308360a24078c5d1112e233c06f825d1385028e2c5857f04f200042e8897512de04744bd405d840e162c2bf8279000225dc50889fd138a0244131805d01430e8c03c405d938a15fc2c48cf3142a106c50e803587fa22ba003c035000e01942c5857f00b9027612e8a0c80cb00044bf8505130d001e31f80010b1615fc003805d12e1001e1d28035004215dc2c5857f0ba201940038a3914160a2413880e704ba026c05281051376094c05c885080cb00042c5857f12fe0176138800981ce003c5a7400786fa00d401080070dae19a4346800913ee0fc4234847916222f5c5a7400987460df4000858b0afe25f41658c8308d20fc4338400787460df40ec867300ba001c51a8a3105960cfc1a980491335001e1be805d0ce6193c31c809503b20a246498009000e042c084833f038e14642f585070146028408c845305460d4c5ec895f0d810176339864f0c7200044bd895d0512324c003810b133a042201ac021000225dc50b8035143e0e2c032805d013a285a032c00112ee285c50f838b0042019402ec06b19762c2c02e8a18813b287c1c586270d8e19ac65d8be108ee28541f882cb0cbe0c2a032ca1f0716189c363866b189e1acc165865f060900d631f8a1703b228641bf800112ee00841d1803500d6017603f8997009300a46024035942e2854165837f000225dc31286d70ce60cfc1a783531426265c0178c04804300840fb81f5140100863028a10800f06cc003810a8003008415e8035000203c40104035804200041b18c3b00ba01240918b8f006a1ddc5bf8992806b00040108049064e0d8c02e820f1702174415d815500f20e941358035138e04e4515405d804200041b185d1041e0aec1358c3b006a2ea468b830e800300841b185d100ba00045b28117002e0d2c03b8bf280030174024803500c60194010800106c617444ec89dd013a276c10582bb038a096400c821f06950276024800113ba276402e8b2513c60cf401a806700c60194010809d17122bfc3058bc4813b00d4031806500420d8c2e88213073e0aec2a382590a9a19b202ec02106c6174402e8117002a2eec02e8363009200840d88b890556048c5c78777055214140e6899e80bb012401a806300ca008400083630ba227644ee805d16f6082c0e281c7057605745cd405d8002279401a806300ca00841b185d1061e276c10982bb04b219b45b4854d0c96151c2a2868f07320e8c25f866f13ce33744f140358042017404e8035009203c60788326813b03f4010403580ba0d8c2e88035022e005c1a58077013900d602e8049164a008400089d913c627740f7803517120e3c2618c03191503f607e82bd0925017602e80f500420d8c2e8820f057609ac00080fb184d0176010858b0afe017407e8b65092609d45ca40fd810200840008c3880bb00841b1858b0afe174402e81eb0576))) (q (q (ReplayFast.packedGroup 6 0x5c24d0c49d095d267e0a08896933b2e2410985448d8f1124363499b8b8a104a358c51b0a7212743588508933308e40628254932f14dc24f8508932b14c402b81e493270b9417a801a93230b1410a8552931f14fc35c498795be097456b497188a202ec4b84985930a2aac1a78aa6930b0d4c1aa8ae293072b741308aee91332264240498188761aa24bfc4430b9d25f657a85f092f712541ee437788be0dda4bcc3950d9625de2d485ca804f1704013497588aa10cc3444973893a12c24b8c3cf08460f7a4b7c3670c1e154235dc6bb06cd25b61b383eb095d25ae5f485f08c2318441ef49698ce60d8a32fc5970cbd259e104816d034925961018b5282eb146429e83950dd6257a0b9c17302ea164a4b1c1ed185525860fd813b17a5257e2d885f092bb005c3f28af301a1237628d86d88dcf1b9c36448d7861a006a46ac353069e2a42469c553119f183c36840f7953203dc5414097812e022454b421d8702087418448c5806e035244cc4bd072d225e105807890a300ec00d47e5894e170c2c9471d844e14c402781e48dd3051405680ee8dcb04a42f446e3856208ec14846e195ea17ba36fc4650dbb175c20f8b408db7097c56946d9893612c236bc3cf083e0f7a363c3cf0d8d1b5624086cf897a1bc2363c41f183a0f7c34186ec8d8b0b8c00d40d988aa0b32069c0d9001e034a361c5390be11af61f786748d6717e42f446b1895e14fc35745f58bea17a2355c58f06451aa62de85ce8d4f1a0434e84af0ade0f7233ac5130ce91a962e2841a8d431714139469f85e21a661e8830e8d2f0bc418e468f8bfe125a346c36707de143a344c3d1064d1a1621e82cc8cfb17fc33bc5a50bd119d629c850c8ce71a0c1ef46718bfa17a2336c0c9055519ae25284a30035199e1f4836c8ccb15d42f4466381960952330c43d092d197e61785ca8cbb08d414846598196095a329c6cd0d5d13262ff85e887db003c0c5435189920fb41a8464f868e0d2c1688b0c8c970c1410ec21d007d19261fe85eb09aa0382323c0250c8b020401f40298052016a051c0ad0145190e29883788c8300ec0c7818d0032032c17f463f831a063c11b825289bf07ec0998b7489b3136426f85928c7311742f4463784662c8a31ac61b07ce0ec2318c14d01cd18be16185e88c57003c0204629840e1564116462784ba088a312c2b500f1188e1298190851b053c14642bf857e17a230fc0d101b202a4591461d886a0f440b8460d85920c0a2a4c3a50a910a361098b12845f08bc146456388b60c9a2afc5630abe17a20efc1df0bd105a60b4818e8a93084c2a44217842e181432a42d5812e056a169c2d505a6164a304c2c10bd1181e0478bb2813300c404c427781d21714138426f84de161413b460597ee00fa301c1ef0cd9180604183ac8bd70e245e045d9806e2c822bbc5d1165915ce1c0830489671664259424f8b3a093a1f1c59b07c50f862cd83e087bf166c1ef43dd8b360f7225ac599096912be2cc84ae89631664258455d8d9e1a9a2abc6cf0d1114fe367869e872b1b741ca45038daa323a27fc6650cb112f634c8696892b1a6434244938d3219da234c6990c850fbe35e86b087db1af435443eb8d7a1a821f4c6e90d550f9e331867c87cb1a3c32243c98dca17621cbc6e30bb10e5636d85d886db1b642ec43678dc217621b1c6df0bb10d463628572855f0a2409981f7055d09562d282548527174414943278b460fa2191c5a109790c762d183ee861f168c1f542cd8b460f9a155c5a307d9094e2d2825284af169412b42958ba20a52148c5d10521019619e80648553169458e42518002261a115c0011309087e000898283b300044c041d5800225fa0e5c00112f9070e0008978836300044bb4143800225d208dc00112e50426000896c820700044b54099824e026207ec13f16f90266044805b00b202640ad40f18bfe0f22051c13f01cd002609f8008813b17fc16240998bfe2be2048c68f0cc101fe2f182c480cb0af4003404788ca20d2017c6630ce900b60168b26800f176c16280070ba204f408b800f1702048404a8b65008200044b780f312d900ae053801a800f304c01580071876011c64e402b9826001c03f8c3b0056019402e85dd005e079c0148b26805f0254101822d169e004427881a4805702540038c3b000225dc0158029008100ae0038c3b132e00044bb8a170bbe15dc2c585dd00ba27c41288b4f00562f5c01789af14260de408d824b06aa1c7203fc047000d01ae09f807880bb00b45a740478406134c5c5403582ca063a013c31108310086106854a801b18a403540079826001c00689df18f227b42f68c6e801b0084000897b06520032010c007004e008452685ed0286292a010c0070286162c2bf802104f2009c0068301000e04bc03985d1008e30fc0ea81c1038e00d419180fc806b0ca401a4047995e0a2404e8c76804f001c097807500e6152c2a384bf004e28140fd813f139a098c0238163033a1924363865c808f17444ca8a16804f001c03a80730a8e17444ca858b0afe008413c81d9000e009c03a80730a8e07640a882291961009e2ef85dd02060ddc013828904be31da013ca1913fa265c1a98263113d003600380750c7e2e7c0238a33140228ec5188c250596130c09f89c9013e14145088d51187e27d4013800d0c061b5c3348bc118b1) (ReplayFast.packedGroup 6 0x4b446280d503d2004461e46bd802a005c0e2807706951ac6039807501e11a360098190849b027c346828104991a362e8845f0d661fa233ac27b117919c617789c88ab70f5c00d450f89e2252a126c1ad067a0934287855b0b4217444378885110e220a2adc45f0ba21aca126c24d0baa06b419e83bf10fe220c33a855b0c4b0fa435a455b8a721ac42a882df075227221dfc1b7077e174422f839f06960b444e483c50ab601e42f4810d147509360d6833d049a143c346886e8a1f117c2e885a10ce109360d6833d049a28621dfc05708be08a45108a3706be0f14312810d00f1027e04f83bf0a1e0a8414c87388a1f217c14e8720877f027c28783bf035a0cf450a87e68b7b16f420943bf98aa0efc51046af892a1a8a287c86f013e143c27b81ad067a1a362cd868c8a1f06b419e885d049b166c509887e81e3071400c834a813f06b419e8021013e143c35e80f1049a21ba078c5a10ba21d7c3b4888b01e20a8433a86af0d9a1d742158976911717442d08769110f03c427686750d5e1b3443e8881085626a23b4c76911091d7e4e188828d7b1af42ce8021035a0cf433387e68d7b0cf40d68021013e2894346c667110519ce1398595828a02b4088450f813e008459281ad067a19cc2ff81ad0ce6115c2e885e90b2a15d4287875f110e1a3422b86bc910f1654516876985421d823afc1ad11161d7a392ca2f07bd143e339888f10de2bec28788848d7b10741de84968a1f21fc287841d0842104c43b4673910e1674392859d0d7a1da428986730ec210ac346ca110ce919ce2ce82a1017e28b43468363085615bc3394769928228ac3b449418b3a222e1508a131281221e447886f12da221c445842f0a1d25b6442842b0a1e21fa04fc5f9013d246e24d851b12d9027e04f807500e2246a524c6b70aa1291e2d8853b0bdd28ae2ce8a1313870a843af491b8ba2167c2f4845702b5027e2fc80210b3e17442f4845706d2027a06bc46507fd027e1a580170026035c16882db141e0cf44e1821503a6089c1918a3d056a04bc14181ad09e6259c4c0813d027e010404f887d0b3a1af635e850d85421c0204fc50d0b3a027c392c91b049b0a8437e409f813e02f455d8ab70bda2ae204fc24d048e027c52385ed145509362ce8725049a284a286c88f1126143435686b70aa6220a523ca6b01ea2ac204fcacd157a2afc5598ab504ba027a4e1c1e90696004c0dc89c2948b14e429e891e9487119448148938a72224a520c3d90b2528fe19684969473029413a46a58a7a278a2fac3d901c61a922f2c59f0be9133e1e1864e804306dc2e88229146e0d2c00b82d905b60b4451c8a3f0c4a17941b089dd142e0a3c2c984cf0041285e2fe8a168c4b1744338837b0afa0f143128292947f08a451b85d1009e0da403c867114770ad42be8292947304f40884a37876a0e7c4ee4a35844e07a2359c59f0d6528ce23284809463059c1914a2f892a1b4c4bb4a2d9426199c4ac491b9426199c48d4a2b8b3a284c35e8a2b0d8e02fc33387689457284c333893294530fbc37785f0944f061c1914a258b2e166c43a4a238a76257a510c22913b928562ce86668d7b285450983670d7a253250fc2ef06451cee14c82a10e75143e24e8a110a1d2876394829d10cd194e32989a88ccf19d4289866694371b2c2e54a1990e216645094a1784520b1250ac5130a2a253242ec8710e3e21742cc8515093a0a743464a138a2a284a449c53d1125284e24e868c9423194c4bb4a0f841a151a447c5150a26223a00fc085003d0876041821c8c9304e432446038102180a4f8c51513e1042e09a810a934f168c4d34a0d83f23002342c4550d0927a601d89e88af3080c2bc4149829215124e4c45f139126c609f80e8932f052c4d846d78a26265a08ac4490dad00060008b168227174408a8017022601d41a58147000d038626680e0837b08240de4a0b873a0d1a504c2d10555281e1a38077037e00641a44a05898626f2501c3ab08fd280611d827093ff10d416649fd840606a24fdc015001e06424fcc165034d27de28d84ae93eb164413a49bd8c9626f24f9c3a5029e11d20cec163033927c617084b493df144c28b851511f91d16228844f0e8927b615082a3102127ae22a832681ff03fc533440b817e1b1a043c40b169100a6043802893d3074c25d89e782ce063a4f2c4a90035278e2d48af70bdd278622489df8856197a4eec5fd0ad118ee0b68b34807b07ec01e457989a606a22a2c39d08e9150e2a180770a8903862c085790b0e16340b782030349027e04f846501c218ec08549db94d203d455749d98846109c2148916936f13240ad49638a4212ba328c4c3136d06ce0d9865112c5275e2e2827893ab163415541d582be065a032c06503a9274e53e835514c9274624e85150961273e2c68581083127362fe89aa939716a42f749c98a62015c1bd464b8016000c32549c78a5e17a24e2c0df15d1270e27c819093830f3c1ee49bf8a5e0614355c6ab164526f630581989377071411d82929373057c4dbc1fd033126d622e82cc8c0b181433d49b389ae2d4a0ebc16d03ae2cd24d8c20f1a6906760fa819c81c304dc07049af85fa00dc19149ad88720edc24b475386ce0fbc28447258e4a02e405e87528e4b1c9405d8870935717442f449a98b56172a4d3c3d1134b17142c949a38882)) (q (ReplayFast.packedGroup 6 0x5c1a3807502220efc0a38941003201dc0df82db073e2c9419e86e3052a143c4a1476385421d8614f87188a1f16741b383ef0a1e2132390c8890521027e04f89468ca7170c2548592877f24fc2268760844b193c1a4801300320d1c1cf839300ee0a04010833d044a221c0df86e30e4211743b4841d077e194c3a3c4f10f1d1c861a38077069200641cf8393110e06fc371822510d20b6c00b8075164a0cf40888b37052a0a9404f88808c9f124c0104295852e1614273864f0c76083c14a424d88b6093400d82d106f604941554297852e2cac14944cf88aa055c39044938b4614a422d89cc86d32bf42e5436582f21dda1b0c3610e9a112c3b3436188a6113447d42b5856a112c2268748856b23dc2298762828f149c3a3402189f6008204fc53d10d62db44af4021813e051c2d08527139a089401083650e8e0d2c03b886f05661b8c44689108567133c0df42258a4e0d1c1a48393073e28843a34147813e224444a89110a5217f40108493013e051c1cf834b0032005c16882b3044a0f141b082b50afa2732159c0730566083414882950afa05d408842258a5206fc3718369088e215c4e6804d0afa0ad20a3c5290bfa00840a38393078a0d841a589cd003215f415a82b3044a0b1215ac079037e0ad414841478a5217f4010809f13ba08940a38447139a15d450a888c828f051c1b4c27d1029051e11d86e311c20ac40df863b002a00641a58075022205d42ba8270804314a41b48021028d0da6114852906d1225604f886e9123027c1a3834900ee0e4c1cf8019110e06fc48886e30f0a223613e88a8902b1674455850f1029221e2958a2090af2434226874e8ca71454329886a907b21ac5b687109033148c1ca46a392f61a8a408c3cf12550f0e22883c2809b117c026425b84b60ffa1dfc27f10ad0d7614f81791635027e27d833d013e14ac2938529068e0d2400c8077037e1e243f186e306ba23d41df884286bb201c14f835d0ebb09f444f464f8346139a267c4a514610f0e224875c82eb1744580409f89f6027c0ba83c30927055c24943c38bf60d1c1a4807700ea226400c8017037e055c5254175813e05d426783c314420e7c32780570dfd027e27b809e8e2314f42d885ee813f05d404f87890e22250c2cd8843127e0a7c0bc8449110d1c463f1833d0e2220ec3ae829f06ba23bc22f89cd0aea28543a9c27d11691c462cd84490ea6143c388845f139a15d450a880784fa205a3a9c42b089214542cd89770a1e1b2c41386a785c21a9a287c29f11190efe14f835c813f05d42fe822911320d1c04f84490eba0da61df8994813f0da404f899489eb113c22488ee82eb05d42288119149a0da427a84f7054211442cd850f111a0cf4287851908a2166c150836d07d221ac50489428a1f143c19e82a108a2166c28a836d07d22842287c4fb128513d608c849309ee13d2249c4570926273403b8075146e15f415e8b370522044400a81be89eb0a84228833d0a1e224419e84f48a1f0a84228859b107a284c3a981ad0a7a1b8c13e881880b3022402c44f58b3620f428c836d12f20fa4215886b0a1d133e1a3839f07262882249c34b0026133c0ac805882eb114408c849302ea0da427a88070b360cf44e144f5892605d4228811906d2204415189ed09ea202a408c49302ea114408c83691022166c19e836d07d221fc27a88949023146451284f510212256274886b112905d62288119067a0d1c1a4807700ea0e4c1cf8017022228844708b370e8e0a940ba449388a2046419e85fd149a0da45278a51100e166c3a984f10b360d8c36689f11352115c2158492900f0a8c4034a5189ee21fa527c519100d29362fe8119068e0d2403b807507260e7c44c8019002e28840df8a4b82220af414a4a3b8a7e1b62492c9250d4528be11d86e3056216fc31d8270945b11942f74a2b8b7e09c21aec44f06b9289628a8519101528662e18274942b1b8c1588888942313ec28a84f11099282627787f2903313c440c49c393861d4a4f8c9a9083a10ac24983c3092d26a64d4878e938713c427d853d1129222631d8a00892714f4444435d85c2145c2cd839706c6284c249853f06ba073c4f8484d90d62132448c59b111b05e444347518a2a1d423a3c01900261d1a435c49f0a7a14223ffc5190a2e200a0bac8690b3605d424e886b05c2282415189ed0ffe16d44e1853d09de20320bac89110160a8c0ba84ef1119282624e83630a7e258a4e1cb6f0be121ae2cd8803054613c443548e184760ac414947518a32145c414474785b60b440c583228e871d1c470874308961d42470c44d08a623823a3c44f089211443a3496d8066016a4a5c75708a6239a434c5170a2a21a24a0c5170a2a23fa492c49507c521ae434886b0a7a1d4a44cc393073e15a2449c2b10589223e2e8823b0fc9222e232889886d3027c0a341df879e24920a3c5d10bfa08a40f181e5146e0da40ef834b0afa005c14b8291028e0442443c49d0a2a217e58c84b08ea7127428a875286bf116c1af8393059a0f4c1a540f180de01c4078485d8b82139a3b4caf3059a0c9c16880c300351d7e4498b508daf284436b46f784fa1bda39cc34b07260dea390c01b019e282235ec481165e172a015c2cd064e0b4401546b1802e0d2a17cc4651249093622d82f90cd9027e04f845f00ae093435886bd022e) (ReplayFast.packedGroup 6 0x1006200859290d308fc00d485584220692426c0cb1099214e232892a909f290c486484d9332095411b801a908717141ec823f0b2521064f9847508de05344eb483f80ae0dda41ec99b0b8a20d62c88270906311943ea482f8b7e20ba054c0a90156164a11ac5a9046920be11f82708c87117c321475388b213223a3c42f085220ba388c833084620e2318c4190c62104a374c5b1126d16d62c285ce899f0f3c3ea44378a72234c4bb427d8d3a292212dc5b307fe17ba11ac5b30b6a22ca090c5f712fd043622e8326808f10a449640218042043411d82350242011c13e410d899e10dc086825a84fb22dc13e887e8d4b09fc45b468b8b82164c329c4a713c9011e02387e08aaf194c00d44f584fe1e7a1ffc68b07fd0436371863b0219011e02384cf899e096e090875301af13d43c4404782421d4c01080d70b4611744188789086213d4371863b0376170c2d486e902f2011a06bc1210ea6035c27a86e30c7606ec2e188350b52096c023c0470d4a20fa12dc51502f21ba206bc8350abe035c371863b0376170c352888081af12744378877079e20d42d4859910aa096c06b87110e8e220a12dc6eb0dda31cc2ab825a906b109421589028ea71d4c09048318a22273428c48178a2a1ba240ac4350d111d4e3a9880784fe1e723a9c235086e1d4a090c1210fd11d4e37182b10c76143c2e2810c836707b40d946e98b962bf44b946b58aae0ffa121c97d0d6904865178243024221f413d88b4886f005421b4243967a00845178243024221fc13d88b68487090c517827b0f391afe22487c884872054010812108de157c35f8a2f0486201a35fc6bf09f628bc3a985990a320e5437585ef0a72220a14bc6d50be5090e37480eb002a090c14b4815945e04843c4829f04f6205a403c87710aa110421389c48a33144c28c851510911da623289288ec7112441847538b6616d442947399452142e24e850a8e432c644d046e18892243a35fc44910dd1abe4c785548d0f0ecc67546758d5e12d2333c41708320e8423a464f8a5a287a2f2c3d7160917361eb830d05b900860108789024308d4591812104a516f64678976868b0f5c2c94021848a008217dc465148d062e25e86be804313e401040db85de0dc206bc5390b6a17ba029c3950dd617ba015c39d068900863c487e90042014c12087e103160a7c4038021053e20c415886e30c76035c1e7802b1069035e2d4829f056210ac1248a0104de0f7c2e280db0cfe20d434380d683171f840c582fa89eb09f43ce418b80420904215859d031625e2275c167037d0bee01087c8848313d4486844b11bd062e28b8519104d01d6592841280a701d422f852d0026014c17d835e80eb13ac03a82ef0a5a0c8c621818b04820a42275c4a5094613aa03ac2c100e9105607e8414821b2384158810d0aef03a4137402185e200822b8c49f0a6e142a2afc46510ed0086010855f01961e222afc45d0556164412980210f11149e1e4829289ff109c49544eb8792006c21bc10f052d0f26120824300350de6225889e86bf1ce41bc41bf840206fa159c5391395093e1e8845d13fd04461e889fe813f145c28c85131055008617880210502027c088824d8a26146442041258a32144c427411188ba1744159835f0a2e1464416409f85021f8422e85d1013e0a7c4218a2f0d66093415988170a5a20d442085b5104e119429c83ab1661027e14087e10b3a0444092824f0a720f2423285b30bde1bac1ca84f9013d04860908576879311742ce85390792093421b88e88793167404f83c911e9093e2ce845d11e62524225824d06da24a457a84650e2213ac4a24125804214b422e837900ea0494608824e824b0084296845d06f2014c09286748927145c28988f2886f112c1e4c3ab12dd0d7e22e85a10ba2157c59942b38a4e17920ddc2b11401049622e88e10dc6049415982ab03762bca127c5cd063909361e88437059905d629d8550822311742d0852713990086010839d029211d4039814f166d0086122802080eb1684296817480571714500402180420cf4592824d049e00ac08884eb108220d441f851300e900ae12788430056201a127c24d164a1674010833d053e1464015824f02220d7c27583c908960d9c1b683ef15ea21ac4a288b9124e14e42da8a2c879323a403a88f086bf11742d085d10a5a0bdc2f485cd06be0b3418e837b024a124a127c021049a00ac28c829f08ba167419e86e106ce0f241f7860f09fe16f429c86670c9e14241a4857105b20b4415580b7049e07242a946e1889616f4327875d013d193e30e8539067a193c13e892b08ca20f427689468c9f22f44578465084a278a2dec8bb04fa2522126c45d0ba20934359852d0692006400984410ed109360158753127d00ae3718a0705ee14b422e88e10dc6043c159807703760d2c00982d900560ccc126450f84761c82267c2b10dc6171444444938b1a164416c8577069214b419143bf88ca2d1a16dc2d106910a561b682258b6214ec23286e082230f44088402189f600820a3c1790ef1044621b85bc80eb119441e4021804201d424983490032005c00982d9099d01d611280751109027e49f844b11e901d63278347073e0e4c443864f044a008403a834905b20b4422e82ab028e25041a38077067a044415284f1013d04460908b3680eb193c11287630692))))) (q (q (q (ReplayFast.packedGroup 6 0x130c54e83a5092128ee18d8a908107020c134483d86422a4a0b9c173038918360408268862f002418b457989ae069218bc31714b1119e00480f514b10fde1c18c7c862f04fc4e24269801229620eac1d30459047618b8a90820b0e8c18a409383da0254546406b812a01aa047c5ed151d00260478329152604740498a9d020a2a34314833915320754134800901f22a0a134c26f027e2d3c0078cf3107a03a20eac55909a615e44c18b3b0a5e13f2082c10507021952082c33115220414544846707ee1834134866f15062dcc0ea4093823a2a74109809307ee28ec5448331152218343378b73057a2a340f7826915060756004825900ba07545434a3b865204145494a37857a2a3218fc31f152d28d61088a9d00ee01cc2f6847788ee2a6a518ca83110b09ac5474199815e22120b0c16103ea0662514c0e7150503be1f883fd01dd028e09c81351506028c54249c581ea2a0a428c1f717a50b4e16988508c5704046258a9888cf07ac0f681ef03e62a2c5448a9d02da2712042ca8d010a07cc2a7896704320724545402b80560ec2077c0ef1505024e1c680931535041608e8a9d011e084426981050349047629a811d150609a619c80f91531047632a8a9d06622a44164846707ee0e3c4c6898b060619bc5b9811d151a00b40048a8704b2171415e8a8f03fe0754544826901c2164c20684798bda2a6a08eca9d071e0fdc1988a9105920c0c5e5867b075204fc19c854f010a047454c83b106aa11e423e854515350fde1f883f71506119e09f862a87ef0fdc233462b811e18ac074446786722a62197c083007d0c2615e8a8e80570e3c2b98cdd06120cbc54a846700562a6a4f9c39d13e5195619b8a96803f28a432a801e9453130c1c78bcb17f60c141a6c00b0ca1086e04281fd13ad024e1c08093152d05260f78b6b043605740b181c716562a2a098ca97097e07bc6af8381070a2a4c2688a9c825f0d341a1402b825e153c042838114520c145e5867b023a0ec41a684790056052400b8a85026604c45478a8304d6039a514c2c716290cbe1658a9505922a4400281f30a9e02141c0862d19aa0f9c1a6832f05a22a6a197c0850a9e0ec40f9847d15320cbc63e8a58944f2c8c5a181cf806e03420e6c1cd039e072455241cd953e07345684a2590d21a82510c0e5143f171420b4a1591aa2b0a1aaca15158a0d5454b4a1586b20d3c54a4605810618141d742ff80760bfa1d7c34f075d260e4b3896503cd25064a0898289070eac2414a13879e10841ef411185e20442508c455087a1a5a2f5ca110bd6296c0e48a5e8bd707340e78a74811b17ac046810a9423297453981d114ed243e28b845307290da61b4890e85fb14bc17e8a269413079c045c08b00b5281e635801e88370c9420d4147828e1faa501c249049628ec1b147218a2a1c824d6c46b1359244e218891293ff1d5c05e872a937702144dd414f842a053a31cc5a30c7127ce16c834a93e3168c1388275029622244d380e884cb164c273816f041e09940d1406180620182429c23716451abe429801a86df1abc25a412b8b4204ac1b7852f17b50ffe2d983ff0be500e64ba8455086600e41664547874a151a4f2c0fd161e060c31b49db88ba0aaa0cdc25d03f6066a41ac5831069275e1c78a0493ab08340e249cd88b60c722a3c2130a8d271626981a4938710f44f549bb83e62d8400f49a984ba2a820a6c14d161126960b6820903450516056814493430e6c16b83149323063401a897f846600dc129497d81c2259419142d185a200aa4bdc52b03c525e605280ea92e7052c076495f8502200a1d7c37f075d17ee22a83c70bf619824aec3cf08421c924a4c5990cbe15ac42f474781962d0a388c7470e211f962d287e484fb14e413e89d087d714ec36c83eb0d3a24ae15286b71321236646c82a7117d24a619a86c291bb0adc1624335854a24a2156c13b055a0cd21f5ca2317ce237219ac08507062d8a0a7c49d07d60fbc49584b080eb2c5403a412b825617a208ec0850669024e049814f0239251e1c38c2c928b112c501494184be097456a493f88c61b9a495c50b02ee06b40f14929842a0b1248bc52f13aa0c8a488c20d02e626ea42bcb430321007e0f9801e8c87015c321450b8a2a142a1e1c3c310ad243e28a89a0921b02944d84375803225721b9c3750bce0dca40cc5991031240e23f86cf0be523ee113822100f123de11c82528dcf1b9c4bb48f583d2079c11081c491e70a043c2404b809628d242ec3a710ba11ba43fc0e304e9214e434887e8dd316a437444e189c2164a426c2fd109904f609e81168a4f214c49f410f8036043c29348ef87ae0b721a2c5c50689220e0c488828fcb08cc3f24103838623bc08148e791e6245c22588e691e7112422788fa91e311242414145828a03a2477cb7b0eee07340d848e993b603ec0798a6e87db00541f648d385a2006a467c34909460b44191481d853e0a6440e48bd845207a2117c299045d22de2d4865e915f164412948a984ea09c40a580e8913f163419145e58b4222442d0887f0bc91ba62d986e89133083c0d248958426152a448c233134909de13b826e902320444884883960a21bc441488d8b8621a42c9488984ea2216058859291070304129487f8b8a290243bc0c1003521be11b823900352136175884c90d308f443444098812) (q (ReplayFast.packedGroup 6 0x24e165838b170a293c182409188e60ce452c408d873a11c2040ccdd152901a61928a9880071914001819680c7100c07b400d801a00f62338a82805f0c5c681400d80d2026c00b80ad150a0034031802f153a081c109820d151a2a3c545860d051200f40408a93020a2a6c6268a9502160e245c14081801a00bc54e82111512084c547820d1516189c006802f153a081c546860d00c601dc034801717f60e645e9403d801a00bc54e8211151208345458207151a18341098a8f00ee02b454280b1015e26344c584bf09b20f24549402f801a00bc5468201151601dc00b8505055d00be0068077016202bc00b8015131a262c0178a89007a2a4c0fb831501c6069a01ec00d005e2a241078a8f00c60e3c4dd85ed152e2c2c54d402f8c1a00bc54d8391007a296404083291525020600f8654807b018c0348bd3179630ac5b98317007a2a4c26186510c42002c12c830b07e203b201ec06300d231f40128a3a805f024c3068063001a02c40578069002e30ac5b9802f151e09a40318069001a01dc00b80811526130c01e408188220c5425f8d5e805f01dc1058a8b02c619440178a9280c7003403b806f015a2a1405880af00d2005c031813502662a6c547828d0012083c54e8a59151200bc4eb8a92805f26344c5808c801b02b454280b1015e005c4c6898b005e0204549800d026a2a6c046c41109960c52006c317005e01e404b80b3153a01ac546854f070a01ec0488a8f011a2a240a480811526003454a80ad015e01a425f89a1080e2ca418d832106522a6454d8a91152e180452c408181662a7418b802f00f20234544806900f600244eb8a58801b02cc54e838b062e00bc03c807b01222a3c0568a85015e01a404d8081152600340718b2905762a6c14181351706042a006c081152602cc54e838b062e00bc03c807b01222a3c0468a89015a2a14034809b002e0c5425f800d08ed02060598a9d011a2a242618080816700bc0488a8f016202bc00b898d1316225425f84d915260abc040c317005e01e403d808d151201a41c38009137a2962006c1350c42003412c863d05760a0c085402f810202cc545802f15260e6c1d18a42820f141454e402f811a2a2404080b31516058c1be80ad150a01a404d898903462a741d2839f15362a5409a82cb001a2f4c3168b6b0c7a2f2c01784c1098a042c0838947067e0a1414583f90a022eb20d1c16306fa02b454280690ca2130c3268c89188e04d40d58a9b05960e7454a408181222a3c0048a59010228da059c37d011a2a240568a8500d202cc09a8a9b074a0e840048a9d1526281452c40b386fa023454480ad150a01a40068c2b17a618f45b98bcb01662a740d1839b1526130c1a681ab86fa0c120d1c0ad150a01a41be808d1512003431e80b3153a2f4c5e5809b002a2a540e2828302162a6c1d08a9309862f0a059c09b002a0e9454d81ab021502460568a85015e026c00a82a5034602cc31e8091074a07fc54d4091834607e40568a85054a023454480b1015e00544c6898b04da12fc26c8a9301220f260998069002e32241ccc387055f0d2c54a426d8a96068a0ffc10b05120242082c411020902ce0d181f9015a2a1409980b1015e01a418b898d131600341be807903fe2a6c059838106fe2a4c54a841109b22682059c1a3015a2a14099806903f2003418b837d016507fe1c1809683f30c5c03d808300f20e6454b409181222a2a0d1ca9d015a0a940578017002a02445458505152a2c5423c4093871e0e2c5498b251529024614981c4811b02b454280b1015e01a44c6898b011a09641358a8f026607e454981a309b62a740498c35071e2a2c0ff8c2b01220aba0ffcc3515160c5c03d808300f22a5c1c98a4083f302341358a8f015e02c44c6898b04da164c071801709ba041418a8a9d074211e20fbc4dd09ca164a0d5c2830389068e00a81a48167025c03c408d802a068a034ca5503d600540d18a5500d22a740fc8a8b186a07fc1588a8e80d329540f5809b002a02341d183a5073e2a4c54d8a9500d206ac12c80b315060ff45d084d5128d02ce00a8a5503d601a40d5898d131602b4058826d04d62a3c4888850812708fc056826b052501a604683a315260e7c54a82cb074a2a6c52a80690136005c007898d131612fc18286691722024c14183c90216136c0598a848127023425f839f152a0e9454d83a3152629540f5809b002a0c5c0e28a8b03ee2a3c15d899704b21924541408d83d6005418b8079011a07140498a8a811b07ac52a8017001e00544c6898b079202340d284db89b61382046c017050629540f5809b062e02c405983d915060d2c5428a950a9612fc2718a93011a11da52aca8903de2a340fd830894a3040454c412f88fa0e0c04183e7025e0eb2526c31701d1180623e83830106140c33c8601025e29324b0ca9d02da2a2c5928a4090a307dc54544df82c6020c12e84df04462a145fd896110a22a6c09b8a83015a18aa527c4bf0986259c5444a4d81060ea454a835506fe0eb2525ca4b02760c22525c083071e07e42818615149a293c2618a8912ca292a527c1f9071e020c5e74a4d810612fc5e74491840608b41ce8491152a29241ce8a9519ba311c30d808303a6292e6548a86949314145454491862e12fc2488a890406259c03c8a8b074a0e74521ca9d1483141454a4491897e) (ReplayFast.packedGroup 6 0xc54984111536101c54c800914b22a3400f8a89003a01ec082867b015e2a5c1c1847d075a0ec418d88d50a9e2a4454a8a9d004a13440584003815e01a41f880030c2a2e14546801f151207bc5cb800d062e2a5c1c08303001603b40cb4003801a0c5c073800914b22a3400f8a8900d20fc412c800315361014528400383de002452c801d071a025c1978003000a185c326401f951a01a41f8801d00f6002452c800d062e039c1358a8f03e2007c549862b15360e340858d3c803f002452c806700d100760068317003e2a4c015801d07422a6c09c8a8300c603a200ec02b007e2a5c00e8a89005e002452c831701022a0c09b8139151e2a6c44b828d15162a742a780230c0502060318069801a2932031c02b003e2a4c0048a5900d22a0c09c8063153501a600f8a9300122964033c40714a100ae015802f003a2a240f7860d17a6002452c802f003a2a2401f8a9717ee0094548801f15260c640824025804a0cba01fc01f107900ae0048a59005603dc00f8a93007e2a6c1c1831e807f007c5498403063e002452c8067003e2a4c017801d15120dfc54a80b3134100ae00f8a9300122964017801d1512003418b80e701d209642088a9b07060e441c48a97153a2a545d8820d1516088c5cb86150c8e0472011c259001a0c5c06e8a28803f0204180802f003a2a240048a59062e086c00f8a9d00462a2c106807880470074544800914b200bc0f783810c1a26f425f821b153a0c0400f8023112a2a3a011c01d1512058c1c0800914b200bc0f7860d001a0c5c0118bd31a7a2fec1f8819704c6026a011c38100122964017801d151207bc0068317026e2a0c01181970c9a2e5c30a8645000a03a41f886168047007412e8a88803b01a41088a9d005e00fc54b854f070a0824545820f151e07ac306800914b2008c543816500562a4c00e8a9b020e0c4451a401d80122964006813b07ee140c00e8679012100ae0048a59005612fc0428a07065d02164fc816500122964006801d004a006c54882e510ad00fe034802f041e2a3c1088a9d03d618340048a5906420cac5498a91071e0b24012803f18fa185409d8b8501262a6c1818a95091a0fc404640238046072410b406980d202060578a9680d300bc0348a93010212fc2698a9d03e600ae2a7802b0c1a002452c832f003a001401280230ae62a44543866f0976059432b818f038e0862015c54f0702183430a861b170a0f9c015408180d22a4c01782150012296418b8b53150e008c19786190cae02140d280a300f101a6017860d0012296426b89b3020e2a1c54d80230706020454e854f026601a2040c317014100be5468081011e00bc544408f811e2a5c546800914b20c5c0568a8702462a2c0978079040e081454e8149151d04be0478a97151a002452c837d09be0c22091c08f152e2a34040800914b20c5c51e812313d20e6c2a68a91152a009430240ad811e2a5c5468081025e0c5c0568615172e05844dc8a8b153a0e8c51e40ad80122964011832e811f2a341908081815e0202041c5310991020654b808f01020c5c6958a89152604bc0568a9d0106283c54540838702002452c808303ea26f2091c20103a9023e04083171a562a2454b8a930ab202b454e4081952604d4097808f01022a22056c1fd0159020603b8317057a2a3c0fd819b0c9a311c0408a9d015a2a5c0918478815b002452c808313ad0206057839f01022a5a047c0ad0bce260c2698a9d015a08a40478a9702ba0c22047c077062e048c1c98a9b011e2a520aec00914b2124423c40ad825e0df403b800914b218a41168a9d0ace2a5c041860b0c961944544815d150e008c10e832f0c2a2e1466e8a95073a02b454d415d92ca2d5c2748990826b04bc549800914b226344c580af152e04d4314839f152a3374623861b065e008c54381dd0c5d04d61be8a930012296409780af152e020c305864b131a262c54e8651151204d454a839d1536292c54581d70c5d04d61be8a93025e002452c80af152e020c325860b153a1944544898d13160cf41d384910aca15842f4408f8012296409a808f138904d64d28a48815b0ff40568a82826711f431a832e825f04bc54481330ab22a74261813482930e1426f4133826604d65498325153200240808a58826704bc54484bf0986150c54e413182be008c197817b07ca1862097c4bf040625944b389fd025e2a5c2b3822d03ce14bc27e8333167504be25f896715160c5c0978a9d040601e40178a93001229645258a9b073a2902097c5590a8500be101802e81df05bc0d2409180360b3c16b8a91075e2a5200fca93151207bc041837d001a0c5c00f8a9d073e0e9454a8a9b059604bc615850317a62dcc30a8bcb060603bc1f9825901222a62097c00d062e04e45418009015a29644a3866f188e2dcc30d848881472a741cf8a95074a2a6c165815d01060df40068317131206540b2816d150e2a2c0f681c901462f4c0d98bcb06060c1428380ef07f60fe41fe835115060a1c44240a38146042e09c813b146100be01783a312c215e2083c3250742041c18a841101ed041e00c82d7152a259c42a8107151504160f7800d062e2fdc5fd800301ee03b612c80e681670ea430681308163186c4d0812f153610444e240af866e29641998a50811f09ac04740ad801a0c5c66740938126292204dc0e91505))) (q (q (ReplayFast.packedGroup 6 0x1efc22686fa839f2c8c12980b1039d1386151829d1001137e26f889b08a61cc226fc451089e1cba23bc74508ed137637a84530f05136e37982a10ed9136614f82a30de9135e2d685af11610f161e281e289ab122424644d181120792265c18115e511b613f828110b104ee236813a823b168c08e4491873a094a05fc451017d0c16182849105461ca2262c451089e1d2a261c2a3053e1c6a260c29d05361bca257c299053e207a24bc76310750e4e44c839288cf259c2334211815203420ffc1ff0a3a084209cc58f02711246122829f06091236406829b05462194010872689130a7c14c82a11042008438a4483885e10c448a447d853e0a64182802110450cbe3ea87bd089e0cba23cc6c30ff217c223bc7b908a61bf2036c07300da08b2216c5810b1e161c2c685a1027202940748073029610b2239c2810f2111c63c782990f65119e0d2820303c510ce1408782841f0f44219820e887f038c09c443781c609e2216c4a5034a00221e2c96d03c90ed61e283b500f110862178429120d02fe15080bf032d0be617c87ea87370e6c3f544158032004c0c74411828a09ba202c59504dd100e140878e88031b843f543fd92760be45f643fb921a09ba1fcc13f04dd0f9e1f3829f05321dc21fbc2330c6e264413843f385020b3a1f3c78105361db21b2c3650f110f96036807108e90f2e4d882728793019408143b987720f2c03c4287850e1f1c21287ca8763213c4e5437580260dd21d7c23301d20294129439d819a0e721d6c45d0b1a06bc193438b84760e2a1d1c90f0e9d0e8611d82b107170e2c470439f88ba164443482f30cd90e76062801a812f0f3c04b439b8896112447143998b8608ec158867311c10e4e0f588a8814f029c06843918a7202ba09dc3d108aa04ea104c433041104ee4ba843302750e2614d8818829f14e40a7434f88ae0e2208ec3d10d15042e08580f5023a274c1a7835914c504f609e812c807700ec31f438d82b201e21c5c14504e50e262988676870f175c17083830ad615b435189f6870b14c4359438382f6286a1c0c5af13bd053e307851b029e154a0c5c18b015d0b9e57982e702910dfe0708127019e034c055817086fb031c43b43578fee0d4e140878c83fb02940744199833203a208ec11d14c101f60fe807c86a314b41a6c4570cf90d162328944867f032c331859113b50096294802486530ca412a433788862cea197c42313810ca62c889ea83af14f40eb431f8a261b0218cc32d06450c5e06588af13b50c5622a86608617126c25743098b32246a182c7170542203a16cc29b053a1c62105c5ab0b5e1e8a0fdc20b03f50b5e40982a30e5909a61348550828f051c3c542cf8abe21f2165c94f126a1b1c48e42c98b8a10644e785890b220a2a15dc5990b362472157c43d08aa0c72146caf305550a2e1a286ae85130b643f2410b930a042c554835915cd0a1e210842b0fad05960b28622850b259c0f242838896114c380426d929a119449941bd837a064c1384205840a1d2c22688f880fb01f44eb426986ae0d3c284426385321c32121c94b08a2113c3a642238446108c21788b28447229c21488ac843b113c17089250159086e10d88ff0a4a212a10dc5230a4220b210cc3d5019d085e2cc872084270eac2aa42118a2e2392107c46d144102d607180b4841b21a42e28b71144908261e880d8840f27fc05d80b910e9081622584530ec9080628d886c83ff144c47241fb8b0a15f42c5859102e507e650e829905421cfa0fbc73b0e461cec14e886083eb0a9c59f417b8a4205ea0f9c5b31459065622a81948107115c0414103971e040a0f8c22912f507be21a869e83db14ac45e40e1824e038201cc3d1007107ae11f888883af145439c41d5874a21020e8c43109fd07362d288908393022463841b38b0627d20d7c0c90186194a06dc4570a5a0ef406d41378bf204da0d5c337066227220d4c20f0351068e225848283371194481415d8a760572057c51d015d065e2cd8968832b10fc193417b889e1a9a04bc59b012d05be18885c107a2104a0b6c5a1138d04ee09d80d882c7144c21b41618a7214f44ad415f829609ac5be415d8486154201fc53b007d052622d82cc8087010c0e68aa28277105424b413984e609d410780ee826f16d4591413584661792099c47d148d04be50f899b01c6235a091c2a3053a209208eca7b06a629e2085c98515c1010e02181cd159e074456c4107802200540684105818e0304329405f8112017a07fc5ff135503e629c850a81ef06bc01e40ed8156156a073c2330fca155a070c08901bb00c402d40b389ce14d44f140838aea15fc04140b1802a003c0c740af87561542056c2e112c5028e2f1837a814325fc31b409b84662c8c350818301c6006a04bc451017625a2049c0170026033a048c091017602f439440918eaa02e4439408193b2020421784311209023e2178912811b1784162408193b202044974085877a2c32040c9d9085a242a03dc769127901a62c1859104e5019e03981a480c7167c2df85f9167628ac13982c501c210040a2403f8a36126c2a8898f095d00f62898570805f0bb44e6402b8a5e0c8a012c5fd0ced008e14d8860803f0f3c170844f07b900760c180cd04a90036298883e8017149c2f740098b1e1604138400591d203e408080fe800700f400e809500d2) (ReplayFast.packedGroup 6 0xefc0f188cf02da2eec252831882db001c0a9848f02b226da014c5ff0246027429783bf03c607a4014821f02da072403f847d805612945dd409d89ee048c056809f013a0ac4202c263062d0efe2ff8892874701fc34740218b7a00821c0c16309890d862e8823b0562143c1a18581134d0d0e11d82b10dc618ec14942d785ae098c45b433f86460c2e4be800884c7138418582a104c50c5e23b88b685b308f40d242d785021ffa011c8cf000d0086010802308f90b4e1588bba854f30d45dd8270851f10bc47942438c1209c211cc6e311c2259c20241c9839207a2107c2f505ca043a011c02305320a7c40e84890986206a011c023041e130c2464235865628fa111c45d0056030c48b421b8a5e1294335805111e9083e401829b10b5008e0118808824702b406b410b85021e2a07ec42f01fa0a8414f870e81fb2014151871e819b15c406e806f038902b618b82a909da13dc31b80ad01fa193c06640fd8b1e128c25284e4819b02b41078157070214f2056c6370552171c00f852d05de1aaa00fc01f01fa095c06684c10fc611dc2b680b70b2e0d8c29f868304fe1e640568796819b095c06682d881fb007c09185a908ee130459182570af6161411b823909ee01844c9809f0cbe107407e8607067e1064231834306422fac08582a70b69048e1e8899903de0bc421a80cd0cd6122a00fc01f044608d4091828f0436090c1cb849505a508d6111801f164608dc2c8855106c2086c09187b7046a16643fb4235846a0e5c25e82d7054e149c5f642d791661cdc4608231884e0efa111c01f0446090c09184ed09ee08c2111c5e31645007e1d185e50d4a0b5c2f384770b2e0d8c341827f05aa1e64111801f0f35179e29082d48bcb0e8c2d48597164608dc2c885510d4a0a0c16b856d072a1b2c2dd85ca85af09fc16b43a3964613b427b83a30bc7163c11c823713260c8c2f385910556122c2b9839d064a0df6319834705b90b4e38387df12e21f4a144c0c1046616940be837d05a60a2432145e1833e22a22e0c68706f505a62d28168805b012401681e48b7716bc3ef84270fe116b63ba8a130ee515362d687e0870309042a6809f0f5a16ec3f6877b0f9e1e8c14d83808b771ddc2cb829b06ce0fbc07b45b9920214844aa45578e020a743d742d785ae0a6c2ab45b78f9227843f045758b2e1aea26bc7eb0e0615d43ec431f8f6a1ebc3d984c30f5108c626b87fb0f4e1edc3ef87d30ffa127c11883cf0b360c7a0d3c1a713f2214a2dac27f0f29032e21e80cb0ae6006411b801c8b57088c2d5865f0b6a0a7439745b58706197c14e87308b57148428d88a4803b0074591817d0201135e26b88b30b6e230a26bc5b90b7624da1d1c09f09ae13042d583a28b5f10c421487d68b5b112c3de45ab88521f520d1c6ff08a21f220c5c18b034515d6226855e8a6f15d429b45958b6616c44984417926a247408a894e8823006c07680a5082d0e8e2cb865f0b961d141d186ca85cf0334173839c8527104414945898b5a16ac49842eb85d60dc229bc94d0a3e2112056c2e10a6e02b2274c585062213a22bec2e3073915d6291851b108d15ce066856a8ae328240f1456d8a461484413456b95e6154207ac95308ca24da021c5eb01ea010a292c59910bd13ae0a6833a82bb16c40ae44a182c22bc2108caf30421106e20d851f0a3a146c414441b8836212429288fc88371484291882a840b08140b18360867f106c20b42d99646095c31b833f086a187a091c2d902461d02130c2610cbd08b61d3807880e301dc038822c86ab0d5450a8ac08923145428987f489170b342f38322885b128421642d584fe1e5a130c8170a0507ee5aa89650589042e085879682932bcc0a441e1811a03840fd81e0820321bc248407d84c2040407a8ae515d601f45564261820203d4569425d89160b52068c0d104c2097456d40d18db62bb200bc01700260342254c06f00e6056a0e9c1d309d5025604a815b00e608b2081c1030589129e2c784a7095212422b3cb2304a600dc5874565879e1b7c0cb421d893608722b0c66b10d2269a1d1c5d70746237a2afc5ad084a197a1bcc379116914de2b783e0865310ac4784317830a26fc59182e505ea21ba175c9a10675032e15783d302fa0ca2064ca0b000d00ee01d831705d6139a061c0c9018619aa006c9c911a6003201dc659019600ec18b44c38a6e02ba19fc58509d20c34437420f909a0cfa09dc20f02750c2e14d84c28577146c185428f8b2e0aea0fdc28f03f5156e2ce8a0281cf169407345598466289a095c089025509f628d827c89cf220c27340eb92f223dc0754557853a1c2a2aac42f085223222a8c3d30d09140629c86b70dd624a42a943d385e60b8c1ce8af313850c76166831d07a60e72265c8730532232a260c4c10a0111f6010847d10ce0a6c40740478862011a19fc0cb067e276c0c484ca8a7b09fc3d2451781d625e41ea89ea82df10d40b74507885210bc48444e189c21c2414d871a898b1314283450b8e06114c3e045098a2e23b2283c8e508a61d52282c4350d31135e2d584d689b7136c38a829d1041136e151829b0e79136626c84da8a0713043d845018df20a8c3b844ff81960c5c12982f305c621ba274c591047218c2273cb2304ae031c43744e586fa0952257c4af10c60a6c40544e390de0df412942838506)) (q (ReplayFast.packedGroup 6 0x221a02dc4650eb100a629085251636126c17087ce80430b841f0401f803e001c010863706a5008600f80070d49007e02d801f0c6e00843c182a10df50086044801f0c6e016c0148021011a0a841238705075609f2046c63700421bd43c8829d0f021b8c0d680f90c4a0e42044c01f0c6e016c014808909b10086286878a803f0b5404e801f0552023402d85d50052155c29e80210d721b3401482a90aae10c44bb409d80b603843c4408d811a027400f408d80b60384278820b00b61e3c37a82a30eda07c450b81ad054a075a02dc0ad0c6e10cc01482830a2a035c014805b0a2a0a0c2cb87ef072a0db435b83e9093a023410b40ad819a001c056801f013a27bc014828301ad008659182370552095c109821503c20082066c02909e902b6014805b019e0a0c236810b075614842cb853912dd016e2788029000e02b40668637011227bc14180d700b503f637586b7026605d206bc431116d016e141878b0e021efc3f6805b0fdd02260f8808903d9033e3ae8782819b02b406b809d000e171c27e40ad8052001c2cb81490c6e0a0c06688b706c614fc21881470db21fb202dc597072a1adc1cb846902ea0c242ad8359023d00a614080290c6e016c0038353019e02b42d4813b0f221e0c4bb86cb0da21ab4307849d011a0da2067c0290c6e001c1a9805b015a00e4479842f0f221e0c1c3831680b700a402d8637000e033c07e834304c503f61a980cd019e0a0407e813b88521e1a07ec4dd116d033e01c80ce80b707c40f68a1702b20ac402d80111775033e47985a906a6033406780fd070610ca067c8f3085e0c5a01cc43d08aa17fc2e28209027600e434482e3019e00540528411041a11ac1c640e185421bda014c14b01c2001c06b86a51646095c15482370b6a00a42b985c70b5211dc13f85aa8297171c070800709f903860a481ed01c2095c06b414981ae007e2e382a9003d04e617b8148821f052c08741238a360faa04bc423012d043e1d7897281df00c41bf40dd8b66066a066c5210a46257a061c85d0b1a06bc1d6832d13b502b629082008113285c3198089133d02760f680e104ad023e07081e88043008447a408d8a7209a201ec749046223aa015c8450e2608c441b4029887213a2010c0310199001e2768029000e0bc4111802902ae001c178824f0b5e00a40ab84f7015a153401040238b1a030c4ed4007800e0af42e3802901ba048c00384f70a860ae415882b7054a14bc02585a103c602740d68967112e0c6c19581570046023c04084830a7617144ce8173119e0e9c20681b2804702b44bb86cb0da2196c307831f045e1d7a003c0ad051e03740158229005214bc0118241021e085409180ad12ee1b2c36886810c1e0cfc16f8007007a16a432f808d07c62704124816310f5001e091802b01ba14bc056802900460cfc17282f505be25dc3658681048208842d085c5119e001c47983dd079a21a40778270804716840118752821f080c091402b8052037429781e3015a07a402885c702ae13dc4b381230a86043c2d480810b961b2c34088f3001200ac16f832e821f043c297804b0b42171409c802b05ca0b6c18d832b10d209e407280070516164c0da813f881a08b209cc5c50b1e10dc10d410f8372043c10784a3005503760148157015a13dc120828f0043027c2cb8977004230ba046ca450aa6132a01ec1ff1382144c284402989da00f41788123011a0ac415b85a1027e00a42978227005625f42c685870b1e1604252817311ea15c406e800f03de22a2014c0ad0246023415884f7054a00a409c413f815a00f41788123011a0ac401484f7054a027409cc3050dd616a423c403d811a0af401e8123011a00a404784f7090614ec2d4874305620a940568597039223cc21581f712d50276297847d03c502562c68587027100f6091808d005213dc3a182b1015a165c4bb86cb0d5a027429781e3035a124c18b81f9007a11c2046c029024604fc17884f709da02340df8094811b04fc1788205083a0232102c0ad027e0bc427684f70052171c4bb86cb02460c2c10a8205037e0d8416b430b89da048c101813f09ee0bc401480ad0b420c1429781e3005616342c38581095205ca182c597050602720dfc52f061600aa046c07f011a227c166413f827e02b4147413f89da048c05684f709260c5c09f8215037e080e11d86e312ce28042e28292827f02b4091802909ee080c29785a103d2078c4b382c504de01fc2ed8089027e26da101c9770d961ab43a1809f05ae0c5c3718305035a00f426a416d86620c8a04ec09f04c60e52014c123015a00a420e809d056e05b41788a11169a1a1427685830b1a16441ea80cf002206944f8409d80521074091816d05e213dc5a686850b0616342c8802b013a01c4036838d040627c204ec09d02d90c6619184670011072621781fe82db02b41478029824602b42d0802905e2115421e811114222d3434284ed0b0616342c883d502da033c008839282db00a417886850b1a00ac27b812302da01c4036838d040620d20b6c029013b0bc4342858d011a0c8a014c029057a02740568029045208540b68493062e06fe0b181f882db048c2768238813b00a410a8123015a0274158826309ee027c1c088b6813b00a409180ad09ee027c202823b0dc606fc31d801504de04fc13b402982461684014809d0a5e) (ReplayFast.packedGroup 6 0x1ae2df84a90c66356c15e806b00da09cc13784ef05b103862208b3a81af28bc25481c10c662cec19c84ad031a17e42df859f09e6260422080ab054a0ae465a8103016a010c37987790eea1dcc205876c819f0ae4072826e815716fc06781a507f202aa067c015047a0f2a038c5f9058a02ac0388d2a819b01c406682bd015503360aa8d2a8053166401487bf11161eea064c4a9034903164f681570ec21caa061c23f10fd02d64d884ab0331018e11d82b100c62382059c6e90be502ae41785768153150c25040a582ae00e2005caf50015026e29d896e80772f9c15d402d8a4a092c0cb4001800212b4016803b0a22148c04c82331686055c0e78c110ea20bb4042403b805a17fc00084ad013608cc5a1863700ba05dc0588991007610742e48157039e304405288a9121a160c13780d9054a0adc15c82df076e12d418a869b08c6184a052c6370142063c0b58415046617141e889a707ee027603a83c880770004256809b046600b401d84ad000200b404d86370142063c0b589910bfe01745a18233087a087c4d3890d04de0a9415b82b9076e24fc18a403b82ae073a016c515005a10c43f0402d813618dc25680010142279c3718177168602dc2d489770d961a7434084b10ade00b404783df0ee60e243d5402d800200ec04e85d700590276256826081370a043c4409985021db2047c5d70b6d01ee50c80a511510196291835c805b02344a4400587b202d2000c001000a18dc0c1817d00f6055c03281570c6e05f40c1856b005901ee0028637000205f40c185c7095a00bc0ab80658ad6170c5a182330b4a159c2ac8a1904e6134c2668ce1015100be2ff863702fa060c5a185a509fa07ec2958229142e0f1c01789dd0ad6054c4f282b1056e27545f9809903c900be1198459018203e4454400d80f223ec46e4005800212b4002800d142e054c0ac82b700f20eec2a08886801b00042ff8473001a0a3c06b400d8a3616a42ff8157093a140434e89d113ee05dc16f809d003d00162e385ff09fa14ac1148a17078e15a41528535112a0e945a885fb051d0006000852b000a16941198b43164605f40068229142e13c4013802d0252049c5c78608805b17141198b2302fa2d0c00b856701362d5413a4027886a0f441198b23006e1694080857d025e0c341f282c9008213aa006c001142e0adc15c82a50772221c29a85af16a1001600084ad142e0adc15c82a50b52003401388f3051e0e0c4bb8b510da614d425e888707520ed4002402785720adc2fe82290a560f442e2861d086a0ee4333856904d6099c0ea84130636093c28285d9003d003650b82a50b5e0fcc373400586521efa000c4ad0b8e13f4002802f168618dc0c1817d00ca169418880ed005a000408f80c1001a0b240a6812e800314c431b817d03062d0c07682330b4a0c442e18559002e159c2fa809b004e28642318547065a0ce419984cd04ca00042ef8370805b18dc0be8183168603b403282330b4a05dc18883f10b8612fc12c85a900f6030427180e7058e223c2ee82a7005a06c40e583070cde2dcc0ce8143011e107440b408f81da0b24097815f019101ee31b817d03062d0c07682330622156400b85670bea026c0138463054a0332032c3110b8610d41e8816f018a10641f2814d00821b1419d402f805e0a3c23989770da202ac147807a805f00bc2e384ad09fa001430e801f049e0cc422e8815049e0b8c17985c3086a0f4430e85a3075a223403a85dd00ca023a017c5c7000a12b40bb85a9005e0a3c40b402f81c227ec27e83110b86187421a83d102de1064072802f0bb200dc127819106560b440cf84751812030a017c505102a0bcc2ef8869023900160028637005e11ca055c531029d01ee4bb86cb0d021a7447984730b520e0c28d82410166051c3c1402f8b5e0fcc4bb86c915ea0aca002c4ad0b8e13f42e180050b4a08cc5a1802f0102111403d80c11152133402e821f0b260f3414480b70b8e02044bb86d3097a1b2c340824107be04ca03dc2330b4a170c2b38559143202ac266805d043e164a017c005168605f411985c70b4a12b427e85c30e8e031445481a109a615e4266805d08de00bc298845b05da0e7417383750666094411581d906f601ec2a78be3038500be0c1817d16861d1c1ce857d15e60df2002c177095a171c27e85c313f616a42d789770d961a74340802f088a23cc462817b01660e84067845f00ae06ac0968145000902ce47984ad13de09043df89e1096215bc1ef82490f0500be25685c709fa170c07089fb028200bc2ec8037073e17840c8402f85da116c29885af005e0aac192833307e616342c880b306f601540b241418b4612b42e384fd0b8616bc4bb86cb0d3a03844fd817713de12c424c8141073e01741f9846f04561b9c2c982a5136201a20a0c4ad0b8e13f42e185af13de16a42cc828307e61b9c152838b0281051e12388b6819f0f0c1438531095a124406741418b961b3435e81f706c504ee25684b3096a126c28d85b882671f2c3e887c7068a1ee2026c3c10099045e3588116823f0cb419989c881f315fc33240e180321a3206bc9770d922bd42d486c3066a058a067c5a912ee197c368814f03f1033620e86e6815b0ef417683150d0a0abc4f98c1106e502762ff8afb0d0902363f0844d0dfd022650b84f1028212a431983b90a96)))) (q (q (ReplayFast.packedGroup 6 0x540008b3d06ad00c60368638802b0014001800100620d5c00080ab09f62cec20e811f07361fac3ec87cd13de00544454031800203841ab40118a5e23d2005c96711320a42003c52f0cd612e402a400580d213dc03484ed0062001400585c5000601a429785a109f2013c00884a502fe08f4003857102da11840b089670a860944121404f800601a42978005001601bc06785c5037612a46ad81c5010d00360b084730a76100a002c00b006201a400182ef09da023404980990b42034c00283d70b9a0c341a08071009e003416480c3025d003629782ef09da023419980a30019013e02780c9019e056a002c86900360a2c0898004813316842c6858709460262049c18701260ac405640c381ca11d2006c0930a5e02940678063003619ac17480c311de101c189826f001a0b4c38e40c386820034078871c817f0b4c05a40138f8a1ff428e8012816b0af4043406f92ce06940378221078902a629380a8815b02342978318814b07ec23340938a5e00440c3805580aa23d2018c00300d2002c27683d10b4210d40f782f1169a01c4046803101260262018c08d0a5e061c01888f481331714434843f0035023629784a502fe0c8a035c2f10d2e0b3421689af0431002e035808900d213b4005408982161fc2005c06b0015021e26883c4801702340e88085010e120435e869102c2002a043c5a90b661f7a042c3f30a4d01ae27c806980021f8a031c5c5018501661d5806a808b253c49a876b12b2255c11886cf05f5000e03181570002000c1a984f70006011404c84730a3e00041a9806300e2098c02c80d700bf16a432f841d0b2e0e54375853b0136291c51185750752118c15282150745016614084dc808b018c22b800100060d4c2d0852d01fe098c04c84730a3e011414781a3116d01162ff80ac8007018c0ab800280271e4c38380bf0fa5000e066806300d2029406982070efa02d4009805f00061c1c02287c48027115c2968439077a036c17780850d1e016423580130695001611f800480d302d40668063018a01a427b81250fbe0224383406980c6054c05a85ff00d20adc1788a11087a0edc3428607062a021c19d406982a60bc4508868503fa01a2066c33700c502d60318001066e1fda031c0cd01d202d422480e700c6000427b8352816b02d4479806281d3042c03140e7819a02d40318099051e11cc28f88b7053e1e2205ac0630c3a02d408881ef000e177c22e8093006e0fb42b040cd80c600041a980cd09ee11ca066c5af12ee1b2457a86d10c1e16a4085809900020d4c28f80cd0cbe035c0ba847b148d033604c85af12ee1b2457a810b00020d4c14f80cd01af13b420140cd85f61e1a031c0630fd1031e2c480c70a3e09b449984250d79031e2c485970cbe0e542af893301fa24c2029c16100a6112449188331216248446681f316da03da029c161024a0e541b386eb07de1ba402981f301ea24e441c80f711a100ce0198058816b00041a9406b88ca11fc3678a46804712dc011406389e613ec27c80e100c601ac59d80010a3212bc21d80cd000202ac2fc82c5054a100405a406b89f201aa048c0d30212267429c809080d72cec0008441087601ac15280c680d717e403582c4818f1e3438187eb0fb2102c3e640b58b2a0ff2055c59b0b3a21c204ec5a50466164c05082111685025e2e282330c6e17fc0fd80cf04ea09c40ab8567056e11544d6838c8113025c3e9402f805e073a03dc5c300f501d62fe84f103f5009e2e28b4304661694138802700ea14ac09381291726182203ac0cf0466171413882b7077209d431b805d168602840c7841502d601d432083490112049c1e44089846616940e68409081e0cea03ac3b90bfa14a4581812708be0ddc1af832d00e9009e11985c504ea09c431b805d168602842b3843507a21874013808902d2018400c809c812b020404a829d0ece1d5c00a875a812b020446d88cd002a2342038c2b1073208e200ac4490b6611940384001802a00043f4407984760e8437182b10b86259c14940158b7e048400a4035846600d45a1802902fa18da039c073168500b635f87e0802b00b400a8b3b08820ccc19683c313920902016c015005a2d0c31b817d00e708cc2df85f9130213cc0144071879e120436e869501e61ad2016c0e1002a00b43c584fb005a2cec20e85f9130213cc3c887870f0a1e3c1e784650a7601c4079825a805b2cec20e85f91302018c27984fb00e61f5c3f787cb0fda1ebc1e7851b09360a6401640738bf2260403184f309f601e405e8071967610742fc898109e613ec256807113de15943ed821d0f7501c64c08071083a047c03984a9054a02aa03cc5990fa21eac3e787c70a360a6414a40638ba2018a039c831052d01c62d885b30fb501b6237822a806b08cc01a804304aa02c4033c8a916aa2d4c139807301d100d611986371686031c06080351151010e08380298052226451c88a8805309cc138806703f900562fc85bf095a00541198637016226444c088a8802b13ec59d843b00da05540708151145e033403882b7032601e459d84f3064a0ccc19c84ad145e05440c6841d0b7e167c1f38365023602d404a80150236150c256851908de0e9c01486b30a660dac09e80b70086125c3bc87750aca1dca00ac5bf0b3e00540d281ea8053111c22f8028819b0544066406d81ae) (q (ReplayFast.packedGroup 6 0x113c010401b8a26140200ac2bb0d3a1adc34d8af50a3614ec511803f148e0ab42a940138efe1dbc0bc87a08023288c19a8552801f1bf405c8784801b16fc59e84f301c200d2005c25f1351002601d8a46800f107c23284490daa07ca002c5f7069d000e150805a8003000427680688003000c0008005000e18dc11985c5002617440de85db16860fc412c81fb0c0e018c1388143036213dc582899d058e0c340e5838f06062f2450640078006001400086370142060404c8134800b001400080030c6e01d404b8026800b000459e84fc8003001427680050b86000c1198b430b4a001c08284f30e8e003c31b805d016e00040ab84450802087c2c983cd12861c943e64007800a13b40018b43016e00142798001001a000c31b8233000a2d0c03d819f00ba02842e18001094e15ac04e846f05f208aa002c00b000e000c002863704662d0c06080670b7e169c2bf80b70e8e000427b80110f9a003c0ab839b0011004622f80248017000c002863704662d0c0608067000e16fc2d385810afe160c05b80370e8e003c03484e700260604005801102ae090404f85cb0da2183c36586810cbe0c7c14d85ac802303044c985cb0d922bd436586ad0d0202dc22f852d06a20134222804105d60c8416e833d009209340478a1310d6249a003c00500061d1c31b82331686030403385bf001e02dc00080070bfa13dc0fd815104ee0a940ab82ca801f055c0404007800600143a38b430c6e08cc06080670afe16fc003800f02ae239c00f400f86a21114040846f0151001e31b82331686030403385bf016e1d1c0008157000d001600284f70052000c0088023001e005400285a90302004c005809f08ee006c21085550a0e0204388829b00bd00a6011800f00060054002818903020044009856b001616a42dd82830035008e00887e8801708cc158800b0525007e3e287fd0ff61f7c02c87f0801f003c0018015000a004400f80230a5a062400982330086029c2bf84f70b520d3447080810786006a011c01f000a003c0018015002206241198043014e15fc27b852d00260d344708445010202542a1816114a6014c3f8401f800a0bbc2968003002a06240c080130272116c199803306f5006e2e586cd0b2e13041268362802b18dc0014013830a18da008c4f90009003e5a18002801b1f6438187f70f9a11444ae4007929e255c20b893512b2089433f4005800608cc0028337000e00ba004c5cb03be1842003c0030c6e00142ff81fb04662d0c1fd810f04ea15fc15b82b9076e06cc15882a5066e028400084550ad610f418a867d02fa05c423185110a06142c5f587f6800b000c5a182330c6e00140be80290b4e00040398007142e0a9417c80b30dda1b344a180470b95001e0018637000a05f403984fc800b18dc05082330002073c05889e701c2019c37185830afe169c2818005056a1d444a180470cbd0016281845b02e2009420e804512ee1b4c25e802b09ae174c06385368007000c0028001066e0d5c2d0852f001e10e40ab8071007217fc27684f7001a02340528063000e0c8c0c3805d0036008c1eb830d0bbe04bc242833a800f018c04681570a5e17142c78009000e0a9c05a400d8002001419b835709ee13b400781570072034c001852f038e12ec17a833105de0cac00f8571040e259c006854314da2b1c55e81311575003e0028157000a000419b8357000614bc00a80790bfe13b4009808d014a00c419180110b1e16040074031800600142ff8001066e0d5c276852f0b420054009808d014a13dc02e802308ae02fc000833706ae1684297801509da13dc2ff8013011a029402e802308ae177c02580d3058a076c0a9825d0a860cec00689a100620a3c3e2820706a900c656580fb15010046046852f0b420c8c05680310022161c15f84570115004e27b84bb05de007c00987df08461f4a025c33700020d5c27684f70a5e00542d085ff06720cb404680a5091e008e2ff84c901f2162c0488270802b115421e806a802712ec00f88110025003e00788a8800b000c00280150046013c02584ed00a2015425c8187011a13dc0448057019e018c00d83d70b9a0cf40368545025d01b620e800d00da1f140c587fc80db11cc36b840280af000c00280150046013c02584ed00a2015425c8187011a13dc2d081a510aa0174006807704a20d1c42185cd003501560c3808d049e14bc2d0805708be047c338864307660c840a882c90b8223ec071899501aa06dc08b812c80a302b415880508097005427b84ed0006013c01185c50a5e168400284b709760bd418d833105de0b94195804b10d2015400682db0a8609442c9806d12ce06d4067813f036501b60018015097614bc0f182c3002a12ec001852f000a079c02784f709da0034198854304a204aa02ac52f08ce018c4c94051811a14bc191801100a20262024ca450761008e00a84ed004500c6046852f05a6078a011c00300f20054011804900ba0cc404680108047000c0028015009e14bc2d08023088a020410f80310c1204a40364031888a020410f852f0b4200c416186e500a900c6222815100fe00c4077806d8102111402ac08508de29fc07d8ac8806301540f24023800a0544001804f002a14bc22e802305e20bf40468085051a00c409381fd05820b0c142826e80ab259c137814503fa04b2027c4f9002b) (ReplayFast.packedGroup 5 0x183c057803c8013001c09b8177000a17e43f3812309f22cec3d040078f1213ec3f3827b167613e43d085f9000a001c29d82df0a360aec34d869d15ea1adc008400784f617e43548b3b0f36004c59d85f90b9e160c001800504f613e42ce800700120a8412381230e66055c4da88bf0dbe22aa004c0050a7617e42e785a70012111c00540078a76160c28d851d114205c404188ab000e22fa004c0050a7617e42e785a70afe160c59d82cd070a1acc288800b0012055c26f4013967617e4002827b09f2091400981230f41002e4b583951255002622382cd0059001600284f3167609ec3d1400589e60014004813709f205dc005891913a2002c27980050bf213ec48f85cf0b4e0052005c009026e05dc2fc84f909f6173c2c28253167613cc00d81570b4e160c06c8455003e154406589a305be08d40b3841b00c2118c3f387f302761a6c57a81a70be60a94162865d042a136c1b78b1b0016228c2298734801707d4005835b118d007e2fc86a91676145a00dc4f30f1e00142fc85cf0b0613cc00d81710f9d006e27987c309e61fb42798b3b0f46006c2fc84fb09e62cec0d386a901d61f9c1d5844b08ca11bc4a082a500490016002801b8bf21aa427987da800b0f6c00184f3079e002409b84fb09f205dc007801b12a2255400285b9003e240200dc4f3003613e43f9401f85c219d400f401b8bf204dc0bb85cf13a2169c2fc80158d3a006a002c5f909f2173c2c2857f02ae00140e7400f822a1a043498449083e28ca004c4f31101000e2fc85cf0b0a02dc129800309e61e3c13d80288007003c01585f90d521f1c2fc84f909f6003c01485cf0b0a02dc12985a70b061aa40868195064e158c187844705be00243ee8015125a000c475400990f621e41678008801f00ac2fc85cf0b0a02dc12980310232003c05b85f90b9e160c18782df0ac6065427d87e70fc214ec23282fb00121bbc27c860f015e1f02018c031005617e42e78585016e094c2d385830d521bf40ca83270ac6111c38086f50df6000c0104031805600a42fc85cf0b0a02dc1298583021a09ec3c2402f835227f4162402b805602f40ab85f90b9e161405b825301761bd2015c5f90d5200ac05e85cf0b0a02dc1298786802b019400a402b80420f6c01685f90b9e161405b8253017a1e2c20f84650daa0bea014c029017a00ac59d8798805713cc59d88b90bf2173c2c180b71676158c0ca830f021a00a427d85a70d521e7c16f83791176000c44e8465001213e445040038a76167428e83ab0136000c5984029967617e42e78585016e094c3bf40278a76001a012c42701b9008e22a83d30639008627d87e6803f))) (q (q (ReplayFast.packedGroup 3 0xea42ae833b0602127c26340118bf21aa459d80eb02ae04dc27981a70b9e15fc2cf82c501a2261c0ac81dd07ea121c4a0400f8bf21aa4002800709e62cec0d384f9026e05dc3f381230012000c3ec805d01d614ec2e7858504a6160c065845501b2304420d831b046a118c52386ef0c1e154c10a82c50a92037c03e8a708017006401180168007001c09b8177000a17e43f3812309f21aa43ec8007026e05dc00285f90fce048c29d84f90b9e169c2c28b3b000607cc2f882a511b20b140e982908007001c09b8177000a17e43f3812309f2173c00185830d52002c3f5800f0f99002e29d817109fe1fac37884bd0dde) (ReplayFast.packedGroup 2 0xc220878509e61e3c013800504f609fc3f4878b000f110c001400580021e72001c4fb0bf2001c27c85cf0b0a160c0018157000a073c0b8800e800b13cc2a185f90d52001400384f9026e05dc3f381230012000c3ec85cf0b0a094c0ab800b00ba14ec2d3857f003a0d3c17f89ef00220a942f8815d0dda)) (q (ReplayFast.packedGroup 1 0x17e4017800308821074237800500161f2426780df12820a941ff40018fd20004403400b90621f82004c00504fe1fa4010800504f609fc3f48b3d0f0e) (ReplayFast.packedGroup 0 0x8b3d000613e400040038002001c0048001001a13cc07587d50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24529 : (runProg 6 (evenMask 217) (s24529,get4 s24529 0) p24529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h45 h63 h64 h76 h80 h84 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4157 u20 20) u45 45) u84 84) u109 109)
  have u67 := (R (R (R (R Z4158 u20 20) u45 45) u84 84) u109 109)
  have u5 := (R (R (R (R Z4159 u20 20) u45 45) u84 84) u109 109)
  have u69 := (R (R (R (R Z4160 u20 20) u45 45) u84 84) u109 109)
  have u12 := (R (R (R (R (R Z4760 u20 20) u45 45) u76 76) u84 84) u109 109)
  have u53 := (R (R (R (R (R Z5168 u20 20) u45 45) u84 84) u109 109) u117 117)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24529 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5194,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1158 71),Z6416,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2219,Z3318⟩,⟨⟨(R u7 Z340 7),(R (R Z5392 u45 45) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6880,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,(R (R Z2477 u16 16) u64 64),Z3708⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5744,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,Z1765,(R u53 Z2729 53),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z899,Z6012,Z899,Z899⟩,(R u7 Z1984 7),(R u121 Z2955 121),(R (R Z5074 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5230,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1210 96),Z6500,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2245,Z3380⟩,⟨⟨(R u1 Z404 1),Z5458,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1519 62),Z6904,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u121 Z2535 121),Z3780⟩,⟨⟨(R u80 Z679 80),Z5781,(R u80 Z679 80),(R u80 Z679 80)⟩,(R u116 (R u100 Z1850 100) 116),(R u62 Z2789 62),(R (R Z4944 u45 45) u109 109)⟩,⟨⟨Z961,Z6084,Z961,Z961⟩,(R u71 Z2021 71),(R u126 (R u121 Z2996 121) 126),(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5289 u45 45) u109 109),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1279 121),Z6632,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u100 Z2282 100),Z3449⟩,⟨⟨Z472,Z5492,Z472,Z472⟩,⟨(R u96 (R u80 Z1642 80) 96),Z7146,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,Z2629,Z3833⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5825 u45 45) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1898,Z2857,Z4977⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6180,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u100 Z2069 100),(R u121 Z3058 121),(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5333,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1349 28),Z6723,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2396 u109 109),Z3611⟩,⟨⟨(R Z519 u3 3),Z5710,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1729,Z7266,Z1729,Z1729⟩,Z2657,Z3877⟩,⟨⟨(R u1 Z817 1),Z5910,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1952,(R u116 Z2917 116),(R (R Z5034 u45 45) u109 109)⟩,⟨⟨(R Z1123 u94 94),Z6264,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2161,(R u126 Z3201 126),(R (R (R (R Z5165 u20 20) u45 45) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5201,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),Z6436,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2225,Z3322⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5398,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1461,Z6888,Z1461,Z1461⟩,(R u80 Z2487 80),Z3719⟩,⟨⟨(R (R Z623 u5 5) u45 45),Z5758,(R (R Z623 u5 5) u45 45),(R (R Z623 u5 5) u45 45)⟩,(R (R Z1790 u3 3) u36 36),(R (R u53 Z2740 53) u61 61),Z4921⟩,⟨⟨Z910,Z6029,Z910,Z910⟩,(R u7 Z1992 7),(R u121 Z2959 121),(R (R (R (R Z5080 u20 20) u45 45) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5262,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1223 96),Z6520,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u12 Z2252 12),Z3386⟩,⟨⟨(R u65 Z421 65),(R (R Z5465 u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1568 63),Z6911,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u121 Z2548 121),Z3789⟩,⟨⟨(R u80 Z691 80),(R (R Z5793 u45 45) u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,(R u116 (R u100 Z1854 100) 116),(R u126 Z2812 126),Z4949⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6108,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2030,(R u63 (R u57 Z3019 57) 63),(R (R Z5104 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5300,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u28 Z1300 28),Z6656,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u62 Z2360 62),Z3501⟩,⟨⟨Z484,Z5542,Z484,Z484⟩,⟨(R u1 Z1663 1),Z7167,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2635 u52 52),Z3858⟩,⟨⟨(R u71 Z746 71),(R (R Z5835 u45 45) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z2876 u127 127),Z5006⟩,⟨⟨Z1077,Z6200,Z1077,Z1077⟩,(R u100 Z2074 100),(R u28 Z3081 28),(R (R (R (R Z5149 u20 20) u45 45) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5367,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1381,Z6744,Z1381,Z1381⟩,(R Z2423 u45 45),Z3644⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5717 u45 45) u109 109),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1744,Z7287,Z1744,Z1744⟩,(R u116 Z2693 116),Z3881⟩,⟨⟨(R u65 Z845 65),Z5950,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1959,Z2928,Z5044⟩,⟨⟨(R Z1128 u94 94),Z6280,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2185,(R u126 (R Z3210 u94 94) 126),(R (R (R (R Z5170 u20 20) u45 45) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),Z6460,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2233,Z3337⟩,⟨⟨(R u71 Z366 71),Z5406,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1495 u94 94),Z6893,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u80 Z2495 80),Z3758⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5766 u45 45) u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R u100 Z1799 100),Z2772,(R (R Z4929 u45 45) u109 109)⟩,⟨⟨(R Z914 u84 84),Z6040,(R Z914 u84 84),(R Z914 u84 84)⟩,(R u7 Z1997 7),(R u121 Z2963 121),(R (R Z5085 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5269 u45 45) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),Z6576,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u12 Z2261 12),Z3425⟩,⟨⟨(R u65 Z428 65),Z5476,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1580 96),Z7050,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R Z2582 u52 52),Z3806⟩,⟨⟨(R u7 Z716 7),Z5802,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u116 (R u100 Z1860 100) 116),(R u126 Z2818 126),Z4956⟩,⟨⟨(R u53 Z1038 53),Z6128,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2055 u36 36),(R u63 (R u57 Z3029 57) 63),(R (R Z5109 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,Z5313,Z290,Z290⟩,⟨(R (R Z1336 u92 92) u94 94),Z6688,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u62 Z2367 62),Z3524⟩,⟨⟨(R Z488 u76 76),Z5557,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1692 65),Z7204,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2645 116),Z3862⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z5844,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,Z1926,(R (R Z2899 u52 52) u64 64),Z5014⟩,⟨⟨Z1088,Z6220,Z1088,Z1088⟩,(R u121 Z2112 121),(R u126 (R u121 Z3157 121) 126),(R (R Z5154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5376,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1389 u92 92),Z6763,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2449 u109 109),Z3651⟩,⟨⟨(R u12 Z548 12),(R (R Z5727 u45 45) u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u100 Z1752 100),Z7850,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u116 (R u100 Z2698 100) 116),Z3885⟩,⟨⟨(R u65 Z853 65),Z5968,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1971,(R u57 Z2946 57),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),Z6356,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2189,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5217,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u20 20),Z6476,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2239,Z3357⟩,⟨⟨(R u71 Z370 71),Z5426,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1507 62),Z6897,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2507,Z3763⟩,⟨⟨Z652,Z5774,Z652,Z652⟩,(R u100 Z1846 100),(R u62 (R u53 Z2781 53) 62),Z4935⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6060,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u71 Z2013 71),(R u62 (R u57 Z2970 57) 62),(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5283,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1271 121),Z6592,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2273 100),Z3443⟩,⟨⟨(R u12 Z452 12),(R (R Z5483 u45 45) u109 109),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u96 Z1585 96),Z7092,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u116 Z2590 116),Z3828⟩,⟨⟨(R u7 Z723 7),Z5814,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u116 (R u100 Z1864 100) 116),(R u63 (R u53 Z2827 53) 63),(R (R Z4971 u45 45) u109 109)⟩,⟨⟨Z1054,Z6152,Z1054,Z1054⟩,(R u100 Z2062 100),(R u57 Z3033 57),(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5324,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1341,Z6713,Z1341,Z1341⟩,(R u126 Z2390 126),Z3570⟩,⟨⟨(R Z492 u76 76),Z5566,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1703 65),Z7227,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,Z3873⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5860,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,Z1937,(R u116 Z2911 116),(R (R Z5021 u45 45) u109 109)⟩,⟨⟨Z1108,Z6244,Z1108,Z1108⟩,(R u121 Z2125 121),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5159 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5384,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1393,Z6857,Z1393,Z1393⟩,Z2454,Z3689⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5735,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,Z1756,(R u116 (R u100 Z2706 100) 116),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z882,Z5988,Z882,Z882⟩,Z1975,(R u121 Z2951 121),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),Z6392,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2200,(R u126 (R u96 Z3303 96) 126),(R (R Z5184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5197,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1161 71),Z6424,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2220,Z3319⟩,⟨⟨(R u7 Z341 7),(R (R Z5394 u45 45) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,Z6884,Z1447,Z1447⟩,(R (R Z2480 u16 16) u64 64),Z3710⟩,⟨⟨Z599,(R (R Z5753 u45 45) u109 109),Z599,Z599⟩,(R (R Z1787 u3 3) u36 36),(R u53 Z2732 53),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z907,Z6016,Z907,Z907⟩,(R u7 Z1986 7),(R u121 Z2956 121),(R (R Z5077 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5232,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1212,Z6508,Z1212,Z1212⟩,(R u12 Z2246 12),Z3382⟩,⟨⟨(R u1 Z405 1),Z5459,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1520 62),Z6905,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2541 121),Z3782⟩,⟨⟨(R u80 Z680 80),Z5786,(R u80 Z680 80),(R u80 Z680 80)⟩,(R u100 Z1851 100),(R u62 Z2790 62),Z4945⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6092,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u71 Z2022 71),(R u126 (R u121 Z2997 121) 126),(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5290 u45 45) u109 109),Z247,Z247⟩,⟨(R u121 Z1280 121),Z6636,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u100 Z2285 100),Z3456⟩,⟨⟨Z473,Z5501,Z473,Z473⟩,⟨(R u96 (R u80 Z1652 80) 96),Z7147,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,Z2632,Z3835⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5826 u45 45) u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R (R Z1919 u69 69) u109 109),(R (R Z2872 u117 117) u127 127),Z5002⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6184,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2070,(R u121 Z3059 121),(R (R Z5143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5334,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,Z6725,Z1358,Z1358⟩,Z2401,Z3613⟩,⟨⟨Z535,Z5711,Z535,Z535⟩,⟨(R u100 Z1740 100),Z7267,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2658,Z3878⟩,⟨⟨(R u1 Z823 1),Z5918,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1954,(R u116 Z2921 116),Z5036⟩,⟨⟨(R Z1124 u94 94),Z6268,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2162,(R u126 Z3202 126),(R (R (R (R Z5166 u20 20) u45 45) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5202,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),Z6440,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2226,Z3326⟩,⟨⟨(R u71 Z363 71),Z5401,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1464,Z6889,Z1464,Z1464⟩,Z2488,Z3722⟩,⟨⟨(R (R Z625 u5 5) u45 45),Z5759,(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,(R Z1791 u3 3),(R (R u53 Z2741 53) u61 61),Z4922⟩,⟨⟨(R Z911 u84 84),Z6030,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u7 Z1993 7),(R u121 Z2960 121),(R (R Z5081 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5265,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1224,Z6524,Z1224,Z1224⟩,Z2254,Z3388⟩,⟨⟨(R u65 Z422 65),Z5467,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1569 63),Z6912,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R Z2556 u117 117),Z3801⟩,⟨⟨(R u80 Z693 80),(R (R Z5794 u45 45) u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,(R u116 (R u100 Z1856 100) 116),(R u126 Z2813 126),Z4950⟩,⟨⟨(R Z969 u67 67),Z6116,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2044,(R u57 Z3020 57),(R (R Z5105 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,Z5301,Z287,Z287⟩,⟨(R u28 Z1302 28),Z6664,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u62 Z2362 62),Z3505⟩,⟨⟨Z485,Z5548,Z485,Z485⟩,⟨(R u1 Z1672 1),Z7169,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2642 116),Z3859⟩,⟨⟨(R u71 Z748 71),Z5838,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R Z2877 u117 117) u127 127),Z5009⟩,⟨⟨Z1078,Z6208,Z1078,Z1078⟩,(R u100 Z2075 100),(R (R Z3092 u52 52) u64 64),(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5368,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1384,Z6745,Z1384,Z1384⟩,Z2432,Z3645⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5719,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1746,Z7289,Z1746,Z1746⟩,(R u116 Z2694 116),Z3882⟩,⟨⟨(R u65 Z847 65),Z5956,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1960,(R u57 Z2939 57),Z5045⟩,⟨⟨Z1129,Z6284,Z1129,Z1129⟩,Z2186,(R u63 Z3230 63),(R (R Z5172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5208,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),Z6464,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2236,Z3341⟩,⟨⟨(R u71 Z367 71),Z5409,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1496 u94 94),Z6894,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u80 Z2498 80),Z3759⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5769,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1802,(R u62 (R u53 Z2774 53) 62),Z4931⟩,⟨⟨(R Z916 u84 84),Z6048,(R Z916 u84 84),(R Z916 u84 84)⟩,(R u71 Z2007 71),(R u121 Z2964 121),(R (R Z5086 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5275,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1265 121),Z6580,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2269,Z3427⟩,⟨⟨(R u65 Z431 65),Z5479,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1581 96),Z7052,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2584 u52 52),Z3823⟩,⟨⟨(R u7 Z719 7),Z5804,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u116 (R u100 Z1861 100) 116),(R Z2821 u117 117),Z4960⟩,⟨⟨(R Z1044 u5 5),Z6136,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u100 Z2057 100),(R u63 (R u57 Z3030 57) 63),(R (R Z5110 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5318,Z291,Z291⟩,⟨(R (R Z1337 u92 92) u94 94),Z6697,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u62 Z2368 62),Z3545⟩,⟨⟨(R Z489 u76 76),(R (R Z5559 u45 45) u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u65 Z1694 65),Z7223,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2646 116),Z3863⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5845,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,Z1928,(R (R Z2900 u52 52) u64 64),Z5015⟩,⟨⟨Z1103,Z6224,Z1103,Z1103⟩,(R u121 Z2117 121),(R u62 Z3191 62),(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5379,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1390 u92 92),Z6794,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2450 u109 109) u127 127),Z3663⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5729 u45 45) u109 109),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R u100 Z1753 100),(R u116 (R u100 Z2700 100) 116),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5976,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1972,(R (R u57 Z2948 57) u61 61),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),Z6360,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2194,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5178 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5224,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1206 u32 32),Z6480,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2241,Z3359⟩,⟨⟨Z387,Z5454,Z387,Z387⟩,⟨(R u62 Z1509 62),Z6898,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2509 57),Z3775⟩,⟨⟨Z657,Z5776,Z657,Z657⟩,(R u116 (R u100 Z1847 100) 116),(R u62 Z2783 62),Z4938⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6068,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u71 Z2016 71),(R u62 (R u57 Z2971 57) 62),(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5285 u45 45) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),Z6600,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u100 Z2276 100),Z3445⟩,⟨⟨(R u12 Z453 12),(R (R Z5485 u45 45) u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1605 u127 127),Z7094,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 Z2602 116),Z3829⟩,⟨⟨(R u7 Z725 7),(R (R Z5817 u45 45) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1866 100),(R u63 Z2830 63),Z4972⟩,⟨⟨Z1060,Z6160,Z1060,Z1060⟩,Z2064,(R u57 Z3034 57),(R (R Z5139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5329,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z1344 28),Z6717,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u126 Z2391 126),Z3591⟩,⟨⟨Z493,Z5570,Z493,Z493⟩,⟨(R u65 Z1704 65),Z7261,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2652,Z3874⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5866,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,Z1939,Z2912,Z5027⟩,⟨⟨Z1114,Z6248,Z1114,Z1114⟩,Z2136,(R u126 Z3195 126),(R (R Z5160 u20 20) u84 84)⟩⟩,⟨⟨⟨Z334,Z5387,Z334,Z334⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6858,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,Z2456,Z3691⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5736,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,Z1757,(R u116 (R u100 Z2709 100) 116),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z5996,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1976,(R u121 Z2952 121),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),Z6400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2206,(R u126 Z3304 126),(R (R Z5185 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5198,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1163 71),Z6428,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2222,Z3320⟩,⟨⟨(R u7 Z344 7),(R (R Z5395 u45 45) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1455,Z6885,Z1455,Z1455⟩,Z2482,Z3713⟩,⟨⟨(R Z620 u5 5),Z5754,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1788 u3 3) u36 36),(R u53 Z2735 53),(R (R Z4918 u20 20) u84 84)⟩,⟨⟨Z908,Z6020,Z908,Z908⟩,(R u7 Z1987 7),(R u121 Z2957 121),(R (R Z5078 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5233,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1217 96),Z6512,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2248,Z3384⟩,⟨⟨(R u65 Z415 65),Z5461,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6906,Z1553,Z1553⟩,(R u121 Z2542 121),Z3786⟩,⟨⟨Z683,(R (R Z5790 u45 45) u109 109),Z683,Z683⟩,(R u116 (R u100 Z1852 100) 116),(R u62 Z2792 62),Z4946⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6100,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u71 Z2023 71),(R u126 (R u121 Z2998 121) 126),(R (R Z5099 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,Z5292,Z267,Z267⟩,⟨Z1288,Z6644,Z1288,Z1288⟩,(R Z2291 u76 76),Z3495⟩,⟨⟨Z476,(R (R Z5534 u45 45) u109 109),Z476,Z476⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z7158,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,Z2633,Z3839⟩,⟨⟨(R u71 Z742 71),(R (R Z5829 u45 45) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1920 u69 69) u117 117),(R (R Z2873 u117 117) u127 127),(R (R Z5004 u45 45) u109 109)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6188,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2072,(R u121 Z3060 121),(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5335,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1378,Z6726,Z1378,Z1378⟩,(R u63 Z2407 63),Z3620⟩,⟨⟨Z538,Z5714,Z538,Z538⟩,⟨(R u100 Z1741 100),Z7274,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2659,Z3879⟩,⟨⟨(R u65 Z840 65),Z5926,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1955,(R u116 Z2922 116),Z5039⟩,⟨⟨(R Z1126 u94 94),Z6272,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2177,(R u126 Z3205 126),(R (R (R (R Z5167 u20 20) u45 45) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5203,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1171 71),Z6448,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2228,Z3328⟩,⟨⟨(R u71 Z364 71),Z5403,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1469 u61 61),Z6890,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u80 Z2489 80),Z3752⟩,⟨⟨Z628,(R (R Z5761 u45 45) u109 109),Z628,Z628⟩,(R u100 Z1793 100),(R (R u53 Z2743 53) u61 61),Z4923⟩,⟨⟨(R Z912 u84 84),Z6032,(R Z912 u84 84),(R Z912 u84 84)⟩,(R u7 Z1995 7),(R u121 Z2961 121),(R (R Z5082 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5266,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1231 u84 84),Z6532,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u12 Z2255 12),Z3390⟩,⟨⟨(R u65 Z424 65),Z5471,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1571 63),Z6913,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2560,Z3803⟩,⟨⟨(R Z703 u94 94),Z5796,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u116 (R u100 Z1858 100) 116),(R u126 Z2815 126),Z4952⟩,⟨⟨Z1023,Z6120,Z1023,Z1023⟩,(R Z2052 u36 36),(R u57 Z3021 57),(R (R (R (R Z5107 u20 20) u45 45) u84 84) u109 109)⟩⟩,⟨⟨⟨Z288,Z5305,Z288,Z288⟩,⟨Z1305,Z6672,Z1305,Z1305⟩,(R u62 Z2364 62),Z3506⟩,⟨⟨Z486,Z5549,Z486,Z486⟩,⟨(R u1 Z1674 1),Z7171,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 Z2643 116),Z3860⟩,⟨⟨(R u71 Z749 71),Z5840,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1924,Z2878,Z5010⟩,⟨⟨Z1079,Z6212,Z1079,Z1079⟩,Z2083,(R u116 Z3114 116),(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5370,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1387,Z6747,Z1387,Z1387⟩,Z2434,Z3647⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5722,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u100 Z1749 100),Z7601,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u116 (R u100 Z2695 100) 116),Z3883⟩,⟨⟨(R u65 Z849 65),Z5960,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1963,(R u57 Z2940 57),(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6292,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2187,(R u63 Z3231 63),(R (R Z5173 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,Z6468,Z1182,Z1182⟩,Z2237,Z3351⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5410,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1497 u94 94),Z6895,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u80 Z2500 80),Z3760⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5771,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R Z1817 u67 67),(R u62 (R u53 Z2777 53) 62),Z4932⟩,⟨⟨Z917,Z6052,Z917,Z917⟩,(R u71 Z2010 71),Z2965,(R (R Z5088 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5277 u45 45) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1268 121),Z6584,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2270 100),Z3430⟩,⟨⟨Z436,(R (R Z5481 u45 45) u109 109),Z436,Z436⟩,⟨(R u96 Z1582 96),Z7067,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2586 u52 52),Z3826⟩,⟨⟨(R u7 Z720 7),Z5805,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1862 100),Z2825,Z4961⟩,⟨⟨Z1050,Z6144,Z1050,Z1050⟩,Z2059,(R u63 (R u57 Z3031 57) 63),(R (R Z5112 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5319 u45 45) u109 109),Z292,Z292⟩,⟨(R Z1339 u94 94),Z6700,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2386 126),Z3547⟩,⟨⟨(R Z490 u76 76),(R (R Z5561 u45 45) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1695 65),Z7224,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2647 116),Z3866⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z5854,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,Z1931,(R (R Z2904 u52 52) u64 64),Z5018⟩,⟨⟨Z1105,Z6232,Z1105,Z1105⟩,(R u121 Z2119 121),(R u62 Z3192 62),(R (R (R (R Z5157 u20 20) u45 45) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5380,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1391 u92 92),Z6795,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2451 u109 109) u127 127),Z3670⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5730 u45 45) u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,(R u100 Z1754 100),(R u116 Z2703 116),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z5980,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1973,(R u121 Z2949 121),(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),Z6368,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2196,(R u126 Z3301 126),(R (R Z5180 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5228,Z35,Z35⟩,⟨(R (R Z1207 u20 20) u32 32),Z6484,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2242,Z3372⟩,⟨⟨(R u1 Z392 1),Z5455,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1510 62),Z6900,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u57 (R u53 Z2512 53) 57),Z3776⟩,⟨⟨Z661,Z5777,Z661,Z661⟩,(R u100 Z1848 100),(R u62 Z2786 62),Z4941⟩,⟨⟨(R Z943 u3 3),Z6076,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u71 Z2018 71),(R u62 (R u57 Z2972 57) 62),(R (R (R (R Z5094 u20 20) u45 45) u84 84) u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z5286 u45 45) u109 109),Z141,Z141⟩,⟨(R u121 Z1276 121),Z6604,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u100 Z2279 100),Z3446⟩,⟨⟨(R u12 Z456 12),(R (R Z5486 u45 45) u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z7106,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,Z2611,Z3830⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5820 u45 45) u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1871,(R u63 (R u53 Z2836 53) 63),Z4974⟩,⟨⟨(R Z1070 u69 69),Z6168,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u100 Z2067 100),(R u121 Z3047 121),(R (R (R (R Z5140 u20 20) u45 45) u84 84) u109 109)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5330,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z1346 28),Z6719,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2393 126),Z3609⟩,⟨⟨(R u12 Z499 12),Z5578,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1706,Z7262,Z1706,Z1706⟩,Z2655,Z3875⟩,⟨⟨Z811,Z5874,Z811,Z811⟩,Z1949,Z2914,(R (R Z5029 u45 45) u109 109)⟩,⟨⟨Z1115,Z6252,Z1115,Z1115⟩,Z2157,(R u126 Z3197 126),(R (R Z5162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5390 u45 45) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1398 28),Z6869,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2459,Z3696⟩,⟨⟨(R u12 Z561 12),Z5740,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1758,(R u116 (R Z2714 u84 84) 116),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z895,Z6004,Z895,Z895⟩,Z1977,(R u121 Z2953 121),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),Z6404,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2207,(R u126 (R u96 Z3305 96) 126),(R (R Z5190 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5200 u45 45) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1165 71),Z6432,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2224,Z3321⟩,⟨⟨(R u71 Z361 71),Z5397,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1458,Z6887,Z1458,Z1458⟩,(R u80 Z2484 80),Z3716⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z5756,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,(R (R Z1789 u3 3) u36 36),(R u53 Z2738 53),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z909,Z6028,Z909,Z909⟩,(R u7 Z1990 7),(R u121 Z2958 121),(R (R Z5079 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5260 u45 45) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1222 96),Z6516,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u12 Z2249 12),Z3385⟩,⟨⟨(R u65 Z418 65),Z5464,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1566 63),Z6909,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2547 121),Z3787⟩,⟨⟨(R u80 Z689 80),(R (R Z5791 u45 45) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u100 Z1853 100),(R u126 Z2809 126),Z4947⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6104,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2024,Z3018,(R (R Z5100 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5295,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u28 Z1299 28),Z6652,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2348,Z3498⟩,⟨⟨Z483,Z5537,Z483,Z483⟩,⟨Z1659,Z7166,Z1659,Z1659⟩,(R Z2634 u52 52),Z3854⟩,⟨⟨(R u71 Z745 71),(R (R Z5830 u45 45) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R Z2875 u117 117) u127 127),Z5005⟩,⟨⟨Z1076,Z6192,Z1076,Z1076⟩,(R u100 Z2073 100),Z3071,(R (R Z5148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5337,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1379,Z6731,Z1379,Z1379⟩,Z2408,Z3642⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5715,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1743,Z7278,Z1743,Z1743⟩,Z2665,Z3880⟩,⟨⟨(R u65 Z843 65),Z5934,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1957,(R u116 Z2923 116),Z5040⟩,⟨⟨(R Z1127 u94 94),Z6276,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2183,(R u126 Z3207 126),(R (R (R (R Z5169 u20 20) u45 45) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5205,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),Z6452,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2230,Z3335⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5405,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1484,Z6892,Z1484,Z1484⟩,(R u80 Z2493 80),Z3756⟩,⟨⟨Z631,(R (R Z5762 u45 45) u109 109),Z631,Z631⟩,(R u100 Z1797 100),(R (R u53 Z2744 53) u61 61),Z4927⟩,⟨⟨(R Z913 u84 84),Z6036,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1996 7),(R u121 Z2962 121),(R (R Z5083 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5268,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1242 57),Z6572,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u12 Z2258 12),Z3424⟩,⟨⟨(R u65 Z427 65),(R (R Z5473 u45 45) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1574 u32 32),Z7049,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2581 u52 52),Z3805⟩,⟨⟨Z705,Z5800,Z705,Z705⟩,(R u100 Z1859 100),(R u126 Z2816 126),Z4955⟩,⟨⟨(R u53 Z1032 53),Z6124,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2053 u36 36),(R u57 Z3022 57),(R (R Z5108 u20 20) u84 84)⟩⟩,⟨⟨⟨Z289,Z5310,Z289,Z289⟩,⟨Z1313,Z6680,Z1313,Z1313⟩,(R u62 Z2365 62),Z3519⟩,⟨⟨(R Z487 u76 76),(R (R Z5551 u45 45) u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u65 Z1689 65),Z7203,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2644 116),Z3861⟩,⟨⟨(R u71 Z751 71),Z5841,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1925,Z2888,(R (R Z5013 u45 45) u109 109)⟩,⟨⟨Z1082,Z6216,Z1082,Z1082⟩,(R u57 Z2086 57),(R Z3120 u92 92),(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5374 u45 45) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1388 u92 92),Z6760,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2448 u109 109) u127 127),Z3649⟩,⟨⟨(R Z545 u67 67),(R (R Z5725 u45 45) u109 109),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u100 Z1750 100),Z7602,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u116 Z2697 116),Z3884⟩,⟨⟨(R u65 Z851 65),Z5964,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1969,(R u57 Z2945 57),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z6352,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2188,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5175 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5214 u45 45) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6472,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2238,Z3353⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5423 u45 45) u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1498 u94 94),Z6896,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2501,Z3762⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5772,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R u100 Z1845 100),(R u62 (R u53 Z2780 53) 62),Z4934⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6056,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u71 Z2012 71),(R u62 (R u57 Z2966 57) 62),(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5279,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1270 121),Z6588,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2271,Z3441⟩,⟨⟨Z440,(R (R Z5482 u45 45) u109 109),Z440,Z440⟩,⟨(R u96 Z1584 96),Z7086,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u116 Z2589 116),Z3827⟩,⟨⟨(R u7 Z722 7),Z5809,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u116 (R u100 Z1863 100) 116),(R u53 Z2826 53),Z4964⟩,⟨⟨Z1051,Z6148,Z1051,Z1051⟩,(R u100 Z2061 100),(R u57 Z3032 57),(R (R Z5113 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,Z5321,Z293,Z293⟩,⟨(R (R Z1340 u92 92) u94 94),Z6708,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u126 Z2388 126),Z3550⟩,⟨⟨Z491,(R (R Z5563 u45 45) u109 109),Z491,Z491⟩,⟨(R u65 Z1698 65),Z7226,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2649 116),Z3868⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5855,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,Z1936,(R u116 Z2910 116),Z5019⟩,⟨⟨Z1106,Z6240,Z1106,Z1106⟩,(R u121 Z2123 121),(R u62 Z3193 62),(R (R Z5158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5382 u45 45) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1392 u92 92),Z6818,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2453 u109 109) u127 127),Z3677⟩,⟨⟨(R u12 Z555 12),Z5732,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1755,(R u116 (R u100 Z2704 100) 116),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z864,Z5984,Z864,Z864⟩,Z1974,(R u121 Z2950 121),(R (R (R (R Z5065 u20 20) u45 45) u84 84) u109 109)⟩,⟨⟨(R u7 Z1143 7),Z6380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2198,(R u126 Z3302 126),(R (R Z5181 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5229,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6492,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2243,Z3375⟩,⟨⟨(R u1 Z398 1),(R (R Z5456 u45 45) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1518 62),Z6903,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u57 (R u53 Z2518 53) 57),Z3778⟩,⟨⟨(R Z678 u16 16),Z5780,(R Z678 u16 16),(R Z678 u16 16)⟩,(R u100 Z1849 100),(R u62 Z2787 62),Z4942⟩,⟨⟨Z958,Z6080,Z958,Z958⟩,(R u71 Z2019 71),(R u126 (R u121 Z2992 121) 126),(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z5287 u45 45) u109 109),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u121 Z1277 121),Z6628,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2280,Z3447⟩,⟨⟨Z459,Z5488,Z459,Z459⟩,⟨(R u96 Z1641 96),Z7144,(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2613,Z3831⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5821 u45 45) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R (R Z1893 u5 5) u45 45),(R u63 (R u53 Z2839 53) 63),Z4976⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6172,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u100 Z2068 100),(R u121 Z3048 121),(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5332 u45 45) u109 109),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z1347 28),Z6720,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2394 126),Z3610⟩,⟨⟨(R u12 Z503 12),(R (R Z5709 u45 45) u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1712,Z7264,Z1712,Z1712⟩,Z2656,Z3876⟩,⟨⟨(R u1 Z814 1),Z5878,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1951,(R u116 Z2916 116),(R (R Z5033 u45 45) u109 109)⟩,⟨⟨Z1121,Z6260,Z1121,Z1121⟩,Z2159,(R u126 Z3198 126),(R (R Z5163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5391 u45 45) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6878,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R Z2475 u64 64),Z3707⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5741,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,Z1763,(R u53 Z2723 53),(R (R (R (R Z4913 u20 20) u45 45) u84 84) u109 109)⟩,⟨⟨Z897,Z6008,Z897,Z897⟩,(R u7 Z1981 7),(R u121 Z2954 121),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R u7 Z1149 7),Z6408,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2212,(R u126 (R u96 Z3306 96) 126),Z5193⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24529 ok24529)
