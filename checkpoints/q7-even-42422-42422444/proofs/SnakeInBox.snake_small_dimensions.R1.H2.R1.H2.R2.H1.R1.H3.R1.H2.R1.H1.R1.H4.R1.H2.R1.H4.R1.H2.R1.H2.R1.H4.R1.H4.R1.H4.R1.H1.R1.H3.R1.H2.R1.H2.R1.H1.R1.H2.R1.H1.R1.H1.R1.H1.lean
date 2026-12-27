import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223064075) (lf 7969885242734605287460) (lf 57349)) (node (lf 56628540153895) (lf 963886874261880872) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 126457528238156) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1103503967784779846) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960827576452) (lf 116553870163979) (lf 909835981346619448) (lf 109960827576452)) (node (lf 3288719403) (lf 1026915280557473836) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 136354743648356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 6494001586253917896712) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 8265060179407863906358) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907527) (lf 1130514567211335702) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326223) (lf 855760899175546892) (lf 3326223) (lf 3326223))) (node (node (lf 120956816408716) (lf 954857684640038952) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953567408) (lf 900825485704495168) (lf 12953567408) (lf 12953567408)) (node (lf 14832803997) (lf 1103500667102363686) (lf 14832803997) (lf 14832803997)) (node (lf 3227973) (lf 7969930271034297679894) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 112155286634507) (lf 909818389160460326) (lf 1204359)) (node (lf 22542605918217) (lf 1026943867054456872) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 1035944469642133588) (lf 14027399367) (lf 14027399367)) (node (lf 16644882632) (lf 5534653800828964536328) (lf 16644882632) (lf 16644882632))) (node (node (lf 81000833945388945089052676) (lf 954873081225707592) (lf 7969903274725300846660) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8265006135112823734324) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1103478674856214536) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 7969786148149640167432) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966516678788) (lf 864776894657396764) (lf 98966516678788) (lf 98966516678788)) (node (lf 35737953558581) (lf 12214550582) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1130522264061280282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277089) (lf 738672804677025814) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 98963563118632) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 9150593972437638709312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967029918) (lf 134701986021424) (lf 14967029918) (lf 14967029918)) (node (lf 3260753) (lf 882795691481792544) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630814725) (lf 327691) (lf 891806189405798442) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 917544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 126458199326806) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 6493929528659879837704) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385055) (lf 112157300195339) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 1008905280094470196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 1103512759717183496) (lf 1728595) (lf 1728595)) (node (lf 991345) (lf 8781532959386884407304) (lf 991345) (lf 991345))) (node (node (lf 2214780937) (lf 900805692213379100) (lf 2214780937) (lf 2214780937)) (node (lf 66524816023593) (lf 918839882200645690) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769429) (lf 138004682096672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244331) (lf 8781388851895389683734) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 475176) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 8265096218100487585864) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 134703328297016) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 972881979022753824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 100059450884103) (lf 7969849220534656024624) (lf 1122439)) (node (lf 1351106279510409228) (lf 8265006130714777223212) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 16643981402) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 891787497707929608) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 9329049690) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 100062672142390) (lf 12148170899) (lf 12148170899)) (node (lf 186922882998340) (lf 1103496267310956556) (lf 186922882998340) (lf 186922882998340)) (node (lf 3178761) (lf 7010438364923710062604) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 918820093004709916) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 117653784674362) (lf 106115691372703) (lf 106115691372703)) (node (lf 136903762026697) (lf 1103512761596231716) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473717) (lf 936831191234314262) (lf 3473717) (lf 3473717))) (node (node (lf 88255274414891845003001860) (lf 1008916274136809512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 126457259802696) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676963) (lf 1130522266477199422) (lf 15906676963) (lf 15906676963)) (node (lf 3285391) (lf 7674593222366639472676) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 918820090991050763) (lf 8781623046772594769956) (lf 286731)) (node (lf 88859811120682653817520134) (lf 116555749425192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 8265105231896812109908) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 1103496271471706186) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 9328869434) (lf 1071965570347876408) (lf 352267)) (node (lf 3154468903) (lf 126455380754476) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 917610) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 7453232278088559411208) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1728659) (lf 136348770959466) (lf 1728659) (lf 1728659)) (node (lf 93696104703966975552176150) (lf 918834387058524214) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 1130534358420930582) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522841) (lf 936825693676175372) (lf 3522841) (lf 3522841))) (node (node (lf 4228128799) (lf 94565113888808) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 112163071557696) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 1130534359494672422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227975) (lf 747682204297248794) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 117656804573224) (lf 1071947978161717286) (lf 1335435)) (node (lf 31339370061861) (lf 1117015860944044072) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399365) (lf 1117009263874408532) (lf 14027399365) (lf 14027399365)) (node (lf 1630363545429098538) (lf 6272523563778688778248) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479126669) (lf 963880280480464968) (lf 7969930297422576746566) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 9150449850652492824628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298487312) (lf 1130507969201946632) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 891787497708126216) (lf 16577650871) (lf 16577650871))) (node (node (lf 116560313417860) (lf 85769020833820) (lf 116560313417860) (lf 116560313417860)) (node (lf 35737953558569) (lf 123157516910646) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 137999849668640) (lf 1777753) (lf 1777753)) (node (lf 3260709) (lf 882787994900365334) (lf 3260709) (lf 3260709))) (node (node (lf 6509830173) (lf 864791188308672552) (lf 6509830173) (lf 6509830173)) (node (lf 55531042054213) (lf 125357211287616) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 1130511270421233712) (lf 6510338129) (lf 6510338129)) (node (lf 3424597) (lf 972868784883023904) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 1071950177184972842) (lf 13221568645)) (node (lf 783720904639398026) (lf 8264952087519248678956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291179273090748661770) (lf 14362214486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143398363182) (lf 7305586267904576503816) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187979) (lf 14227767307) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 125356405981236) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 137998104789004) (lf 6107619411) (lf 6107619411)) (node (lf 925761) (lf 8191246156226359771144) (lf 925761) (lf 925761))) (node (node (lf 5972877321) (lf 10469457948) (lf 5972877321) (lf 5972877321)) (node (lf 34638576115739) (lf 12885426234) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901717) (lf 1103478676735262756) (lf 8120901717) (lf 8120901717)) (node (lf 3391789) (lf 7305658333195195957270) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 963875879145439272) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 963880277460566088) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 138002265882680) (lf 15504023779) (lf 15504023779)) (node (lf 3424613) (lf 999906875724562464) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 900819990092513334) (lf 891817184522125368) (lf 1122313)) (node (lf 95119232770189) (lf 7822320301741961707564) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1035951067114553440) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 6125057697579801018376) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 8265006136212335362102) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 1130534357749841932) (lf 14295916741) (lf 14295916741)) (node (lf 3293449) (lf 7969669056758351577100) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 1008892085954936860) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 7114276922) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117012018962530504) (lf 1130500274633703462) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3408183) (lf 7231979443291280621590) (lf 3408183) (lf 3408183))) (node (node (lf 99517413499013) (lf 1117002666804314152) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1117002666804641864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1130514570298343492) (lf 15906676933) (lf 15906676933)) (node (lf 3359091) (lf 7674611236765148987428) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 8781415882289246978086) (lf 548899)) (node (lf 127005875364007) (lf 1008923970718318632) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 9150548947436481200212) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999717) (lf 1103512764146368586) (lf 16711999717) (lf 16711999717))) (node (node (lf 1400971) (lf 1105978) (lf 999913472794427448) (lf 1400971)) (node (lf 7449468967) (lf 7379517383576880857140) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1130485978969063432) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 8781397851398063046664) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 136348770959472) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 8486457137089800208438) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 1130496975293464602) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293467) (lf 8781541968785162420236) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 819754091852234792) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 116561118134336) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 1130507971483648042) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408201) (lf 882790193923817498) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597603) (lf 125353386082344) (lf 7305793449980110340134) (lf 1597603)) (node (lf 10920724719606218129416) (lf 125351842578472) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 14362034262) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 7305541231908302716936) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 1026930675532202056) (lf 7969930299621600002122) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 8265060178308352278580) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 1130512367248523272) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130777) (lf 999873890375630856) (lf 16712130777) (lf 16712130777))) (node (node (lf 84023517546408279781031942) (lf 7379472334386467536924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279136297) (lf 1035927976967716918) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973401685) (lf 16844783648) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 999881586956828694) (lf 3211559) (lf 3211559))) (node (node (lf 87046201075363972919820304) (lf 1008906378532012072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 12885770304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 1103496269726875696) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359063) (lf 107756703383584) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1351813) (lf 954862082686615563) (lf 8781587021274110623786) (lf 1351813)) (node (lf 1417261) (lf 7822239236948668891180) (lf 1417261) (lf 1417261)) (node (lf 112163810721930) (lf 123152819290202) (lf 112163810721930) (lf 112163810721930)) (node (lf 1958062) (lf 693629111553441800) (lf 1958062) (lf 1958062))) (node (node (lf 1302667) (lf 117657073172566) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 12080513076) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916739) (lf 1103478675124649996) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 8191291192222633558024) (lf 3195139) (lf 3195139))) (node (node (lf 5973155873) (lf 864776897878818844) (lf 5973155873) (lf 5973155873)) (node (lf 1414162721943142426) (lf 109958679560250) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622509781) (lf 1130507971080994852) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522861) (lf 8781415873493153955862) (lf 3522861) (lf 3522861))) (node (node (lf 8338730055520019054755) (lf 1035933474257109032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 117661166649416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 138003205521464) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 972891874627551264) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4899086345) (lf 100064618741814) (lf 999903577189630008) (lf 4899086345)) (node (lf 130304007577741) (lf 7896161321232462676012) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 1117015860944175200) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7231862342004387381256) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1117015862219309152) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856932) (lf 9150449851752004452406) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832804037) (lf 1130494776001740822) (lf 14832804037) (lf 14832804037)) (node (lf 3244301) (lf 738667308461096972) (lf 3244301) (lf 3244301))) (node (node (lf 85772310036618) (lf 1035913683719208988) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356228129) (lf 15301640250) (lf 35738356228129) (lf 35738356228129)) (node (lf 1558297154224275530) (lf 1103489671985922086) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211583) (lf 7453367393773962166294) (lf 3211583) (lf 3211583))) (node (node (lf 810742502000967812) (lf 112156226453544) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023060679) (lf 9150548943038434689100) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1130525565414785092) (lf 1892455) (lf 1892455)) (node (lf 3408249) (lf 882795691481956388) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 98965375057960) (lf 8781442903887011250214) (lf 1204357)) (node (lf 1035927981531652230) (lf 7114276904) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 1008922871877861460) (lf 119310502125765) (lf 119310502125765)) (node (lf 136354878750920) (lf 1130534362313244752) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 42333143965709) (lf 1116998270033264704) (lf 1071978764487606328) (lf 42333143965709)) (node (lf 12819243183) (lf 100067638165556) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1130493675550572552) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 7674611221371986198536) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147990661) (lf 16643981319) (lf 12147990661) (lf 12147990661)) (node (lf 1107989974220161174) (lf 963870383332311094) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 118211661586583) (lf 1130511268944838682) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 8781650055176219508748) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 98962086723624) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 105560230543424) (lf 14161600707) (lf 14161600707)) (node (lf 15034212566) (lf 1130517867088445482) (lf 15034212566) (lf 15034212566)) (node (lf 3490125) (lf 7969903251635556663322) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 9060614184) (lf 7969930279830390702118) (lf 2483101701)) (node (lf 32438747488291) (lf 7517061160) (lf 32438747488291) (lf 32438747488291)) (node (lf 14564270217) (lf 9150593984532266614870) (lf 14564270217) (lf 14564270217)) (node (lf 62129856929895) (lf 5682272789415183171592) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 954875280517398604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695672337) (lf 963869282344288308) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229187940496) (lf 1130517864806744072) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007277) (lf 7453367386077380771848) (lf 2007277) (lf 2007277))) (node (node (lf 963857191810515078) (lf 7527091322972686172188) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825639465) (lf 12214681654) (lf 3825639465) (lf 3825639465)) (node (lf 66526426882121) (lf 138002265882656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 738672806019235862) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 12214255656) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 918844282260521032) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709958095064) (lf 1130525564072607792) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 118753161838624) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 98965375500340) (lf 909823886718599216) (lf 73735)) (node (lf 26941055082509) (lf 900814488306401324) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 15435874394) (lf 1679437) (lf 1679437)) (node (lf 7584210993) (lf 747672307484590088) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433759) (lf 14362435670) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 918834384642457654) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1130507969470382092) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 6051207673089068548108) (lf 3260675) (lf 3260675))) (node (node (lf 50029859676187) (lf 8265042150715703230492) (lf 50029859676187) (lf 50029859676187)) (node (lf 11732417495893935505438) (lf 112157702848570) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136904298930391) (lf 1130514568150859812) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309873) (lf 855766396733685782) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 12885426216) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 9150593976835685220424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848542244) (lf 1130511271360757822) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441003) (lf 6272640672762163413028) (lf 3441003) (lf 3441003)))) (node (node (node (lf 900799099506311300) (lf 12214255627) (lf 936856480001851448) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 1035922479141044268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132676) (lf 1035953266137808996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 7969732104954111623176) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 15301640203) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 900819988549009462) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 137998776074262) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 765688906225369100) (lf 3211535) (lf 3211535))) (node (node (lf 156132798865434) (lf 10469851164) (lf 156132798865434) (lf 156132798865434)) (node (lf 35737953509409) (lf 868410) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101305045) (lf 1103492970520854566) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049348) (lf 112157300195368) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 9150593979034708475980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911075) (lf 1103496271203270726) (lf 16040911075) (lf 16040911075)) (node (lf 3187075) (lf 999889283538419748) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 774704900767711243) (lf 8781541981979301953572) (lf 155653)) (node (lf 56628540137507) (lf 1008922871206674472) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964805) (lf 1117004865827897420) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1130525565549002822) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 117653516009483) (lf 936857579513495608) (lf 1138699)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898083468) (lf 15435907174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 747672308692598792) (lf 1859795) (lf 1859795))) (node (node (lf 1237139) (lf 15435874315) (lf 1237139) (lf 1237139)) (node (lf 34638307581975) (lf 8412634131997808754742) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1130517865746268182) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 882782497342423052) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 1008900880973791272) (lf 1302559) (lf 1302559)) (node (lf 1581232) (lf 109964048269376) (lf 1581232) (lf 1581232)) (node (lf 14832738461) (lf 1130522264866586662) (lf 14832738461) (lf 14832738461)) (node (lf 3342661) (lf 8191291199919214952470) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 112159514787880) (lf 936839987327336486) (lf 1335431)) (node (lf 31339370061863) (lf 1035951066443415592) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614601) (lf 126458065109076) (lf 114912455614601) (lf 114912455614601)) (node (lf 16644866248) (lf 630578716770140168) (lf 16644866248) (lf 16644866248))) (node (node (lf 81000834017446539126980612) (lf 954873077803057163) (lf 7969930296323065118788) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8412580087702768582708) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 1130500272620437512) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 8781442887394336833544) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558702723204) (lf 918820090991149084) (lf 116558702723204) (lf 116558702723204)) (node (lf 31339772813353) (lf 8412724203990356328502) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 1130525562596212762) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293473) (lf 747680004065984534) (lf 3293473) (lf 3293473))) (node (node (lf 14966841503) (lf 1116991671687872552) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 138000520904752) (lf 1843297) (lf 1843297)) (node (lf 3342673) (lf 972867685371379744) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 1138728) (lf 936842186350592042) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 16643981352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 117655261233238) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 675614714654539784) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647199) (lf 112159515033676) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191824) (lf 9150593965840568942644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 991329) (lf 7453376393276635529224) (lf 991329) (lf 991329))) (node (node (lf 3825475607) (lf 918820090991296540) (lf 3825475607) (lf 3825475607)) (node (lf 8120705081) (lf 105559156588602) (lf 8120705081) (lf 8120705081)) (node (lf 6510288981) (lf 1103473179177041956) (lf 6510288981) (lf 6510288981)) (node (lf 3260715) (lf 747680005273993238) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 900825483422728232) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 954873079279550536) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 134703462531128) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 891820483057057824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 100059450884107) (lf 7969876242132420296752) (lf 1237127)) (node (lf 97318390292645) (lf 8412580083304722071596) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104460) (lf 1026943867859796064) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 936823494652723208) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1106010) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 100063074795574) (lf 12282388643) (lf 12282388643)) (node (lf 14564368595) (lf 1130517865075179532) (lf 14564368595) (lf 14564368595)) (node (lf 3211529) (lf 7231799293808627335180) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 112160655638556) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550638) (lf 14362001466) (lf 105565935550638) (lf 105565935550638)) (node (lf 136904298930377) (lf 1130534359360454692) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506485) (lf 972859988790149142) (lf 3506485) (lf 3506485))) (node (node (lf 99517413499043) (lf 1026930672914726952) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687883331) (lf 109958679838792) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789637) (lf 1130525565012131902) (lf 15369789637) (lf 15369789637)) (node (lf 3309935) (lf 8191102056431446442020) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 85767946993675) (lf 8781650068370359042084) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1117009263874179112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964745) (lf 8412679184486756958292) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 1130517869235929162) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 126452897726522) (lf 936859778536783928) (lf 614411)) (node (lf 4228243499) (lf 1116987273641852972) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 16643981418) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7674593206973476683784) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 868363) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 9150503894947532996662) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 137999044313114) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162395) (lf 972854491232010252) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 94565516541992) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 7896161332227578953792) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034767) (lf 1103478677137915946) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260743) (lf 7305658335394219212826) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 123154362794024) (lf 7305766428382346068006) (lf 1597579)) (node (lf 26940786647049) (lf 15033172008) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 14227996756) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545428901930) (lf 6493884492663606050824) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552868493) (lf 1008916274136809479) (lf 8191291226307494019142) (lf 112711552868493)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1103489669972656136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 909801896486043656) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 10469310492) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 8486529194683838267446) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 138000118136864) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309861) (lf 891795194289324054) (lf 3309861) (lf 3309861))) (node (node (lf 53330676293661) (lf 900819985864507432) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 126456722931776) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 1103490772168654896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 96760781733920) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1155205) (lf 11543085067) (lf 7969876238833885413418) (lf 1155205)) (node (lf 95669055742090) (lf 810742498443296812) (lf 95669055742090) (lf 95669055742090)) (node (lf 99740291233317385855918090) (lf 136353804124246) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1958118) (lf 7674521149379438624776) (lf 1958118) (lf 1958118))) (node (node (lf 1187975) (lf 117656804606038) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 126455917625396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 1130493675819008012) (lf 6107586627) (lf 6107586627)) (node (lf 794689) (lf 8781541966586139164680) (lf 794689) (lf 794689))) (node (node (lf 5973155863) (lf 7379562406379015110684) (lf 5973155863) (lf 5973155863)) (node (lf 34638576050203) (lf 918844280247222330) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288969) (lf 1130500274499485732) (lf 6510288969) (lf 6510288969)) (node (lf 3440941) (lf 7969741119849947774998) (lf 3440941) (lf 3440941))) (node (node (lf 15235080355) (lf 105559156588584) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 8265105225299742343240) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 134704133701688) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 936857579513495584) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1140924421) (lf 1008906381149601846) (lf 909831583300042808) (lf 1140924421)) (node (lf 130303739125925) (lf 7896107278036934131756) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 126458870415456) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 6272631650169745866760) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 123154362925152) (lf 5435957257) (lf 5435957257)) (node (lf 1387139475112869924) (lf 8412580088802280210486) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510599237829) (lf 1130488178931875862) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326217) (lf 8781325796003048243212) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 9150593952646429409308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 7516930106) (lf 105015575691422) (lf 105015575691422)) (node (lf 1117015867454570696) (lf 134701314932774) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3277113) (lf 7674701301061115166742) (lf 3277113) (lf 3277113))) (node (node (lf 125906229502117) (lf 13422362664) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 13422690376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676901) (lf 1130517868833275972) (lf 15906676901) (lf 15906676901)) (node (lf 3391859) (lf 792723698129174564) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121500) (lf 792724797640802342) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1117010363385823272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852041) (lf 117661971955796) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504023753) (lf 1130534361910591562) (lf 15504023753) (lf 15504023753))) (node (node (lf 1663115) (lf 1138746) (lf 1071971067906097208) (lf 1663115)) (node (lf 7449600047) (lf 8412535051706494795828) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1130488177992351752) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 6494019600652427411464) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147990675) (lf 1106032) (lf 12147990675) (lf 12147990675)) (node (lf 135802505322647) (lf 954863183674900534) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 1130500273828397082) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326235) (lf 8191264172823892541452) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 864790088797028392) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 9150548936441364922432) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 1130511270018580522) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162443) (lf 891797393312776218) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 125353654517800) (lf 7674728331454972461094) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1117018059967332392) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 8412724221582542372950) (lf 14564335817) (lf 14564335817)) (node (lf 15906480301) (lf 7453115184498247565320) (lf 15906480301) (lf 15906480301))) (node (node (lf 7526974222789667537028) (lf 1035937874518523976) (lf 8781623070961850581072) (lf 7526974222789667537028)) (node (lf 26941055115281) (lf 918833287546896436) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 1103492968507588616) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905708437720) (lf 1071931485487300616) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 118209782145171) (lf 8264916049926136627228) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639543) (lf 1035927977370370102) (lf 8120639543) (lf 8120639543)) (node (lf 53332287348809) (lf 138001460477984) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 6125057705276382412822) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 1026920777309929512) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1116998268758130752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 1130517867491098672) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424599) (lf 108856349229088) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1613957) (lf 963869282075574283) (lf 855780690384846896) (lf 1613957)) (node (lf 26941055131685) (lf 819749697698054188) (lf 26941055131685) (lf 26941055131685)) (node (lf 13691871370) (lf 15033172058) (lf 13691871370) (lf 13691871370)) (node (lf 16040902830) (lf 693629113164054536) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433739) (lf 117656804786262) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 136351522422836) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 8781587002582412951560) (lf 3219847) (lf 3219847))) (node (node (lf 5973155849) (lf 9150449837458353291292) (lf 5973155849) (lf 5973155849)) (node (lf 1564735) (lf 13422362682) (lf 1564735) (lf 1564735)) (node (lf 119311441764553) (lf 1103489671851704356) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178801) (lf 792716001547780118) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 105560230330408) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 109958277054536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1035953273856082082) (lf 134705073340472) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 1071971067906097184) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4899282953) (lf 100064887177270) (lf 1071961172301299768) (lf 4899282953)) (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 15033303136) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007219) (lf 7305649318299359805448) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 15033491552) (lf 9731940489) (lf 9731940489)) (node (lf 169328549208100) (lf 105565330604086) (lf 169328549208100) (lf 169328549208100)) (node (lf 9003002018649834406084) (lf 1130496975025029142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 8781388846397831544844) (lf 3293453) (lf 3293453))) (node (node (lf 86871821664394) (lf 126454307012636) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356162593) (lf 126450951569466) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558297154224275482) (lf 1130511269750145062) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244351) (lf 7674728322658879438870) (lf 3244351) (lf 3244351))) (node (node (lf 1026919682631049378) (lf 1008918473160097832) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044291) (lf 13690945612) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 1103512763743715396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3449251) (lf 891802890870915108) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 100064618266664) (lf 855775192826708006) (lf 1335429)) (node (lf 8486322024707295297670) (lf 7516930088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 1008922872280514644) (lf 13490512069) (lf 13490512069)) (node (lf 16644882660) (lf 1103512765085892696) (lf 16644882660) (lf 16644882660))) (node (node (lf 42333143932933) (lf 12886007872) (lf 7674737355146901635140) (lf 42333143932933)) (node (lf 16040468655) (lf 12080070708) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 1103473177297993736) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 7969759126551875895304) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474309) (lf 16644104312) (lf 14295474309) (lf 14295474309)) (node (lf 1107986125593821334) (lf 117659958689846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122609976533143) (lf 1130512368456482842) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522845) (lf 6125012669280108625942) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 1008905279020367912) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 12885639232) (lf 15235342531) (lf 15235342531)) (node (lf 123160269340830) (lf 1130522265135022122) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178833) (lf 8781587012478017601562) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 9329049640) (lf 8781587019075087368230) (lf 4630585349)) (node (lf 58827831894059) (lf 136347495776296) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 675614713043927048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 139271) (lf 963882476215304203) (lf 139271) (lf 139271)) (node (lf 62126769446953) (lf 117659824472116) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912656949392) (lf 1103500665089097736) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007261) (lf 7674728314962298044424) (lf 2007261) (lf 2007261))) (node (node (lf 963870385950048390) (lf 819740900128636956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119913) (lf 12214730806) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973401673) (lf 138002668584992) (lf 5973401673) (lf 5973401673)) (node (lf 3408169) (lf 7010501420816051503126) (lf 3408169) (lf 3408169))) (node (node (lf 3422871587) (lf 6040272936) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 9150503904843137646664) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709958095056) (lf 1103512762401538096) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539291) (lf 122052099375136) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 98963563118603) (lf 936845484885475376) (lf 188423)) (node (lf 1351106279510458404) (lf 94564040261676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 7517061210) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 74770549047304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 783713206245867654) (lf 123151745499147) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 3691405331) (lf 954863182198292534) (lf 3691405331) (lf 3691405331)) (node (lf 1531272257522516036) (lf 1130511268005314572) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293443) (lf 6272568601973985820684) (lf 3293443) (lf 3293443))) (node (node (lf 32437539397651) (lf 9150485866255372320796) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732417495893667069982) (lf 13690830906) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136903762043081) (lf 1103496268921569316) (lf 136903762043081) (lf 136903762043081)) (node (lf 3375413) (lf 882787994900561942) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 918844280247222312) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 123158724870216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603336999258325028) (lf 1130512370872401982) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 6494001601647080685604) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900799099506311300) (lf 12214951990) (lf 972885277557686328) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 94565114265644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 126459138850916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 8191093033839028895752) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 126452897808486) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930791) (lf 9150485880549023481910) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 1130507970141470742) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7453250294686092181516) (lf 3244303) (lf 3244303))) (node (node (lf 156132597514252) (lf 10469900316) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953567408) (lf 917562) (lf 12953567408) (lf 12953567408)) (node (lf 15101305037) (lf 1130514568285077542) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 7969885235038023893014) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 112157702848552) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 8486529206778466173004) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15504007367) (lf 1130517868967493702) (lf 15504007367) (lf 15504007367)) (node (lf 3219847) (lf 1071946878650089508) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 85765799510027) (lf 7969930278730879074340) (lf 286725)) (node (lf 88858040197222780681601030) (lf 1026937269984591912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 13691125836) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1103512763877933126) (lf 16577781959) (lf 16577781959))) (node (node (lf 106507) (lf 9060433978) (lf 972886377069330488) (lf 106507)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 15435956326) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7231871349203642138632) (lf 1859763) (lf 1859763))) (node (node (lf 1269907) (lf 15436177510) (lf 1269907) (lf 1269907)) (node (lf 65425170161703) (lf 8486421108292781178934) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 1130522263792844822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 891789696731381772) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1026915279751708712) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 8265060184905422045248) (lf 1597507) (lf 1597507)) (node (lf 1008927826794610844) (lf 1130525563401519142) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162439) (lf 8191327228716233981974) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 116557292929064) (lf 972868784883171366) (lf 1597575)) (node (lf 26940786663433) (lf 123152416636968) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270279) (lf 116555749605460) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 6051162634893771505672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 954873081494143048) (lf 8191327254005001420868) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 8486367063997741006900) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 134699301666824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 855758700152291336) (lf 16577781975) (lf 16577781975))) (node (node (lf 116560313417874) (lf 85767947091996) (lf 116560313417874) (lf 116560313417874)) (node (lf 3825655861) (lf 1008906379203444790) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 1130534358689366042) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326241) (lf 82467130441750) (lf 3326241) (lf 3326241))) (node (node (lf 999903581552459926) (lf 12080021544) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 1026926275673751616) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 1130507971886301232) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375445) (lf 91263223513120) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122437) (lf 963864884028997643) (lf 972870983906426922) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 7084360466799689891884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 1117010363385987158) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 7010438362724686807048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 13690830859) (lf 647215) (lf 647215)) (node (lf 91882494649641645491159056) (lf 123157382692916) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 1130485979237498892) (lf 6107603027) (lf 6107603027)) (node (lf 991297) (lf 7674737322161552801800) (lf 991297) (lf 991297))) (node (node (lf 5972959255) (lf 85767947239452) (lf 5972959255) (lf 5972959255)) (node (lf 8120639529) (lf 1008911876090232890) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865737) (lf 1130494776941264932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 7010510428015306260502) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 918839882200645672) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 9150539933640156676168) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 138001997414456) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 936856480001851424) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 100064886734902) (lf 8781587024572645507120) (lf 1368199)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 125359358771296) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 972852292208558088) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1138778) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 12214288438) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 1130525561656688652) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227913) (lf 7453160222693544607756) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 85769021243420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 123151745499194) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008925627905638600) (lf 1130496976098770982) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3522869) (lf 999881586957025302) (lf 3522869) (lf 3522869))) (node (node (lf 125905692565667) (lf 109958276907048) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1117002666804592712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789605) (lf 1130534361105285182) (lf 15369789605) (lf 15369789605)) (node (lf 3342703) (lf 8781397866791225835556) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 85771235835932) (lf 6494019617145101828134) (lf 286739)) (node (lf 88859811120685952352403462) (lf 14227767336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 963886875604074580) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 1130522267282505802) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155211) (lf 9329049658) (lf 999910174259494968) (lf 1155211)) (node (lf 7449468971) (lf 11543642156) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 16643981424) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 7969741112153366380552) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 1138794) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 112162400469046) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 1130493676758532122) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195163) (lf 7969876222341210996748) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 1116987273641295912) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 8412670166292385923136) (lf 6644359235) (lf 6644359235)) (node (lf 52232909938767) (lf 1130500274902138922) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293511) (lf 8781415875692177211418) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 123151745089547) (lf 7969849215037097885734) (lf 1335443)) (node (lf 31338833158153) (lf 1035953265466703912) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270277) (lf 136353669906516) (lf 14564270277) (lf 14564270277)) (node (lf 1630361895557480490) (lf 630578718380752904) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552835717) (lf 1008916276754251848) (lf 8781587036667273412678) (lf 112711552835717)) (node (lf 35737416622125) (lf 900818889037381684) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461164236816) (lf 1130511267736879112) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8120901689) (lf 936823494652919816) (lf 8120901689) (lf 8120901689))) (node (node (lf 3691175955) (lf 774704901707366428) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023607) (lf 1026920778115612726) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 138000520839200) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326245) (lf 936831191234117654) (lf 3326245) (lf 3326245))) (node (node (lf 4362346513) (lf 954863182198259752) (lf 4362346513) (lf 4362346513)) (node (lf 55531042021381) (lf 105560633327680) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510338081) (lf 1130512369932877872) (lf 6510338081) (lf 6510338081)) (node (lf 3490133) (lf 972874282441244704) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 819754097288069172) (lf 8781541985277836836906) (lf 11074117765)) (node (lf 94569476931722) (lf 9150395803058917769260) (lf 94569476931722) (lf 94569476931722)) (node (lf 99740291233317385788735498) (lf 1035951066443415642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040902830) (lf 7969669054559328321544) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302673) (lf 1008923973335646294) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 12080463924) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586579) (lf 1130494775330652172) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 7674755336560062316552) (lf 3162371) (lf 3162371))) (node (node (lf 3825475593) (lf 864776896402423836) (lf 3825475593) (lf 3825475593)) (node (lf 1414164371814629418) (lf 109957203165242) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120967257) (lf 134701180715044) (lf 8120967257) (lf 8120967257)) (node (lf 3457325) (lf 6494019608349008805910) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 1008911876090232872) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 963880278936961096) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 138002668585016) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 972886377069330464) (lf 3506533) (lf 3506533)))) (node (node (node (lf 40134925950981) (lf 1008906378532012043) (lf 936853181466918968) (lf 40134925950981)) (node (lf 97318390243469) (lf 109962706092076) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 1117015860944126048) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056437) (lf 6493992579054663139336) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 1117015861950873696) (lf 3288604689) (lf 3288604689)) (node (lf 169328549208114) (lf 864791191127326774) (lf 169328549208114) (lf 169328549208114)) (node (lf 14832836821) (lf 137998775877654) (lf 14832836821) (lf 14832836821)) (node (lf 3178765) (lf 7969687071156861091852) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 123155772080156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 737338) (lf 1581121) (lf 1581121)) (node (lf 1117015867454554312) (lf 137999849816102) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3359035) (lf 7969849206241004863510) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565637) (lf 954875276826345512) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 136352864600136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 1103500669115629636) (lf 15369543845) (lf 15369543845)) (node (lf 3252619) (lf 8781442902787499622436) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 94560953106443) (lf 7453277330577507614758) (lf 1106053)) (node (lf 1035923583015338118) (lf 14362001448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101460473106039078920) (lf 1117009263874228308) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711999689) (lf 1130525566220091472) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155085) (lf 105562445135936) (lf 999917870841004088) (lf 1155085)) (node (lf 11879702699) (lf 819754095341912116) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 137997836353544) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 765686707202113544) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474323) (lf 917515) (lf 14295474323) (lf 14295474323)) (node (lf 855784546461073558) (lf 954863184077553718) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804250415255) (lf 137999044509722) (lf 135804250415255) (lf 135804250415255)) (node (lf 3375389) (lf 7969930265536739541004) (lf 3375389) (lf 3375389))) (node (node (lf 6375596055) (lf 900818886352863272) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 117660629778496) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 1130512369530224682) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195211) (lf 936833390257569818) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 126450682626059) (lf 7969876236634862157862) (lf 1089541)) (node (lf 58826892337187) (lf 15301640232) (lf 58826892337187) (lf 58826892337187)) (node (lf 119311039013001) (lf 1008923971389489238) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307430383788) (lf 7674476113383164837896) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046280383705464964) (lf 109960491778120) (lf 8781650096957661364312) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 9150503893848021368884) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085524113) (lf 1130514566271811592) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056429) (lf 7969849198544423469064) (lf 2056429) (lf 2056429))) (node (node (lf 118209782210711) (lf 810733702350274588) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 126456051843126) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769431) (lf 138001863180320) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 6272631657866327261206) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 100063074762792) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943859833552900) (lf 12885819456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890961617) (lf 1103500667773452336) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359067) (lf 111055640920096) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 98962086723595) (lf 882802288551723056) (lf 13221798021)) (node (lf 26941055131661) (lf 100067101294636) (lf 26941055131661) (lf 26941055131661)) (node (lf 112163810721930) (lf 15301640282) (lf 112163810721930) (lf 112163810721930)) (node (lf 16040902830) (lf 7969687068957837836296) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302663) (lf 14362402902) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 864791188308705334) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 134699570102284) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 8191327221019652587528) (lf 3227907) (lf 3227907))) (node (node (lf 1261056277933637640) (lf 105563585773596) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 35738356244535) (lf 112156226453562) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762043093) (lf 1103490771363348516) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211569) (lf 7010555464011580047382) (lf 3211569) (lf 3211569))) (node (node (lf 29140078370853) (lf 105560632983592) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 13422510152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 138003608223800) (lf 1876069) (lf 1876069)) (node (lf 3359083) (lf 999917870841004064) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605864921497911300) (lf 1116992772475125814) (lf 891820483057057848) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 8412670155297269645356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323533) (lf 136354475212896) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 7453223270889304653832) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 15033524320) (lf 11879456909) (lf 11879456909)) (node (lf 12148170917) (lf 7527172402059630149686) (lf 12148170917) (lf 12148170917)) (node (lf 1761367) (lf 1130500273559961622) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 747674507715854348) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 85769424027676) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 126451354222650) (lf 4362592305) (lf 4362592305)) (node (lf 1558297154224209946) (lf 1103490771497566246) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277119) (lf 7969876227838769135638) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 1026932871938015272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 963880284776317062) (lf 8486511192379956658252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13208400242012121219142) (lf 1130534361507938372) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506553) (lf 936838887815708708) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 105562444922920) (lf 882796790993584166) (lf 1597573)) (node (lf 26940786663461) (lf 136347495645224) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 9150593983432754987092) (lf 110514274869385) (lf 110514274869385)) (node (lf 15436906696) (lf 1130534362850115672) (lf 15436906696) (lf 15436906696))) (node (node (lf 42334217805837) (lf 12885426187) (lf 7969885260326791331908) (lf 42334217805837)) (node (lf 11745452199) (lf 7379562419573154644020) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1130494775062216712) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 792708304966385672) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295670941) (lf 16643981323) (lf 14295670941) (lf 14295670941)) (node (lf 1107989974220062870) (lf 1035927976699183158) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571270) (lf 1130514567479771162) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178785) (lf 693636809745448982) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 1026919677798285352) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8412724209487914467392) (lf 14161633475) (lf 14161633475)) (node (lf 15034212510) (lf 1130525563669954602) (lf 15034212510) (lf 15034212510)) (node (lf 3211601) (lf 747687700647411744) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 136348770959400) (lf 8191327237512327004198) (lf 2483134469)) (node (lf 58827831861283) (lf 868392) (lf 58827831861283) (lf 58827831861283)) (node (lf 50033081294923) (lf 1026938370301657174) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929839) (lf 6051207670890045292552) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253969) (lf 1008918476045942860) (lf 253969) (lf 253969)) (node (lf 62125695639569) (lf 12080332852) (lf 62125695639569) (lf 62125695639569)) (node (lf 123159329734800) (lf 1130522262853320712) (lf 123159329734800) (lf 123159329734800)) (node (lf 1941725) (lf 7969876220142187741192) (lf 1941725) (lf 1941725))) (node (node (lf 963870386419851398) (lf 8486322014807327686684) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639541) (lf 136351656640566) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 138003205521440) (lf 8120901719) (lf 8120901719)) (node (lf 3457321) (lf 7453223278585886048278) (lf 3457321) (lf 3457321))) (node (node (lf 6644097059) (lf 126450682773544) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289283) (lf 112163608428616) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958062288) (lf 1130534360165761072) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162463) (lf 130849266139168) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 1116991672963498036) (lf 972874282441310256) (lf 319495)) (node (lf 1351106279510458380) (lf 94565114003500) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921869) (lf 868442) (lf 44535388921869) (lf 44535388921869)) (node (lf 7583965233) (lf 855758700152094728) (lf 7583965233) (lf 7583965233))) (node (node (lf 1187857) (lf 126453166162010) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 100061598400566) (lf 12282405043) (lf 12282405043)) (node (lf 186922882998354) (lf 1130512367516958732) (lf 186922882998354) (lf 186922882998354)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 109961632350236) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732412989545260630046) (lf 1008922871206674490) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709622493385) (lf 1103500666968145956) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391797) (lf 891795194289520662) (lf 3391797) (lf 3391797))) (node (node (lf 88253503491431971867082756) (lf 954873077803057192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1026930673317609544) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 1130514569895690302) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506539) (lf 747687701855387684) (lf 3506539) (lf 3506539)))) (node (node (node (lf 109960357789828) (lf 105557411708935) (lf 999906875724562488) (lf 109960357789828)) (node (lf 1062946280693858444) (lf 8412724198492798189612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 15301689444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 8781388844198808289288) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 126453166243942) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 109963377180726) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 1130511268676403222) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 792710503989641228) (lf 3260687) (lf 3260687))) (node (node (lf 10537361549) (lf 136349911810076) (lf 10537361549) (lf 10537361549)) (node (lf 1581246) (lf 16643981370) (lf 1581246) (lf 1581246)) (node (lf 15101304989) (lf 1103496269055787046) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 8191246163922941165590) (lf 3178821) (lf 3178821))) (node (node (lf 30239321546787) (lf 1117004865827602472) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035945575395639430) (lf 1026932872340865100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007335) (lf 1103500669249847366) (lf 15504007335) (lf 15504007335)) (node (lf 3416479) (lf 8781532974780047196196) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 864776894657298439) (lf 8781587017975575740452) (lf 548869)) (node (lf 88859811084653856798556166) (lf 116555346772008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 136353133035596) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1130534361642156102) (lf 15503777959) (lf 15503777959))) (node (node (lf 221195) (lf 6040272907) (lf 999907975236206648) (lf 221195)) (node (lf 7449485359) (lf 1035922479812231212) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 136354877866086) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691))) (node (node (lf 1466515) (lf 9329049706) (lf 1466515) (lf 1466515)) (node (lf 93696104730989123407855638) (lf 918834386655871030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1130525562327777302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 909804095509299212) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 1035922479140667432) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 9150503900445091135552) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 1103512761730449446) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 84666153697306) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 116557561364520) (lf 999890383050047526) (lf 1204363)) (node (lf 31338833174537) (lf 123152819290152) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 1117009263874359380) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545429098570) (lf 6124949611188743929864) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293082253) (lf 963880277192015879) (lf 8781560015069509140550) (lf 95118293082253)) (node (lf 16040583343) (lf 864790092018352180) (lf 16040583343) (lf 16040583343)) (node (lf 101553901283135817486237712) (lf 137997836550152) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 882780298319167496) (lf 16577781943) (lf 16577781943))) (node (node (lf 116560313335940) (lf 1008892084880736284) (lf 116560313335940) (lf 116560313335940)) (node (lf 66524279136309) (lf 1008906379606097974) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 137999715434528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195173) (lf 855766396733489174) (lf 3195173) (lf 3195173))) (node (node (lf 4362346525) (lf 100059450884136) (lf 4362346525) (lf 4362346525)) (node (lf 55530505183301) (lf 9150611986836148224064) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 1103489672657010736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391829) (lf 891803990382395424) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 94565113888779) (lf 999892582073303082) (lf 11074084997)) (node (lf 783720904639398026) (lf 7822230229749414133804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99739700883462732043010058) (lf 14362165334) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143666798638) (lf 7231799291609604079624) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81605370723245044590002182) (lf 1008922873824018516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 9150611980239078457396) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 1130488178260787212) (lf 5704933395) (lf 5704933395)) (node (lf 925793) (lf 7969885227341442498568) (lf 925793) (lf 925793))) (node (node (lf 3825393673) (lf 85769020981276) (lf 3825393673) (lf 3825393673)) (node (lf 94300641436780481776877608) (lf 105560230330426) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 5973385289) (lf 1130496975964553252) (lf 5973385289) (lf 5973385289)) (node (lf 3326251) (lf 7231871356900223533078) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 954868679756480552) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 116561655005256) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 134703730999352) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 972885277557686304) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 864791188308672523) (lf 882809985133166648) (lf 1630343)) (node (lf 130304007577771) (lf 105564659515436) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 1035951066711900256) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 999873890375434248) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 1026943869403299936) (lf 2214731785) (lf 2214731785)) (node (lf 819754100241744018) (lf 7379562420672666271798) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832804051) (lf 1103512759985618956) (lf 14832804051) (lf 14832804051)) (node (lf 3260681) (lf 7674521151578461880332) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 10469720092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 126450683035706) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117015867454570708) (lf 1103478676869480486) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3359031) (lf 1071939182068695062) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436579) (lf 109958679560232) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 13422641224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 1130512371275055172) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 765702100364902436) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 85771235967004) (lf 765703199876530214) (lf 548883)) (node (lf 127005875298467) (lf 117653784674344) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 963886876006727764) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 1130525565817438282) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 136348770959418) (lf 972891874627551288) (lf 1269899)) (node (lf 4228243495) (lf 136350985551916) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1130480481410842632) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 8191102041038283653128) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 136348502524016) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8412670160794827784246) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 1130494776270176282) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244315) (lf 8781532961585907662860) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 11543085096) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 138000118251562) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342663) (lf 855768595756941338) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 123154631229480) (lf 8781505954281794551846) (lf 1597587)) (node (lf 31339370061833) (lf 125351439925288) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 1117010363385856086) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 7231754255613330292744) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 1026930675263766600) (lf 8191327255104513048646) (lf 112711552966797)) (node (lf 62125695688745) (lf 109963242962996) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085556937) (lf 1103490769484300296) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264353848) (lf 972852292208754696) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5838921751) (lf 7084324429206577840156) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 125356540198966) (lf 3825655849) (lf 3825655849)) (node (lf 66526426882133) (lf 16442130464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 972859988789952534) (lf 3162407) (lf 3162407))) (node (node (lf 6510092321) (lf 100061598367784) (lf 6510092321) (lf 6510092321)) (node (lf 97926090784102505085681668) (lf 1116998268758081600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 1130514568956166192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3539285) (lf 104457765847072) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 864790093830291508) (lf 7969930282029413957674) (lf 13221601413)) (node (lf 95668988559498) (lf 98967589650476) (lf 95668988559498) (lf 95668988559498)) (node (lf 13691871426) (lf 123152416637018) (lf 13691871426) (lf 13691871426)) (node (lf 16040902830) (lf 8191029983444245594120) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433745) (lf 1008923970718318603) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 1116991671688364084) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 1130496974353940492) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 7969930263337716285448) (lf 3187075) (lf 3187075))) (node (node (lf 5972959241) (lf 864776897476165660) (lf 5972959241) (lf 5972959241)) (node (lf 1414164371814629402) (lf 109958276907066) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120901705) (lf 137999715598372) (lf 8120901705) (lf 8120901705)) (node (lf 3506477) (lf 765694403783507990) (lf 3506477) (lf 3506477))) (node (node (lf 15235113123) (lf 1026926274868150312) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 9150548940839411433544) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 134704670638136) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 999907975236206624) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2751602697) (lf 100064618692662) (lf 972881979022753848) (lf 2751602697)) (node (lf 130304007577765) (lf 9150503889449974857772) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 15033253984) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 738665109437841416) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 1117015860944044043) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869924) (lf 864791191529979958) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14564368581) (lf 1130493676490096662) (lf 14564368581) (lf 14564368581)) (node (lf 3195149) (lf 76969572302860) (lf 3195149) (lf 3195149))) (node (node (lf 86871888846986) (lf 8486529180390187106332) (lf 86871888846986) (lf 86871888846986)) (node (lf 35738356228145) (lf 15033172026) (lf 35738356228145) (lf 35738356228145)) (node (lf 52232909840411) (lf 1130507971215212582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 7305793441184017317910) (lf 3522875) (lf 3522875))) (node (node (lf 125906229436549) (lf 963882476215304232) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497987) (lf 7896161338824648720460) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074083391570215076) (lf 1130522266879852612) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375481) (lf 855774093315080228) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 98965106622504) (lf 7969786164642314584102) (lf 1138821)) (node (lf 1035927981061849222) (lf 126450683035688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 14227816532) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711983305) (lf 1103512764549021776) (lf 16711983305) (lf 16711983305))) (node (node (lf 24740152582149) (lf 1026926277485690944) (lf 1071975465952673848) (lf 24740152582149)) (node (lf 11879702695) (lf 819754095744565300) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1103472077786349576) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 7231889363602151653384) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670931) (lf 1138800) (lf 14295670931) (lf 14295670931)) (node (lf 1107989974220161190) (lf 116560447045686) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976631495) (lf 1130507970409906202) (lf 122609976631495) (lf 122609976631495)) (node (lf 3440925) (lf 8781587004781436207116) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 954862082686615592) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1008911876090445888) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162911) (lf 1130514568553513002) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342667) (lf 999883785980280858) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 9329000488) (lf 7674737338654227218470) (lf 872488965)) (node (lf 58827831877675) (lf 15435874344) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 1008923971792142422) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 7969624018563054534664) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 13422878792) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 116560312827956) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159329734856) (lf 1103496267042521096) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056413) (lf 7305793433487435923464) (lf 2056413) (lf 2056413))) (node (node (lf 819742003734659206) (lf 98966515908636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 100063075188790) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 138001997414432) (lf 6510288983) (lf 6510288983)) (node (lf 3309863) (lf 6493992586751244533782) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 1116992771199516712) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342723) (lf 136352327729216) (lf 112713432342723) (lf 112713432342723)) (node (lf 1013431976714764496) (lf 1130522265537675312) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440987) (lf 114354578456608) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 1026919680415924276) (lf 891809487940681776) (lf 1105927)) (node (lf 24741897609229) (lf 864785690750566444) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624688778) (lf 126450951569498) (lf 13624688778) (lf 13624688778)) (node (lf 7584211025) (lf 738665108095631368) (lf 7584211025) (lf 7584211025))) (node (node (lf 1433735) (lf 14362001419) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 900819985864540214) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 137998104985612) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 675616912067182604) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 900805693421453340) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 112157300195386) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622509769) (lf 1130512369127571492) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260721) (lf 7969786155846221561878) (lf 3260721) (lf 3260721))) (node (node (lf 55528357437477) (lf 1116998268757737512) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 1008916275210747976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 195719848542276) (lf 138004682096696) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391851) (lf 1071975465952673824) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79174032212100) (lf 12214919222) (lf 909834881834975288) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 954857686519414828) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 1035953265735155812) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 7674584199774221926408) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 14026940557) (lf 14026940557)) (node (lf 134152566751396) (lf 8265042165009354391606) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106587159) (lf 134700241190934) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162383) (lf 7453232280287582666764) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 1116978477548781596) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 15435874362) (lf 4362592289) (lf 4362592289)) (node (lf 1558295504352788506) (lf 1130512369261789222) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 8191237156723686408214) (lf 3309887) (lf 3309887))) (node (node (lf 1026919682161262724) (lf 1035940071326973992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035937878814244998) (lf 1008918474234003532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13208400242012121219110) (lf 1130514570432561222) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539321) (lf 972867685371543588) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138823) (lf 109960223064104) (lf 891803990382542886) (lf 1138823)) (node (lf 31338833174565) (lf 737320) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013063) (lf 123159530176596) (lf 119311039013063) (lf 119311039013063)) (node (lf 136354878750920) (lf 1130534363252768862) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 80999653353768227677749252) (lf 918844284475113544) (lf 8191246189211708604484) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 864790090541957172) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 1130496974085505032) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 7453277314084833198088) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295670917) (lf 16644137080) (lf 14295670917) (lf 14295670917)) (node (lf 9076653868811560468630) (lf 100062672404534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1130517866014703642) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244321) (lf 7969687076654419230742) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 1035926877187244072) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1008911877164236864) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340830) (lf 1130534359763107882) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244369) (lf 90163711868960) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 1105960) (lf 792726996664057898) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 136347495825448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 125358687682646) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856897071) (lf 6124994647185017716744) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385041) (lf 1026932874555457612) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 8412724202890844700724) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123159329702032) (lf 1130525561388253192) (lf 123159329702032) (lf 123159329702032)) (node (lf 137455329968348) (lf 8191237149027105013768) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7896026205551422750854) (lf 819740901202378780) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543145) (lf 900825483422728250) (lf 4362543145) (lf 4362543145)) (node (lf 53332287332425) (lf 138003608223776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195179) (lf 7969732112650693017622) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 7516667944) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 7896161336625625464904) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709823844560) (lf 138001460478008) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277151) (lf 936853181466918944) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 12080021515) (lf 1071953475719856176) (lf 581639)) (node (lf 1351104630041640972) (lf 11543199788) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 917594) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 882780298318970888) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 9329000538) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 1035927976698921014) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647172) (lf 1130514566540247052) (lf 186922681647172) (lf 186922681647172)) (node (lf 3350935) (lf 675616913677795340) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 918820091930968092) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 14227767354) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904298930389) (lf 1130525563267301412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424565) (lf 909809593067438102) (lf 3424565) (lf 3424565))) (node (node (lf 88255274378863047984037892) (lf 963880277192015912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 125357748158536) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848296484) (lf 1130517868430622782) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539307) (lf 7453232293481722200100) (lf 3539307) (lf 3539307)))) (node (node (node (lf 109960827576454) (lf 109955995090955) (lf 1071964470836232248) (lf 109960827576454)) (node (lf 1433647) (lf 8486529189186280128556) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 15301738596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 6272640657369000624136) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1117019160754192486) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 7822338321638029361206) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470535) (lf 1130512368188047382) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 8781442889593360089100) (lf 3293455) (lf 3293455))) (node (node (lf 14832345229) (lf 864785690750451752) (lf 14832345229) (lf 14832345229)) (node (lf 12953567408) (lf 8412616123096857378880) (lf 12953567408) (lf 12953567408)) (node (lf 14832804045) (lf 1130517866820010022) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 7674755344256643710998) (lf 3195205) (lf 3195205))) (node (node (lf 30239724216359) (lf 13690830888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1035940071998275660) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130522267014070342) (lf 16577847527) (lf 16577847527)) (node (lf 3383707) (lf 7674737337554715590692) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p37738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e39787370d9e1b74370878d236d1b5e36b91e38df6031a8f0c0c70dee1bec36786d70dc21e248dbd1b700e9477e06383e70df647763f68788a3b71cdc3e0878ca3b3017402f8d76a3af06cc12751d58372081a8e9cdad23a317cc8e7c38b07d945ce046917296eb08dc5ba51cd8be60f9a8e5c29f049d472628d85a0a38f124424a91bb9b5e44046d6513d8c4a0e2c2b7844c99af440470140bb8176466c0fc8cd71b1e0e0c69583630622050c6794cd78176466c15180650d6e44f41c1836306ce0c44066819b0302335c8dd8cf92362471a8ddc255237633b4675837902ee24ba8ddc143236246ea8e1cd1b2202347266bccd71992050c66250e5808e4392161c2c3018d46e604f82bf0eab1bbc3fd8754a363011403b513d9b460e0c69683630622050c67a40bb81760a8c8d8913d0346067c8dc51bb828e32528dcd1b9070606fc03282152376181c8e151c79a62050465351c581da0de48af51c38cfe19d429389d9142a470c8e2850319da0de467c51c59a6e0de46e251c39a7e0de46ea51c18e0646fe3f686faa373013403291bb00ee46e48df8c950286329a8dfc22f237b050469851bb9a5a33d40a18da2a27b0a8c89e42c38dfe0b0c3acc6dd0eb146e667c822f192146de00383e6a36b189468051b3810e02246884a7b81e203a465c40bb854602ec89e46d39a26063467a40bb80ca03340cf86d3017645b48d946d380ca33bc693814122da326205dc19f019a02ec6968cf50282328c021806500ed02ee8c682a3011a46b453d81b70336067c0d181830d6a09dc12980bb07060d8c17c91b48177023405d80ed01e21b4c69d91731a7146d61468089236a342c6768d3f0202016c24b86d3018e34e437d91010dae34dc3818503026146d61468089236a1d4c36786f7236e0de453351b799f2375402d8497018d46d6146808d057e0b041bc865b19f2373402d86d322e6372253dc19f19e634ac0a18d8e8da70a3404484910c4a29ec120873f0da61be406380ed1a1615bc69f51b3a366328c1168da2a36708ac1148ca6a363033489e51af846e27028d6c1c7049d46ae0db808908e211a46fa8e1300820e2400951a9808601ea87ec2f906da43f28d3c51d02714696141805d018e457c37d836d0dae0d8c39982f9040945e68bc872ea3470a8c18d50fd857e43f410251a18ff21cba8cfc051221546763fd870ca3371ad413c827d01220a7c8cb519984fa465e0e0824ea1b71164880846b08d2381c6fa8e1900be121c1c384012326387c2ce85a10b4613d486d51958ff21e128c9c48700be064406386f70df61b3c36b879b0f1212942c483e4a3231c348c7c7fb0df146366eb8d41231a067c0a18d08a31b35048c38dd7029a330c022913f00ed45c68b886fe82df023c0b75159a2b205dc0468ce8a3170d8c8c4c36b05320e0a8c3c6810cea018c032831b22a1461606682caa3070504684518181e601da8bfc19b226145f60818136a2f71f8439a51798ff21b828bbc459088d45d63ff87e883f302440fc517388d2114a8b8c20522df1b7439b516d808601da3ebc7fd0fad45ae0828172a2d30a6407a82cea2cf1cdc06386dd0dfd07e614f824a83e707cc00d81f8a2cb10bc8a15161811e45828b1c1b9040945860858172a2bf0afc8aec0c70ea61fe437b515b81e20afc3a986cf0dee031c242848722a545660ba817719d2455e02580b0a2ab124c24791539c0e4404709515181aa035c1b5514f819a4536067836aa29701948a4c2a3228f06fc1095145833e04da8a1c06100f9450603282a3037e085289fc0cf01f244f61c18366a2771ad433e866d008e01242f75139803a00c40f8513786ca2a3a89ac0f300f544ce07c82cea263023c0b943658d822a321b1c36501b20d8a890c68f078615fc27946b3a2421db20e5c68f0aaa1aca0e4c1c903961a22054c0a9090544be0af8178a25b1fc43aec7fd0eb9141634c83e10a0944ae35191298d161aca893d0f50065449615d8a80a24701340fa47678ffe1d9a890c7ff0eb5447e26284dc860f04bc18347b58e2e1ea63f987a88e2b1ed43ff8714a23b1ffc3da511b8afa06023d8c7ff0f61445e88b8688a2331c5c3afc7f30ebd15ce2648572a22f00b401785d2a22b160c0548180a2271a7429b812f0a0d091e14f8246a2230a74124510f8a5a130c26d510d803200bc1e9510b80c203e403b510980c2441e21c807ca20b0bd40838120a2070e5c228510181260e5c22b50ff824200b40fb50fd8e5e1fe43a950fb8fc21c1287cc3f721ef17ec3028688a1eb070c0e28688a1e7019c1fa50f18126115a877c43500f143b62bd847ea1d7018403b47bd8ff21ef2874c1030245439e2bd8482a1cb018421b807aa1c718cc35f50e18c46187434f86b2a1bf018407c807aa1bb0184218807aa1b70f9486cc4a521af1e1486ac7f90f35149614d865288a3024c228451f8a4a19e428f50d38d6e16fa868c4bf019a1672867ccb50ade32fa866c0930722433220bc067082e0e3c1fb442b80c203ec2158078a19b119422850cb89aa135c343867105ee43260f781e70065431e2c186bea18b0a8412550c38fe21f1e3fe87c6a18319fc3388633217f15ec35f50bd888215da85dc4b501b542e626884d3006518f631d863d018d42de0e3829d04350d062c484c90ae10cb6196834113692fe624f84a317f1) (ReplayFast.packedGroup 6 0xdcc44e92eda2c233b40cd8cfb06e6067468392e30306457c128925b19e608dc5a452eba2c2067468392e3033633ec1478ced01ce055c2c5818301b2034402c92e7018e1bdc3fc86ed24ae331401b810502e205d4050809f08b20944229925b1a0233cc3128a94a5d30db412882caa5cf02240428cf325cb4af466252e3891e124c680910119fd4b860cd830325b94b7e0cd92dd828234ca96dc48f018d4b666d2830319e94b1614481b901121bf439a80c7041a17c4320865522aa387a8cbc29924b9353e340867500e601bc1a292c5044a08846a78da3232e035c06c8299062e46f48be8cf8a5af49b45a351979a7a363c1448089232e34c28c7c013018e463c36847458f821d128cbc0590d0219d40a0814f19f249fc6e8810300c606149668dd5232e04e409d819f062d465e27a85131b8a124c06386fb0fda1e241f585f10be619346eb4d4b9a9636340489196a5ab040c96652d38ee61ddc3f687c10e661bfc10680c70be2125c2929154a5974b2c6924d3d838234f2968c2950ca14b3e22b8d58a59b018c0d0850f02714b2e1a58d9e8f031fb43c052c9838209e2963c2951ac94b161a28d6ca58710b41e9478f8ef21e3a960c1411a514afe0c28d28a57b0234132824aa3d747ac06352bb8df2031a8c8c34b018e46440b250d5818e12ac86a86f6a57336341a58da4a56f02449474d3d8122098c1264d059a7a34128a2c10300c6451295ac34b02c94ace07380df1a5a349c8fa8cc8a563487c37852af869608fa952c06510dd4a06044823ea35b4a1c0634bad852e0b2c066923e8e470a54127458b80b225d48b0808f0eda0be451e86810cea2eb41b692a501b2060c0cd819d063e46b40378c5d12164abc0a092811a0e33cc082828b02e20d6c0ba87770f821bfc39180c70b1606c2957c059011e34cc69f8d2b05160d6c082877702e21f040ba92ad8dfe1bcc0638489091e124c9138d38a55719446a052a5a47e25d25d6c97522c21db4340867506320c6c0cd82a306cd25d651e92a51a2625d4649822f1a2925d668592a51a261adc030804500ee460406780fb0302194468f8d250cb625d40d3838317594aa630182a50c994a9e67581491a414a9695092a380c249d2950cc93253f345494ec14d1a154a6e07a929984da0b3a92cd25919d54a5e3d187790de94a561b380cd05a14a4e3a287c10de54a4607a826d059547d604680f504da47d236ec6dd0f454a3e0e3829d049d4a363a280130f821b6a944c29704251cf63b087e70e794a1e3f086fc9a7b34f4676814f192134f60a48145192934166828d3d028232f2942c6b70b7219d433f852119e234a46c28d8309f6169c61a527d80c2011403b80f906fd49660a08d0aa4a3033406a91b0a2930a6c3284a958ca23422437c297228d1db63b6926d24de0d4c1be476d8eda4a244378a3d0cda1a0492c8a9505ee4a1c0289249229249446878d13044e442c64952598eda28f419c927c8edb4a2494292591a2d0d3e16b834f0eda1ffc3ad82eca517498c6455289947a0cbc943d27d1b7d4a161b68363147a0cfc6df52838dfe031a940cd1722c233ea93fccf922c234523d3c7fd0f4d49f69248d14a4f70b5c176527985ae0d3a93bcca924eb03e48d8527388ae3772938c24f1b2149b61b6926d16f149be5a3926d96720d545d8526b8d923222934c2450e821fb43999267a3aa49962f8864aa4c71b04644526185ae0baa92fcddd0922379292dc08f24b549760cd836aa4b70934125802d01b244c292cd1610d0219d418c837d15d945860cc9160a4af023c082817d02e1494e929898ea4ab34443128d1ca4a70aac92280bb231a49541118229045e351464e913f21ca494c6bf52558556491405d918d1ada08741128d4f194e495489fc0cd227d49568728dcd24a7196c54652519a1e088c68a50cfa19e324a927c6030c994936281924b8202470290bc493091e485a924c10522fd455e06680d122ad491e9158d2aa48b0a9c3285243a47e483a920cd39030e340291fc1052261483e9078ceb030a33b291ec1831a5606140c38d1122c233ca91dc2412443031c8c7873ea41b48849068ccea213011c884523980c203ec21b807ea46f01848808e0b01f648d6211807ea26b1254248848b00c2484c8db8cdf1c16108c0219134a46705046805231a20248be0a08cfea45b365c8808d94a457050467951a5837246948d78a3ca453024414f824b049e09440d991a4a44f114c9098459006e0282912c1b90be60832911c05d22c6082c2f98d94a443096412a8d46a43f1fb4372521d80c645f290dccb5220232c2883c061008a441a90cc491092a485e6bd91011aed470602d80c7238204c290ac7ff0ed929ee07480e314f645cc6475213812644042298cdd08d237ea908c0ed01d23252907c187031a342a906c2531995482e6bd85f31bed1d563aa80a2a4131fec377520798be2dec11b816122bb457416052059afe45cc666520385f2458a900cd0f1a3a17cc8808d1aa3ff37ec8e48e14a3fb33748e48ce4a3f717648bac66922ea1f128fcc63918b947de07b91f5809a02c28f9c42323cd1cc6044805d03724754120873123e31fec39f51bfa37e1cca8f7c05d23a947b60c28177018e02848f5c6f70ff21bb28f4c08d008602c28f3c06323cb011403c51b7892212546fb46df8f1e1b7606386df0e01)) (q (ReplayFast.packedGroup 6 0x2a568b382068c8301ac06c8a9500d633c4144863d1a0e4b8c10d8ceb0c82340439ac56f0e0f189462e4641843633ac043818301a20164880845719fe0e141c885f319fa10141f387890fda1bec06380e719d918f6035821b0d0219d40d181a1063e33ec6758cf10c7a08941108cf519de34f4679834b0c820804572464180d60684678863d044a33d4981821b19d6068c67d822119de34f4679834b0de6021c1478ced01ce060c02c87070c822dda383cd090cfa19d41228b730e7e183c3fd91010df2340424880c68c8319f433a8d090c1e18948808d008c7b01ac0d08cf1034633ec67686810cea0c7c06c863d24da4c2454a86f3043633ac043828f01ce060c02c86410e6e1f0437f80c7088612549188d008c830a3c1028355138118f603581a119e21bcc10d8ceb010e068c67d828f19da039c3408675063e060c06c80590c7a081c2f886410caa33d468485f319fe44046808491018e1bdc37c87f90ff61bb439f873519e60d2c31282448c831bcc10d8ceb010e33ec0c182ab06fe49bc9818d090c821b6a379c0d901a206cc0dc824f19e518f602c806b0342068c67d821b19d633c467680e70e0e021c14786810cea0c7c0c180d90e6e1cbc3e087f90dfe1d4c37992d906fe0b14937863d15291bce0d0806b043633ac67881a319f60a3c0c187370f821ccc3f687730de61cd4679834b06b11cd610d81a119d6021c67680e701b2034412592bd04a24bf46624707810e0a3c0c180d901a2475c39b87330f821fb437f8773018e0d5c1a58cf3049e00c422b8d0109222a52035c18301b20164340867502560504960870700d60d4c1478303063e4c4498992ab01be4b1439a92f519921ccc95e87ed1a561dcc98252c586a604ac10d81a4a557060c181828f26224c4c04380d900b24bd439b87c10dfe031c9558aed89221254962473586064c4c1a9837f17361cd457652f3a5e6031a989c21b1a154c4610d8d0b044208941818d2d25d64c361a58ae4a56718946c846db8522016407480c70dee1bec3fc87ed0ea61ccc16282070c722ec2035c0d9028245ec69f92c125661b6c10d8d0b00d60bfc69852b3844e34c2383c14104364c348bd87071a1545ee0d18d328e0f0db49608141019a03649888141261a34fc1b687071a651fae1fb83ff00e91c463fe87eb0cd11c1e960814101b20d8c17c806b0db70a44955406b80b204048bd8d390ade123c043812b0306035403492f50e6e1f0437f86db0e0e1c44063813102ce4844075806b1a0a13d428181751a7634dc959841f036a0fd41c28012a2f7060c06c80d12202115c69b80310a06093c0988d2b0e0a0a248bd9162a61b0db496081410256086c340867506a60c0c18f8b2124da4c3468587351372033406c822505a236e239ac303051e04ac03487351a094c3e128823e8e6b04040438183019a036402c930f1a6e4c5469d85b30b3213d409887050fc21cd498953158306033406c805901d6121c06386fb0fda1ccc989d2f5262308941688d2ca61f021c0c180592202143469c8599088611042d185b31a7603ac06386f70df61fe43f6879b0e66129403992f4a61b0d4c095821b0b0e0692985c41f097d4c26590930786aa2db2982c34b06ad4c0e06c8650a4e3036406881b3037249c2980c4f50b46166297ec03725f94bfe2f88654a5fb05dc04f51bd9b3e34f46b1421b8436051c8de52fb85160a046d252f981b212342488e031c3e182e3058654a5cf0a4c6cf52df86e60b12433d2b710ce351a8a3c1411a71219e06c80d5228d086e43381570b1606740cd9161030601646788ced19f6341c95b80e725c633cc044828b018e1bec3f6878925be0be410d8d010c4a4b9a10dc0d901aa034402c910108ae33fc01883850722086c67e85f125ef10141f352ed8be2085296fd161033a341c971819b19f6219c67892b719e60a2c67680e70306016404480c70dfa1f843ba92df19ea0dcc1ad52e7a532342296fd161033a341c971819b19f6219c67892b719e60a2c67680e70306016404480c70dfa1f843ba92dea5c316ac25552df8306033406c835b255b0db4168529981b2493a433c1570b1606740cd91610306036406880590d0219d40fd831f25c24a646768cfb1a0e039c14792e310ce4b9c92b80c7198a1bdc37d80370ff21fb4376873323ae08846778d3d19e604140b88175013e08dc57251d781b203448b1820523ae33ca433d16103364a6467d828f19da039c97086810cea07ec18f81570b1601641bf8cf5044a0dcc43392eca53301a494c92ad01ce484469652ada5324ab411281411a594ab6970819d0306034402c92df051e050469f9257020a33240b8808502ea4bd439b87c125594bd606c80d122c608148eb8d2aa5a7050469f5155892e455294cd29925c245840cd86810cea07ec18f89b8a37f46fc10552c59a72440469b529981b20334168822125324b840ce818301b2034402c836d25be0a3c96292f51a8e357c95e824f199606cc04292d306b54bd60ce8d3d1b3a34f40c180cd01b20b3c328826d1b3e333c24b8085018e0d6c979c6fd25e31f843ba52eb9a5634f46935299819a036407380df1a4e4a6466452c5851e4b840ab858b033a060c06c8059258a1f843ba835aa5c34b8497552ef819a036416852eb82ae162c0cd916100b233b467d80e7051e4bac1bf92d9044a) (q (ReplayFast.packedGroup 6 0xd5a98fc36d05954c7603592b704364c6e2c59319a4aa349298bc625089916b691585ad1b3948ae03592b72455259e2b78966a5cf0a2c9735313a5324b8c10d806b256e46cc0c180d901aa034402c845308ae11948b984592626367c6c9829325da031a989d299043601ac95b91b30306036406a80590516031c9768d1919b600dc8f68d34a5db1bec3f68789070a00c402c840525da0f9a94cd2e3092a124c70f81a12307460c6a051e188ae365a86ac5ab21a918ee035863b23c2369494c80baa3c301ac31d91e1238e4a646de494182ee2502988c62516f14b3e145834b001e00440b584450489478610d806b256e46cc31d8d8d0516060c02c80c70dfa1f843ba821b0c76344c035818301b203540688d2d23c236e40d0814119e9478695b8d8d05160d2c5b6835d0ade0be46d784570062084a31dc06b253218ea8adc05923c118ee31d806b017634cc8ad806b256e02ec31d821b1a1634ac1bf927386962d228adc06b0c7602ec1ba8d329baf4404707486780d64adc6c8821b2366034402c8039036e004c12083850c4a49ca31dc06b01b2194405d931100d6036432880bb06fe4c4c98a92b7258a086c8d9818300b21ad498b863b1a4a367c9658a5716862d1c13c886722be456c2218e1922e6384a433c22f1bad18ee10d806b256e46cc0c180d901aa034402c863b22be08ac98c821310ce49bc01881bf0c4a4b3a98cc21b00d64adc8d9818300b218ec06386fd0fc21dd417c835aa62f086c03592b72366060c02c8de50c76457c1178dbe8c7718ec5d85315856a0adc4ec522b834248aa989c06b01b2194405d837f176a4c461bc83731b7d46de8db8e07091a384a985cde3034233ea97ec6f7018d4bde8b98ddc94af0dcc1a58a56a5c74a6403552c5a5f60a146c8406b81b219440354b45869616ac5a251cda36634440dc8a94a387123c24991c28de718046d646db86962d92036c48f092637748808dda80d701ac0cf806d0c7b18f414882931add18f66c4828f1bc901b60368d41029a375a036c6f300d6067c31e821b00da36146f18d230db636741a591cd0922125466bccd71c1d473636d8d9d0372086c69180870306034402c80c70df21bec3fd87ed0e7e1e2412286251c1e440422b8e03070a0e442f992f71be11b6e10d8d23010e060c06c80d501a2016412780310366070422b8d5f1c1e088401c8491152a031c2f885f30dee380c3fc87ea80db1bcc035819f0306016424b92c506fe01b49718087018e1bec3f68789239a1b6c6948d6f1af64b946b452f586e62e6a36dc0d925ea1b6c11282211a954bd60cf837f01b203440d981b524e2093c6a58d2b1b2e4b961b9856f17351b6e24b818300b2021c06386fd0fc21efc37d87ed0e66067c1bf8a95040a17cc17c92f525ca1b6c69c856f26114bd62f884970306036406a80d11bba376c6c8856f049e00c41fe84f50b294b9636d837325ca4c2236dc087092e2e6c36d92e58ade36ba971c06b033e0dfc24b821b030603640688d0f1a2e342c6898d11044a0dcc127889d03661b6a036c06b033e4b141bf84970436060c044806d1a1e345c6858d13037208941b986daa58b125c379821b0306034402c92c50b16343c97191b31a22495406386252202115c37d92011a360e141c887ed1a321e2497b52e38436060c06c80d501a2016412792bd1a7a00c40d98cc71a1a021401b8221018e2a5437b85f10be61fe468d87eb8dc21faa962c4970de601ac0c180d901aa034402c8087018e1bec37e87ed0fc21e2439987bf00da47349628d291a7234ac975856f049e08842ca802d25ea13d417c813aa58b125c379818300b2021c06386fb0fda1e2403691cd0dfa1f843df86f70ff21bb406c80d1258a4b8c2b78d9704964af412892fd19bd4b8e0c180cd0b22168c2d385ab25c636546cd930b1b314b8e10d80d90d6e4af40c081a912cd4b1624b86f30306016404380c70df61fb43c4806d239a1bf43f087bf0cfa19d41ee860f258a35ec2d6c56f0b5a1642962c4970306016404380c70df61fb439986f70ff21bb406c80d10be64aac127824b257a34f40d98251040e088497e8ccaa557365c2b78c58a39b036406880590876115c01883850722093c6c98d65246248b2036c4970de6060c02c8087018e1bf43f087750df61fb439987890dee1fe4376806b033e034433e86750e6a440422984570c1e11641c291cd072212648b992ab258201b466e8177244d4b060438d73199a00ec0bb80a080db021c02c85f323aa0f9c036840523da336a955c0591a5234dc69a92318be64bda8e6c0d100d6067c24b818300b2021c06386fd0fc21dd439a8457070a440437d87ed0f1248c46948d3b1a6e10248e652318c7a01ac35b85bb01a2067c24b818300b2021c06386fd0fc21dd439a845308b2440437b87f90f361bb4918834b06b22ddc5b781ab0b56489c2f98d7ea463377c6ed85ab0812129239ac1830c82475c39a8ddca3af0d2c1bb83588c83190469951678c4a2da2379c06b033e18f410d80d901ce03a406f80eb1a1634cc69f8d411a5a332469d92bd22e634ac320cd39069618942b78b6880d718f4035821b03060364068805919d633c468380870de64b8c3208cf3049e00c40e08cef04424c0c684829122ce2a5407480df25ca33d28b3c0d50cea19fc2f885f319fe0ff41fb84250a41) (ReplayFast.packedGroup 6 0x36549168d2b1b3a111c22c85910b4616ac2d38d991b36107c25c530f830603340688175256a45649858ddb1a6644040bb8ddd19b21894025844b08b202ca985c34b16d945666a08de522b20d2c128816b001a08fa95acd2b1b3a06a42c852998e02031a67ec34b262110f6683856f1a01090e0ad806b01b233f40d181a12356090c91791010c1648cc0a0843ca46734242488d00a45f068491751b5a56e3654305930ea35746ac145828d1bb6182c6f251aba56e36446ca860b25cd090e1218cfd0342068c0ad821b00d64adc8d9818301b2016406386f90ff61c3439f91ab2202182c915923302ca00340808245236a3422919ccfd2456068c2c3834b261634ca915c06b256e48ac69551ab99fe36546ed81012569090e67e81a125324b8c121843d95da3502121c06b256e056c987863b043646cc066805902ee090c2458491242648ca121c177018a05740af915322b233a42428443087a09441368e1916ae090c6b191ab0e824c4e3f686d4a61f48b42488d9ea53333f40d1806b256e4b8c94c92f9a5ce4cc294cccfd03424b8c0af817502b618ec10d806b256e46cc0c180cd01a2016406386f90ff61c3439f87952532455c88092f91a8245ec69c92cf0c4a11241218459013a094405b8cc8a5f3057c0ba81a10c76086c03592b7236605dc0a08cc523ea4c9a8abc1751a6e05dc66e91f522ae4c3c6ab529980d64adc9234cfd99fa4a64969d2d31a0d4a6667e856f245e44049198d38a45f056c9178d3699fb01ac0ad913d256e16b410d91b3030601640cf8cdb06960a2c0638cfd0df21fec386873f02ca003411f8251043601ac95b91b30306016406386fd0fc21dd431d80cd01b24c7c1ac513d81b219448aa8e0325f2375a67ec17500d64adc0ad85ad033e336c145834b043646cc0c18059018e1be437e87fb0fc21cfc3ba92e319fa380c70f8d3f220205dc7078ce50c4a455c128824299fb336c145834b0ade454c1ac81a71a6e44043204cdb9bb6378c880856f1bb916b6916856f1b39056e10d806b256e46cc0c1805925c64a640ad8d251a22336c14680c682b7056c67e8b6c82b7056c89e85ad25324b8c10d806b256e46cc0c1805919fa4c4c063933307ba19d433f8527034a4cac8c65313a27a086c03592b72366060c37c87fb0e1a059c080931319d933f689e85ad25324b8c10d806b256e46cc0c1805919fa031c997933383464cc66c8828d1bc94cbe03592b704360694996d18d051a491a67ec5ad19fa161c0d1917b261705049854cfda27a4ba40a0913d253201ac06c80d501a2341c2b78d0108ae4bb41c88cfca27b16b494c92e3043601ac95b91b303060164095819f261636446f2828d018e1be43fd8795265a44f46ee532d843601ac95b91b32532060c02c85ad25c637946c8828d018e036406a80d110cf115c97683911bb1056e0ad8866a6570a346798d9d0a0630c2433c8672653067c990d2e902824c4e0a68cf8a5d334c40a38cec90cf05d42d6929925c618ec10d806b256e46cc0c180591b223794699828d02ee031c66c86f923ea455c3fd8d5104a21b4439f88668b5b4a64971821b00d64adc8d9818300b24b9c06385ad19b74a64971806b0436036406a80d1263a115c97683911a3116b62d6821b00d64adc8d992990306016497192e7018e1bf43f087bf19b6366469592e9245636742d5859099b7336c10d806b256e46cc94c818300b24b8c97380c70df21fec39f870d0c76033406c834b02ca003411f8251059d4ba62d6821b00d64adc8d992990306016497192e7018e1bdc3fc879b01a236646958409245636742b785ab1b2e1294956c45908a5336e97481750b5a086c03592b723664a640c1805925c64b9c06386fd0fc21dd437c87fb0e7e1c3431d80cd01a24ca41a592ad02d64c4c007800d19b608fc12880b126421024671532982ea16b410d806b256e46cc94c818300b24b8c97380c70dee1fe43cd80cd01a23664695840902ee333c02580b308b206a4252532588b21292974c06b256e086c8d992e325ce4a640c18059018e1be43fd873f02be18ec37e87e10eea4ab4989817525d2068410d806b256e46cc9938141199234ac9928d26a64f33cc6628cef264b455c987c1b7261d4c4e0bb8d2b1a4e06dc12b823ea5d318ec9719299043601ac95b91b30306016497380c70dfa1f843ba815f255a05d41a981a5262605dc33686810206336c17b812099b701ac95b92e325ce4a6431d821b2366060c06680d901aa014c0258ccf25d2336a989c06b256e4b8c9738353253218ec10d91b30306033406c80d501a235046958d3f25d2190469a839108ad4ab603592b725ce060c06680d901aa06fc95645ad843601ac95b91b32532060c02c92e325ce031c37e87e10f7e4c4c98e93251b2e16b46955325a5c64c4c98e821b00d64adc8d992990306016497380c70df21fec39f834b264e08fc1289324a64f4b8c989931d0696086c03592b723664a640c1805925ce031c37e87e10eea18ec06680d901aa06cc95b92e7255b084c17c92ad06ad4c9631d9323819a03641675321843601ac95b91b32532060c02c92e325ce031c37e87e10eea1bec3f687890c76033406c80d507ce17c410c82cb05f20db41ab52e980b2031c37e87e10eea1bec3f687890df21fec39f8405070e0f9c2f88215043206cc17c823f25d2)))) (q (q (ReplayFast.packedGroup 6 0x4c3a99ec0e71a714cc61b98d38a63b384c33e8675266149a600f856f1c2645540c880870fd603a406f8daf257a337a10dc01f0ade45540c8808700b2382c075926904fe031c37e87e10eea4c746cb821b1bba0a8c14c933b9af636bc99cc22523494cc6307920b16ed4c768aa80870322382c075805904fe031c37b87f90ea6034c709829f251e0a546ee8d7b1b5e196c112931ca4d315bc70580eb003e384c8aa8191010e01ac02c87eb1b2e0a3406386fb0dfa1fb43f087330eea056c9348ddd0daa0daa934c34b23af382c35b85bb1a721d062d58b6e82b70a340358d7b02b637741b582f90e81056e146819102b51fae02c8091251e093c6bd8023006206cc0e082911ab2031c11080390dee2a543fc85f10fd6482a36ac3110da91d0602c9163044e372210dc56f1c260644146856f02b7475c69c401f810e016400f821b24d2024c88092e308ae380c6ce83911be200ec202815b1c2a45cc67280df0ca209fc14d82a51b72361412a81b9044a08fc03a921f0e81056e043805901d6121c328827f05360a941538db91b0a378c112818f02b549a610d801f010e0164707865104fe0a6c15282a7054236e46c28de31b3a03a40dc8225031e4cc42219268a66301649934465890a01641c58464a6570164232c40907cd086e04381910ade1944069827f05360a9415382a104364cac6c88cdb1bba3694229846508ae03a41c29265266d4cae10d84990ca20a84152829b04fe034c2b78191003e021c998910108a645cc2328457070a4cbc99a80590c9617c499b8d77265636b299bc05909261b5c999533581d2037c669533380b21e2439983e7080a35cc6d481b9044a081a997c56f0322021c02c80bf1b1a48b46b28d9301be00dc2498225265d4cc615082a5053609fc02c8d971b5e35ec995c2250372192c2f882070e661fb45bd87410ee608fc15b835884371944153827f01a615bc10d8cdb1bba377c994c45308ae11641c2922a84371944152829b04fe034c2b78191010e086c994910108a6115c22c838507224994995532f880a056e0ad80c6a65b1e6c253532b8322021c9958d7f1b6637ec6f5822501d2124c8adc40522b54cae0c8808700b203ac244922b1aee36b40dc822515294ca602c8e0b1b5e35ec075848903720894993d26515294c761ba82c48437194415080d70ade064410d52e98122093c01192e8a61f36bc6cb83530d6a03dc69c837f19be09e497bc25514ad4ba635a80910496093c06d81c125d14b4e24480eb00b21024255858907d51bbe1f2823989ea04e210dc21b2459007e11c92d302be05840438059003e1bbc24c865104fe0a6c15382a1048636440368da501be00dc12a928da3d6027a8c9c02501b51bbe00f80870d6e1ad4377809308a6115c22c83850722120c04a865104fe0a9c121919319b5478612992528ddf15bc11c86d5a28e10f200fc56f06964a34011801f004a035c12791e0847308e436a92451bc51b561a591591b3908e6031928d0472491466d423980c64a342b7816302be0584043805909264bdc9878499248a090c6ee80df006e024c229845708b20e1405086f10dde1fb43fd86d50df2004c11c80c6a61f05842b78063251a124c97b80870d6e1ad4987809308a6115c22c83850722120c04a865104fe0a9c9158242a61f01ac02c8ddd1c160a9c075836b1b920be41888d7b051245c60dc822722e2031a97bd159248a3642946c34b251a45642d652e981ee09f2971c09105424b76127803108ad4a361a581610437124c2b7808700b2086c24c91591b2e34ac05f809308a6039c01b845923da48be13f8650a2b30a84328421b892615bc043806b0d6e1ad410d809308a6115c22c8031070a0e44241809522b248ac05f82a1049d48ae043919381d610248c9515984fe0a1406d824f01ea363210dc0591a72365c70580e701224a3c150824f081235ec0e0828f1ab2031c110803902b71bec90f807480d7036410d815b01be03ac0358cc71a3e45cc328931c9a6b387c2818d0896af33948b98e148c8333a48b98e188487378c6ef8cd90ade4bda05fcd9d199e36642b791731b2d01ae0ad80e700d6067c974406b82b6039c06f8cc901d634ec8b98d3900d64adc69593031a82189469980bf06960e245b48d35087e11c45ab40bf82b6039c06f8cc901d634ec8b98d3900d64adc69593031a8218940748d2d017e086c8d980d50d0219d46998641069634fc0d08ced0202090c693831910dd090e02c8039036e4a34122415b80d6086c06c815b0486346c880860b263944f63838ddc8c770d2c0b542438486056c10d806b256e46cc0c180d900b244f40d181a123564b8c31d922f220248ac96e870d0ff61be48ac80c6a5bb059c0b48101069633ea31dd2e3227a068c121815b261e18ec8ab910122b34c2c92f51579c0e34dc8db848b02ee484a31dd30f25c60364035815b227a068c8d581a1048618ec10d92b72366060c0668059018e1be43fd870d0e7e1e548ac915722024c9c080816b06964b72993ccfb1a024b3c98b51579bb60d2c8ab530fa45644f60ad806b256e0364971913d2356067c996513da5c601ac0ad913d0486086c95b91b30306016406393290dfa1f843df86f90ff61e5439f870d2366060c066930f02d2059c007931f0696376c6f29101262e377298fc6fd0fc21efc37c87fb0f2a) (ReplayFast.packedGroup 6 0x1fe43cd86fb0fda1e2404984090cae115625584a70b1211641f2838508a90d660c88087069621bc14b9329012621bc22b8391070a00c414b828b046644048aa80590d6a031c3b986f70df61bf437f87f90fda1f843e0879b0f121dd43f192c106ba0d64918917304f2297c987864925a60adc6d6530f85f201942f88216a5a7016432483e7056e10146d4486f90de01bc4e0486f8516019411991010126455403580590d6a031c37b86fb0dfa1fe43f687e10f361e243ba886f0ee60d64960923122e6433413c845301b62dec52f84b1056e36a45a984051b5948c69188db2a5832de4880809322aa01645bd86390cb636b42049269a6560fac1c28589264a11523b9d1550516016406386fd0fc21dd43b98dbca4632dec15d89c0a4570954956917c90df455402c80c70dfa1f843ba835d06b20be41b680650d6a0b4407a886f04f60b32902c03900e9456e1c2845682c702fc0ad801f22b6058c90280e901be03ac1218299261d481600f815b017e456c0b1821b0126115c1c8838504fe44048aa8191010e016406386f70df61fe43f686e10f12481414c9335266e17cc6b48d731ada00ec202822f00e9481600f821b00b2336c6b792311bb1058e13f8675220219f430791550322021c02c834b02c6031c06f80eb242619045bb85f32409058e13f86750cfa183c0c892690dfa1f843ba86750cfa183c0b18d88a2b7056c035915b01ce03a4075930f240f379469d515b817e007c8ad821b051a056c880809322aa06440438059018e1bdc37d87f90fda1bb4399932f266a481c9159173219a114c22b8459070a4ccc2f992c11a51481e8aa80870322086c1468059018e1bec3f687890dee1fe43cd92070be6195c969520784360a3404380591ad2196c6b68c89045e481a99acddb1aee4ce46d6532f803e45540438191017e456c10d828d00b2031c37d87ed0e661bdc3fc879b0cea056c880867d0c1e01ac35b8de5266a4cbc5bb8b790c724cec3a0cd370b761d0299dc4090be64b84694532f810e06441468059018e057c9979330a66b48ac6fd532f8dee1fe438e806b265e488e91185ab1a6d4cc6694814d1ad94cbe37f87c10fc60a342f9933a9bcb024c6f2522b851a01ac02c8d7f1bbe06e42f9836b05f20832911cddb06ce0db40d88d36a2b7007c33a815b220219f430780bf0322021c1a5926922b5464e1c880f50905456e8ad80df01d619028adcd89051619d4880867d0c1e455402c80c70dfa1f843ba81629bcb03f4448d19308ad058e5bb835d0402270205fc06b017e058c95b8d9105460dac188924682c7007c05f821b02b6024c8aa8191010e058c448827f053e0a5422b8cdb1ade36941c885f301d208948ad8dd89123058c0ad86d781264b7210dd18d1bc9058e05f815b2202007c8aa8191010e01646cf8d651b220a4410d93310dae058a10dc01f1b3e359414880bf1b2216b40ad80930532114c22b8459070a0e44915932e82c71ccc148806b06d60be491182271b1d02fe0ad8093003e45540c8808700b21ad40b1827f08a6115c22c8031003a0e141c8821b256e0a5c2d68d931b1a48ac01d840501d202fc06380950dee09e43fc86ed0efa028c1d8920d0baa07d210dc15b0126058c22b803104fe086c14a824d11224ca607480eb261f4cd48b98db29123094400f867502b6440433e860f0126115c1c8845322aa06440438059018e1bdc3fc86e125da224424c917324d2021c02c80c70dee1fe4376809308a611640af80a5244e333466985f30da9224635b86b5090602bc9878890a5db01646c48e071b7a37d4112803b080a01d210dc15b0126058c22b838508a6116413f801f0b5a367c915821b01be02fa0b1c15b0126007c8aa8191010e0164998816300ca4adc2d692e7018e4ca48668d9325da115a994d2b725ce024c9948d98a677195c3245331812601ac06e80df01d602fc127802301b5058e00f83530c7a056c04991550322021c02c80c70dee1fe4376816325ba086a987c15f24d32de45bb863916f545f601b80a2912325ec4bc863912e5086e00f9155010e06441a9863d00b2031c37f87c10fc61bdc3fc86ed0cea056c880867d0c1e024c2d68d650be62ddc324815f0cae02fc01b92ad0141058e049808700d6367c125824f04a200c40e084551ac6116486d8039014633a20adc56f003e45540c8808702b6058c6cb821b1bba0a8c14c933d2675086e2b781631b2e056c13f801f22aa064404380590696086c14b8daf01d2031c37e87e10eea1dce1ba83588437007c2b781631b2e0d2c0ad827f01ae45540c8808700d601646bd81b90436031c3b982f9060645f421e477380b20d743b987ed0e6601bc102421b8ade35ec1a581910dfa1f843ba87bf06ba0d6417c8303087a1b2c2c9820389ea04f20b1c15b04fe007c2b791550322021c02c829f052a37746d780e9018e1bf43f0877502c64cc41ac4163803e4554043819102b609fc02c856f052a36bc07480c70df21fec36886f70ff21b84069928f1af6089470980d70436058c36a85f12416105c6f4842100760fec1fb807509ea0e1420880131c1a080c28991c108791b5606386ff0f821f8c32c864882b7086c00f856f1c2645540c8808700d601649348d97051a22446ee836b267a031c37d86fd0fda1f8439987750daa056a448cd970696224c44880db01fa)) (q (ReplayFast.packedGroup 6 0x1c3400f806b259e222c15285a10b3a13d41f2840b08120dd23aad147017e0a2c043818f00b2031c37d87ed0e661d547098d7b1b5e252e11292668eab02fc1458087031e016406386fb0fda1e2437c87fb0e7e1c341198353003e01ac967894b0eaa168415484f524ca0fb2445c0bf0516021c0c78059018e1bec3f687890df21fec39f870d003e01ac967888b0ea9451e8a391491c25451e05f828b010e063c02c80c70df61fb43c486f90ff61cfc386801f00d64b3c4a587550b42167414d84f51c320f942d98d73881638724a5c06b00b2222e20492c08eab01ac02c85a10b3a13d41f283ed081617c432a83759c3216cc70e415b80b210241f29301094902fe0c7801f010e02fc21d80932202114c22b845900620e440ad86d5251e4b8c127824d052a094444591531aee36b46f3848b044a00ec909875506e9222e8808495090e37d432092ed00764ac405146d58126115c1c8806b0b3a114c21d835302ae1adc9168d93092a121c2028d9f1b3245cc32884af199e060414d8d2b06fe05dc6c683731295056e03585a109ea024c22b8391070a0094018910106a601640ad928f25c6093c31e8295018e1bdc37d87f90fda1b843c492ed0daa4af46bb46d580b20f941f684050be635ca0adc09308ae0e1421d8059245a056c3c487ed0df6031c13f865125cd02fe00f806b16ae460c05f91b7092247248a39232817f460c149818f003e021c0358059018e1bec3f68789017e4adc6cb82031b2a472467985a10a1a05246cd4203a56e0e2c0adc06b00b216842ce84f507ca102c204888a817f460c149818f003e4b4c05f815b003e063c0438203058301ac6bb91c919e2168428681491b05080e048829300b2031c37b87f90ea60d4c03586810cea080c06b85a1257a4724286831f261e0894902824d04a20afc160926d0c721b52902c6fb0fda1ccc37b87f90dc2016401881b30382081c10285f106060fdc67783ff24094c3e6db814919e94af604886fb0fda1ccc37b87f90ea60a4c03580591b5a08941ba8251049a00b40d9820505f20c0c09b8cfe86eb0a4c15f83731a6d080e048806b0d6e092c12882030b421674974820b8a1a16fa101c6f70ff21d4c1498dad044a0dd415f415b81220a4c043818f00b2031c37d87ed0e661e2403583dd02b635ec9058daf044a081c10581b300220be4181824f07da340406b820282b7021c02c80c70df61fb43c4806b0716056c2d0859d09ea0f9420584091ab3360c2d98d7e82b70e2c02c80c70df61fb43c4806b257902fe048808700b2031c00f806b052a34f421f824b049e094401181b3017e332c0ad8df699971adc2d0859d01b6143407e85be82b71be43fd86d10dee1fe4376808700b2355c66e803902b502fe0438059018e1be43fd86d10dee1fe43768ccb007235646bd8ccd071602fa6acc0590be6088454a4ccb8df21fec36886f70ff21bb404380591ab2332c1c58037017f02fc04f52d38526021c0c78059018e1bec3f6878900d6365c6b292d31b2a47249878cf2a5a701ac02c838b257b17cc95e83eca307007c5ab806b1c264b4c8db91c923054b4e6cf8091251e36241a9863d031e021c0358059018e1bec3f6878925a6381c8e48d09261f1684080830309ea4702969c06b07164b4c20584091c3a38642d9859ca5a701ac02c92c187ca4af627a85a0a4d31bec3f687331b3e02449478d8906a618f40358059237a0a5411081b5049e0814011802d05f20c0c09b8d0896af4aa403585a1229245c45ab9223239214348ad92319b3605246795223a2fa45646ca517d891a21ba8b8c285051e35a25abc06b2292063c0438059018e1bec3f687890e662d5c8b88d951be20a8497f51718b4213d40c780872392456c6b2877319e5456e15086010ca937c602c8d771b2a36b404882a1049e08940d9820696af01ac2d084f50b3a0164437838b07da0f942f8840b08121954150888b9b3216cc6cd486fa2b2365a3b9c10106064702323c773010e063c1a586468ee7037c0758b568c8f387c14691011c0612540498059018e1bdc3fc86ed0c8e36e43a08e1522e648ac67247418cb62dea323d1010c8e387c7018495051a016406386fb0fda1e24399874100ca1bf43f0877500d60a5c6f28e150ee64cac2f8821905f20d723b9c09322b51d0670f828d1c06125403580590cfa19d46c2860f037217cc106888b07d60be418184f5027a341a323d1011c0610142048df1219a385222ac5f316e510fe14a92bc803f007c6ea814d1a7d0d66043806b00b20a641b58d3f05f206148b88dd48487021c035805901224a3c14f8d85049e0dac14881b303820be46af8221040a1cdc3e086ff018e058e0c28d3e82b745f404f843f017f0574009401f803e01ac0ad80bf02c60d6422a80e701be03ac12182a3240e02ea22ac0bf003e056c0b1835904360a3404991550322021c02c80c70dee1bec37f87f90fda1f04376879b0f121f8c3a080bb1b4a336c22a922b0485115632d84550c8d1d0600f9155010e064405f815b02c60d6410d828d00b2031c37d87ed0f121bdc3fc879b00d60a5c6f2877310de01ac6f291010d6e2de43a084558126016420492230c721152911c40901260164934477380d60a5c6f2808703220a340af877310df481c0a68dcc8ee70a5c02c80c70dee1fe438e910100d6488c02c80c70dee) (q (ReplayFast.packedGroup 6 0x34ca227c159003e01ac2ce85a3017e021c02c84870812113c95b92a9043602ec6c88da5051a196c25587a30ef21c0406381610e81113e204848702b2007c035859d0b46168427a80bf010e01646ac821b1282338c0b080c70eaa113a671c67507ba19f43078ce316ed3566204848700b2194413f82a7054236446b78da5037208945a783e5070a0e2c8788ddc969f1e343e0873724ca081a0acc3dd003e01ac2ce85a1017e021c02c86750cfe05649138297169e481410d91b721b60a3495e80c71bd637746ac8e0a9bd718946f552bd82ae06149078d33240f0c441b54deb87160a5c03284f500d6016435b86f90df61fec3f687950f1211241f283ed08b20ffc20285f1042a006c0148031125a03f42df8deb0aa20f4a86dd2b70b3a168433a867f1b3236446acc5b306d60c442914b4f82b20a5c035801f0b3a489c95b85a109ea02fc04384870ca2086c5a78ddd1b2e0dac1468d3905f20c440c2924b1a012d3e05f8059003e01ac2d084f50b3a168c0ac82970812194410d84870932021c35b838b07ca1e143c487f90fda1e6c37d84a508ba11046ac80c702c22d3c2ab85be9ab34adc1468ccf121a251e07a892c82b302fc00f808700d601648a4821b092a436c95e888b0f121fb437d80c7030a056469c8d33095b0a649034159817e452410d8495010e01ac86d92bd00b2007c44587890fda1bec063815902c206143c287f90dda055c35b843b095a091404a8037014211040c08946911712541ee806b0b4213d42ce80591ab20e141c590f12416222c1f552bd84fe0a34148863d1aca35fc04880fd2427461c06d4d59892a01ac2d084f50b3a01641f283ed081617cc6ac50db817e452410d8495003e01ac2ce85a30b4213d404380590812484c22790db0be64af414692bf018d436e02c801f00d6168427a859d0b4602fc1ee914904361024909844f092a19d433e860f010e436c5bb52bd87ba482c2f9809308ae35940188722889f12541ee86f70df61fe43f6879b0f1212941f283eb08b20e14227920aa427102405f91490436125400f806b0b3a168c2d084f5010e01641c583e50f0a1e243fc87ed0f361bec252844116f2436e0b080c705224cc23aac6fb0fda1e2437b87f90f36102402c838b08ca0f942f984f51ad2166432d875499c717cc3a08d6892830a1c1488d68817f007c03586810cea0d4c05f80dd01ce03a406f80eb1a5a09141a58cc9011a250449692131a7234dc69491c922920c7c6768d4114b30c0c4a4c62515c1250605f80e701be03ac664808d01d234b4122834b01ba01ac49684ad22e634ea496c065052e036a256c3dd0cfa19d48a4860f1a723504694862508a90916695843f19910576671843f1b31056e6cf843f19d102fe00f806b0d6a02fc119834b048a10ec880859d02b6057425692271b5a1b94909809504aa09e452f46e589164aa48a944ad8126007c22b83912202379c035859d0b46114c22c823302ae1adc35a8d77128245246d684ad2426025412a82791a6e06040bb892c895b089401d8059081e01d437287ed0f3e19742564941a20210ec0ab86b722a6122c909809522ae06044a4415d82b6007c12280bf06960a2c24a848702ba4aa4320c09308ae0e441c2802f004a01ac2ce8453069608cc1a986b5229219048b985b3095e09e41bf89411bde2d4452c82b7167d37be20584051bdd250635b8157030236a46698d2d080a2502320c28b010e01ac02c8d7f1b6637ac0dc82250076101403a86e10ff21b34397801322c6040417c81371a050576049801f08ae0e44035859d08a6021c0ab86b71bea436c3208e19080a12bc6a081811281056e00f806b048a16742d185a109ea024c22b8391070a114c22c9101017e0a2c0c7808700b2031c37b86fb0ff21fb4376879b0f12056c6f3803b02ba0b049138dad24da484c12a80a2a4db103c25252278126115c1c8802508a61ad414b8de501b603d4873415d848a024c00f845707224404035859d08a611641c285a109ea02fc1458087031e016406386f70ff21e6c37d87ed0f12056c6f3803b0df21fec36886ed0b4606e43b9801319fe057428792271bfe104c252415b80b2056c1f2840b080a37bc2d98dea848b007c03582450b420dd49368df72392143495e8d008c170a94305526d803e02fc122837506961244221926d25524ac2936c06b06a61a0433a926d229246dc6f48d8923920c0c18f8ae0a4db0d4c03586810cea4b4c8e4831f24da0dfc5a352d386a636b469b837f25830dcc5a3437580d6167424684871c1616cc69c814f1c19091605f801f00d609141ba8cfd1bee472468085a10a1a4af60a48e0c86eb091400f92b125520dd2958c06b0b42381c6f4850d02923872902c2970ca10dd600f806b0b4213d405f828b010e063c1a582c103721dcc6f4837523071bcc3255147a3fe340a379c0590be22a5411286f286eb0a6c1ba4de99c0e47246844773831e021c3b9437586a601ac34086750ca2381c03391c919960c7c684830310c9091605f828b010e063c02c80c70df61fb43c486f90ff61cfc37b87f90f360d2c00f806b06ea33f42d0859d09ea168c44583e507d600441c382451bd218e45a984ab0852382a445c40b081238342d98e0a8eab168c25543758eaa0dd49548e1286eb02fc1458087031e016406386fb0fda1e2437c87fb0e7e) (ReplayFast.packedGroup 6 0x6440b1415d841605746ef80fd003e01ac8a4821b07c6376c03391011bba1c0406d82950e0d1c0604892b311bd0f8e10d8d571add0576105801f00d61a0433a815d07c6452438087eb2202472418f9233256248641818b208fd701ac2ce801f02ae1adc8db8dfb0126114c8b990cd0b6612bc0c08de722ae37fc20889568e0301ac2ce801f02ae0f7424a91b71c32024c2298de5219a16cc25782951bde4b2c5a643e3a292455470f84950922375c925415d831e082c043805902ba452431e80c70df61fb43c483e311160b040ae820b031e021c02c806b229218f406386fb0fda1e241f1888b0b3a168427a858700d21dcc86d914687c701ac2d084f50b3a016470c92b10b6635cc380415d8416007c035815d1afe03f45b688e311ca036c1a592c682bb063c04380590416452431e80c70dfa1f843df86f90ff61e5437b87f90dc2007c1f183dd1b064c2c88083dd00ce063c043806b189a057491682950fd5313670a8d9d01fa31320aec067031e007c035859511ca16442d1815d01b60a546cc8d9b1bc30ffc25f4d9b8b4613d400f80871a9e111c22c84bc82bb055c35b80fd01ea057469d818112cf05dc4b34d4f97aa019c02c8385000e0ff403a86151a9e31826c1c18f010e016406386f90ff61e5439f870d003e3864934915301fa0d2c0dc92cf088e22240b4823f08b202740ba8251016e33a21f1c01f0cfa19d4307924b0db60f8a227c59518b213e41f08d8308662f521f1c01f261649a2105c20b1ade0f8c00f806b0b42452410d844f1aaf19f433a83dd0be6183c62c49318ff61e52105c20b090e122c242914922a5082e1f1849900d61adc2d0859d229218f41058930989b024414a80da926301ac2d084f52292021c0c78059018e1bec3f687890b4a1be43fd87950e7e1c3437b87f90f361b842ce85a31aee381c3b98cff0a1e37fc20984a508b224c46fb8bf38126114a498c01f010e24c422e931719ba10fc6ca45a580b2102438043e38932007c043805907c616a42d28de31ade376c0c88067220237748a4863d0436031c37b86f90ff21fec370870d0f2a46941c280111bc20ffc62645a98912121466b45a5831e0f8c00f808700b2452431e80c70dfa1f843df924b0b524404043818f00b2031c00f85a51aae4c2c37e87e10f7e1be43fd8795031e007c0438bf29aaf0ffc0338087031e01641c28011189b0fdc2f880731529169600f8c4d2616440437e87e10f7e1be43fd8795031e007c04392691aae16445ea85a51b360a543f584470942317a6cdd22d1b36111c20c845b1b25313637c87fb0e1a1bdc3fc86e1031e3132925c67d0cea381c3078c592427317431c8c5ea3f3016406386f70ff21b8403a800515291c1e3838d90a34b4c5c2238d9108ba10fc66c4de1a202377400f808700b21adc35a8385000e003c1c4807502ce376411081751aa2106c2f6805523ea11fc1ea4bf389321adc35a8d570b2212742238bf3245a10fc23f4d579c1e3674223843f08ba33922d4cd850b521642626c01f010e0164003800f00ea05ac0b382210696126435b85bb25d606a46294931831e021c02c8007259e01d46ca82211a7a355a1f1c01f0cfa19d41ee91490c1e0f8c6b7821b0db717cc62c43e3a29218f4243808700b2063c1f180c6889b359421f8ccc87c70164243840907ba452437d87ed0f121c0437c87fb0f2a1c3437b87f90f36063c33a867d0c1e007c36d83e30126114c22b8459070a129c8fc932a87c7126435b85bb0812121c1ee801f010e0f8c995920b0be611346c28d290c724b8236dc4990d6e16ec00f8e1f1a8249a42d586da87c7007c043800f07160f8c0b38d3903523132380c3dd07ca0fac1c2838b21e2482c70940bf831e007c043800f071605ac1a5886e803f01ac05f801f01ba039c07480df1a6634b40acccc905320234909401f9262007c38082a3249e02ea00fc9311bc2056400f806b0b3a168403482970e020dac18891a50b6634128d2c6b7041637ea498cde102b2007c035859d0b0e01a449887012496469486dc5b321b6472468251a5810e01ac6bf8db31bf6451c1129101031a382c24891a524523662925c70102b2007c035859d0b421a0433a89bd053216cc1b5831b0a36436e69b814f1bfd24c605f8931043537ae922821a9bc337849548deb01761c026f5c0bf003e01ac2d0859d02b23784954821b09164adc24c84f5010e1adc14b870106d60be418892bd0b7e14346ca8cff051a492a6f0c49902b2007c035859d0b4202fc35b893104361c044de820b19c735dc6d682250cb629024dec59d0b421adc340867505320dac2df850f063524c6922870182b2007c03585a1017e113e6ed91c90a1a33ec0a48de082b3007c035859d017e05642278701255202ec3aa814f1a651c06227815907ba02fc00f808700b219f433a87010436183c24a888b12821e243f686fb018e06140b08d2d1a5217cc11289bc8e03113c00f806b0b3a02fc6718159089e48bc380848d003e01ac2ce80bf02ae1adc35a865101a60a9c1508ddf1b4a37746c8917308a6336413c81811a6612bc0bb825512611c06227801f00d6167405f870119c7102c92287559bbe16cc6f0470182b2007c03585a109ea021c02c8701018e1bdc37d87f90fda1b843c483e5070a001c1c590f100ea36bc1128d7a8e0302fc0c28651054e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc38686f70ff21b840ab8866800716544428163003e01ac6a78003031e06346988242800722142ca801f11c2165400f89bd16d60244442863d010e016406386f70ff21b8400f81630b2a353c03391531b120894001807507fe104c2078e1d1bea0e3c1fa84f50a261dcc6844003810e016406386f90ff61e54386801f006a001c0018005006e111c0b38d7319d211640ba825101712dae442863d16d6165246fc21b1bb6364432d910111bd35ce0438059018e1bec3f68733003e08948af930704092dae0438059018e1be43fd87950e7e1c3437b87f90dc222140b1801f02ae26f4433d1531b3e4b2c967886716d6127c2234d4f937a381a2cac15d110a058c00f8da51b5a36f4406910101224a3c6d786ff1b72484c2ca46ff80d6168428d850d261d16560c7808700b20a4c06386ff0f821f8c37e87e10f7e1be43fd87950dee1fe4370801f0b2a13d42c88649094612846a78446910b4914954816300d622140c7818d0486376c698d1c919f522160b1888502ba021c6988ddb1ade456c1418d911ab306e48c14d31803e4c2c6984d358e221f42698c15d010e01640b18885050a031c37d87ed0e662d346ca894100ce18041ff840f07ee0e3c6c94b4d8542456c32a85f11be122160ae801f0b4b36b48ad880c82c7057400f867d0cea0f740b185a50176463430789bd0db635a22d2c15d02c6007c2d292b7101a22140c788e1937a086a442c1630b4a4adc97c801f02ba2034204808700b2031c37b86f90ff21fec3cd8795110a086c6c8865b11ba238425392ad1bb922160b185a5256e4be40438059018e1be43fd873f0e1a1bdc3fc86e1003e05744068409110a0d2c4334885937a367a2d2c15d02c6007c04380590c7a1694063818f043626f46d245a58c7a102403586f70df61fe43f686e10f121ccc2d284f50b4208e44de8d3500c622124dec65b18bd221627a806b00b2362469a822500ea001410282f9027908e61ee86750cfa183c6b486db1b79058e922815d255201ac0b1818f0486168427a8d5882c710240ae808700d601640b192fb018e1bdc37c86fb0ff21fec3f686e10e1a1cfc3c487330406219c1a58d6f044a47e48b180750be20be4003865507ca035c27a812f027a33ea101c08700b2057497d80c70df61fb43c486f90ff61c34119801f00d64ae4442816b01fe003c08083e5047233d20b1c15d0406058c8b882831add058e1018409010e0164063894125c60a840b14941810e3594112926523f1080e0ae8da51b1a4b8c150820291bf37743128c5a90cf007c043805902d62dac001800d00ea0ad411f480da5722db2323d30b1b4918ee31e89412319182e1a589ba84070574043805922e2031c0b1d2ff02c5057600f806b02ba019495b82970406182c43391b50ca24554323821b092218ec4064647a2aa007c035864706961fac4448cca90cf182c14b83dd091a124c4068de5229246da406ce151c16489c2ce460b890e122c24285a922a6167430592271bed080e101815d052e4adc032801f02ae01ac35b886706d60c44328918d248e26f407e8de501b6023446f81810c4a203469c817719bd26f669d81411a05219e101815d052e4adc032801f00d619444de930b10cd26f66ef821b01fa37945a680da90cf366431dc0fd11ca036a1acc0c712621be2101c15d052e01ac1ac820302ba01ac14b89bc8407057414b8065003e01ac101863b2552219c10d8de31bb644046658b4d8e023772433c297256e019400f806b0c8e16842ce92b1244e219c1a58b69111218946658df690cf365428d850d2461191e7018d9d1c3e44041a591671c1d18ee043805902ba0a5c10191ab018e4adc00f8b4d1a62364410d8ddb220244f2101c15d256e007c043806b00b210244338b4d25f2031c37c87fb0f2a080c6c8821b1bc623742ce92271bb9080e37d87ed0f121be43fd87950e1a057495b801f010e01ac02c86470b42167427a922707ca080c007863a8c8f007c0438e1f1b3a191c46e8e0e90cf057414b92b700ca007c0438059169a4be406386f90ff61e546988d91043623746ee809310cd34c637e87e10f7e057495b801f16da16441a585ab1a552d36902815c937b0dac188932091bb0e2c98b4359831e4af2101c6fb0fda1e2495b82031b2d090e0c781911bc5058e37d87ed0f121be43fd870d08ca4cac05f8ddc82bb01ac340867502ba0a641b5831b02c6090c8a48299231a455424a849123fe37948db91c91c1d090e24c8487137a16a20b1c15d053201ac8c3801f0486058c6bf80fd1bca452406d8d7b231a024446f86251ac9058e121815d053201ac8c386750d020dac18d801f0cfa31348c68359030a058c69d85a10a3603f469b860f01b617cc46e435982ba007c1218c4d231a0a640359187010e2d341ac8dc51b9a440407e8dc901b6024446f86251b1d313614c8650969b090c0ae829900d6461c00f80870cfa19d41ee9149231a183c1ac85f31b9a2374383c0fd01b5090e0ae806b003e1adc24c89bd0b76090c3838d288487058c14c83530486194410d435980b20a4406386fb0fda1ccc0a68c4c84870a440438059018e1bec3f68733189a126435b85bb169a0d641218d9c989b01ac14c836b05f201646988227040a458c0da92ea969b007c1f148e39a52126435b85bb0e0f36141f1c5ab18a5082e8df80c682c7) (ReplayFast.packedGroup 6 0x162c0358d1f1a4a379492a444b8c4a33ca20bcd9f0be635921bac28f1ac90b060b58d16848b039c0758d3a832f45ac68d416b811e01ac8b5415d87ca05668ca86e0817f064c0cb8d0722c2348a00fc05901161b7c23240038006039c0748d2d003e000c06f80e701ba01ac0ac401f8006039c00f8d3280df35bc10d867d0cea183c6ed85f318ad007e00f806f000603a40738d2d0006037c073824480df0d2c4dd806f0007007c0ae80bf000605ac8c680bb0406169490c416b800618dc1a98dea8007007c0b5930b000501b61b98b42800702fc03691550006497c10d8de3220212543f5406da55202fc035806906ea0b040368de31bb6168428d850d1a090b061ba82c102d6057400f806b0d0219d41a5841706fe0fd45a1831f06e6472469b4417882e007c0b5834b0582361411289ba882f02fc1609217044a05ac1a5801f13750dd620b82c102d602fc00f815700d61adc246849306ea378c6ee859d1a66024c8b990cd08a616cc257818119b237bc0bb895686eb02fc249848d0006057400f834b089619041ba444b84661ad4707917304f2339412a8a5a882f05ac05f8003003e01ac34086751bbe4aa41a58d7f082e37ec8808e0b091e451c8ff8303063e2b7220bc0bf2552000c24684931c16190470a42c1a55205746d2816b017e007c03586810cea0b046d691bb091e36e48e4837f063e0fd69848b9a858302fc001815d091a124c6d786411b7105ae05f800302ba007c0b5915504060b0424a849119ae1fac1bf8aed22024bd46ee42c18436367c048928f1b120dfc6a0822506e6272a101d1c71b7905ae05f816b1b22080c916843b091e2d5c6ce4203892645f436a8d9c82d74b8c8ad9222817f057400f8203017e05ac05d83f5143d05ae92280bf8406000c0ae801f010e01640b180bf256e4b1406386f90ff61c3439f879502d60b0420b930b1bbe086c6ed91011bba1c0431293170896003c008845902ce09040ba825104aa336407b80b6882f0b040b5800302c6021c02c820302ba02fc95b92c5018e1be43fd87950dee1fe4376801f082e377c10d88dd1bba024c8b9922b19b1105e2ca82c18406057405f92b7003e113c6c8416ba55202fe00181630406007c0438059017e18f406386f90df61fec3f687950e6605ac16085951bbe376c6b7821b220208946ee91d5262e17c41c484171bb1165600f930a858305ac0018163010e016405f863d018e1bf43f087bf02ba007c03585a91aee35941608d7f0b2a36122d4c203003e16961128a1e889f0dfc97a8d2a82d7058c0438059017e18f406386fb0fda1ccc101816b089e0d2c6b7821b044a17cc8ea444f803e2db211cc24d04a245720b5c01f000602fc0b586750cfa0f743078163010e016431e80c70dfa1f843df86fb0fda1e2411c8d891116113c6c24239803e057400180bf02d619d433e83dd0c1e058c31e806b04724ba406786750cfa0f74307801f0db6007c0ae800302d60f740438059018e1be43fd87950dee1fe437092ed219a384c1c584290b4908e636d8d9e82d719d433e83dd0c1e35fc36d8e18817f058c0ae8087017e08e497d85a902d635646b7416b810e016406386f90ff61cfc386820302ba007c1a5888902d605a40068175047e094412a82532306182a2d4c00302c6021c0ae823925f602fc6ac8d7e8473058c05f82391bb6456c6c842398472058c05f820302ba021c02c8285018e1bec3f68733169a48b46b2894107fe021c02c80c70df21fec3ca815d003e194432580cf0de612ec008917682c7063c0c28d32817f02fc0b1815d25f6080c00f808700b2031c37c87fb0e1a1cfc2d48d6f069622240b58169001a05d411f825104aa094c305cccd23ee35122d4c6fb0fda1ccc02c894a82c7080c001801f1afe058c6ef40bf8406007c0438059047245649178d91031e031c4a086f907fe10143fd8d930e1a1e5486680bf0ca221bc06785a5888e116425d42398406000c6bf8d991bbe0a3c04882a1049e092c0c781b304a235ca101c00302ba007c0358db3040608e46de85a51b5a46ec2d48d8d0c4a2864210807317a516a614f92e88b4b02ec6b48dbd0cfa19d435a83dd0be6183c62b8b67142e08842d282330c4a08dc6d78a7922e609e22d2cd8d053e352a11cd2450407000c0ae8db3010e01646d2818f040636f414980c70dfa1f843df82391b5a36940c7801f00d61bfc6dc86471b1a16562c892e90b46033c21084be84730574101801f04724adc4064203a55205746d2818f003e021c02c9171018e1be43fd870d0b4a05746d2818f003e021c8ac8d8d2572080c0b581690816101407f81751b6e36a402984ef0245000e0ae801f00d61a0433a8003090e122c24285a922a61b9492291bb0c1644048e48ddd1af616545ab460b8916121c24291530b52007c6bb8ddb1bee0894971860b0da9165618f8d0106960c0c56e4163844a182a001c15d003e221400180bb231a058c32d8a1b07eb08bc1128d6c82c7058c0ae8885000602ec8c68ce30c76021c0ab806b00b235a41fa80c703221b4c8e48db887eb01ac02c86f90df61fec3f687950e660fd46c68091053e093c1b58d4b03660be4110820487eb44046d7801f010e189498b844b18b60e2424f8da908362f4a001c01f0b2a26f44428003256e4be40438059003e058c2ca88df031e031c37c87fb0f2a)) (q (ReplayFast.packedGroup 6 0x148c2ab807e889f0c0c67f8d090896115220bccfd1b110dd60018c9d192229646614301a29205743408675017a0c7c0048003193e36446cb8d6519e6367c03080f90606124406183dd0602168427a877306ea108c69580e12352333a1bac5a10a1a434c2ce43018b5a2c82061c67d0cea36543078417166902f605e914901860572160c17719b108e66f18d330d6e16ec6ef85ab189d030e061820b81f2081603191b082e70d2c9888e1f02d715bc985415da63225d206fc4370c3a44ec03d40c3800619f433a8c9d195232d4661834b0c4a2da486791c90c1e115465840c1800632540778cb8817f19f433a8d950c1e105c95540bd9b2e45246cf84911aca01740018c9f01f234440318009236634ac05e80c701c245b466740bd9b3e12446b2805d0df61fb43c480bd239216846ca84f50716105c1f640bd8dfa1f843df86f90ff61c346cf84910006327c07c8d651b3a15bc95a81671aae003c98f408180920202035c04323010026004828b051235ba004c3751b21000e035800901be000c151836b0622490a001c06b02ba024c105815d0126002400180bd1a220a7c96e40bd817e000c6898d0f044a05748808d1b0876037c06180bd018200242c580590cfa19d40b5918d0c1e48048d7898723aa466c36791730812347a0aec00900d605740478173005a472c0ae9161001205ac8c680df0006162c91e8625248105ae922800882bb02fc06f80bd01820024001806b00b2343c689822502ba02440fc829f049e09441b3836b036643f20aec009248a165206fc16b00d6037c004823902ba081211cc00900d6039c07584ad08a508160b580df017e4404004800300b219f433a8d0f1a36344c1128283040a463430784950be6473441a922881bf0024924800901be01ac0aec2a306d60c44001925881bf0024340867501be05748b0845303270c6c8cb415d81ce000c68540df801201ac340867501be09fc1b5815d22c20c6a0aec003253d037e0b580bf00120d4c0018d131a3a343c06f84911bd5037e11280031a3a022c004806b00b2031c91486fb0b2a34443f682a70e66480c1b540bf8012000c03586810cea0a641b5831b0256458494e927e8013000c16080df0006064c0048065256e091495480bf0312131c8b08d0a817f4404049800300d60c04049806b017e45ac0ae41978cb6129a0aec00300d601646898ceb236634940748495018e1bec3f6878921e20e141c88d19080a0f9427a85030b42348a05fc00300d601648b08d13236634940748495018e1bec3f6878921e200bc1c283911a32101437740098326440406f800300d6016400480bd018602fc2d090f1098e13d41c2839122c2143c68c8d131a36343c6f7803b044a057403a400983264404049800300d6065c06f8193012601ac004820b82e600bc22b4009a2e2081421d800300b234946898d0f24021254074822521e20e4468c840523f21b3c0048206840b4404001806b00b24b8c878802f072244c468c8d131a36343c688803b080a03a411280750dc21fe439792668327113c32085a5089e037c035863d247e000c0358d250b2a344c68e8d1b1a1e022c2488205032602fc8e48cea840b089407480910006162c02c80c70dee1bec37e87f90fda1f8437087330f7e191c67583030416081431c81b30471191e11280e90206000c03591c91a46019c02c813702720be427a8513040a164c69080050a9601d22d2c44f0b4a190695b816b0b29112e2258d088c1736bc6c686251b79169606f844f02d60f7433a867d0c1e000c6928d0f0be6000c6898225146d113e95480df089e05ac2d245a9860604c22d2d171000601ac68e8d1b1a1e16942d0851b0a1a4a9a2d2c0031a36456c68881b90116344c07480bf1a46470c8c1444f82d6113a263c193031233b2229c0e701d234b2227c0031a3a4aa41c5848d01be000c689828500d61a0433a8d0f044a19441508d110372113c2d0859d08a6348428785b30aae33ac18f8d1f06fe342c181840906e62b9a229c06b0b4213d402c840b169e0f92227c0031a1e089432882a11a2206e4246808b050a03a402c80bf264d0c163018214848b4bec9628d8c81bf000c03580df247e345a06fd14900d61adc35a80df256e0a5c91f844f0b2a1264049845308ae464c49640df800601ac12280df01264404180c4571a3600bc0b940df848a452431e806b247e000c2c5806b00b2346c6928d0f1a3a1654033808b0922024469e843f052a332c6868cc7017e06d411080df152a18e45204245a29218f4001806b00b209142d084f50b4a10ec049845308ae1164018802f070a0e448988d191a4a343c900803b080a12541f687850f0e1e343fc87fb0f821df4368873707620ebc39180030b16171402c91b31a2206e48ea9225002608841828301098e47ea2d2c06b048a168427a91490c7a48fc1ee91b7000601646928d0f1a3a16542f9838b1a7a0fb4686878d036a08843e08737040d091633a91490cfa0f74307863d000601ac02c80bf0b4a10ec0498457005e0e141c891311a3234949008405092a0f9c48187890fda1bec06380df048a45cc66345a5a29201ac2d2923f0cea19f41ee860f000601ac68f8d251a1e165407e85f301220a5448080da8b4b452400180bf0c7a01ac91f80eb07ba46dc0018d251a1e34742f9801e8b2b000c98d444f8006) (q (ReplayFast.packedGroup 6 0x5cc2b78d3f25ee33920b9cb4314b60dcc12a8cc881bf34b46698db902ee15bc4a240bf9b1a333c6958d9d02ee0dcc2b7894c80db000c64f8ca3192a433c1a5806c817b037c6b2834b001235a405e80610d6e0dfc05f8d2901e6010c1b98b430ade05cc6c241ab808601848c040df801202f403091710d6e0dfc05f80f30086037c0b9c59d0b4216fc03cc55700f1037e079805d031e021c061834b037205cc37c87fb0e1a1cfc11f825123d2037c0ba816902ca040421e417382b636cc69d8e1501da4b6a0adc485018e03c40778d2c81bf010c079808d00c21adc33a86b50cfe02d48f38479020610bc20e91a681871adc2dd8d8d1a5636746cc83730ade16ac5cb40bf80120dfc35b86810cea1ad423f8181018616742d085bf0a1e0c7c05f40c38d6a09e435b85bb01860d2c0ad856f128a2d545b28b4314b602740d58cc881871adc2dd8d8d199e34ac6ce8d9908ba0dcc2d58b84817b45c40c780870006327465c8c9f194601740788485018e1bf43f087750696063c00186b7192a030c1b9859d0b424c142df83030a1e3242004c00901a203640c180bd1a2e3474687808b00ba0a3c981815d1a4a34f421f824b049e12446868cc704a2006c01e80df00de038468540df8006324c22f845d1a3210ac68f40bd801203640688003017a05cc65480df0602364206fc17301be497c10d863d001235bc9388ddd000632a405e8183019a03543128239034a45ec20b8423235201740018ca9010e336407080c70df21fec39f807b0482011c12b8d50882f00240b980bd1bba037c10d8625047206948bd80031952033406a84170487377c6ee86b70d6a336423f818108ba05dc4b04239819a068411c4173817a002406c80d100061a0433a8173196a35ec121831f1a020c0c9868d9706031654127424382e6000c65a80bd0012036406881a106020d2c1218d968603383c0018cb523ae126491b417381be18f405e800901b2034435b86810cea0c0418f81731a7a10fc12781810b2a021c0018c9d1922330c64a8c99191e01741818491007a05dc070893f23da110449d417380120c0406f86810cea0c7c9288172882f010c04b4301817a002406681a1060247cc00186b7219e32fc64a930b193e10fc0c083e392ce323a180c009034202f41f180cd01aa0c021f1c6b70b76000c8678cbf19720f8c64a4301884e01fa06fd303001102fe35b86b508fe0604180834b017e105c1818d7f1a52037c666441799da340c06f8cc4860336646958d65199e33cc22e8177060624e20adcce51a7e385406fc17708ba250a061c6b70b76000c8678cbf197232542d58b64817f2b8456e844115b102f600480bd0006494465440bd817a4524709920b0cea19f430786b7263a31641a5815f1b2e25cc21f8180817b02f400491490cea19f430791d9010e033406c80d501a21adc34080bf063e030c0ad82331a7a10fc125824f030209440d9841701be35dc6788d29089a35141c5810102ee00f407080130602027a06fc0030606037c64844178006105c06f8c9c882f037c0018cb1191e32542f981771279056e33a867d0c1e037c0b940c38cea19f4307800301be330a05ec6750012452433e860f0d0202f46bd8e132416030c18f8d0106062cd2061ce0b0d6e068469c85bb1c1e16ac63540bd8012452431e86750cfa183c0c18681017e0c7c05e8095087e056c061841719fa113220bc303089e0d2c67940c381860dd61a5894882e7000c64f834b06e9056e33a867d0c1e46dc04380030d6e1ad46618d891a1238647038d4125960c0c08080ef15c22b7456f91c108820f8456c8ad7086211e205ec6750cfa183c8db91d90d6e1ad423f8181017a056c6bf8ccd1a5211740bb896282b71ad435b847f098e12b422b40bd9b12342470c8ce9017a0c0c22e834b15b102fe004914901b203440d0844502e6090c05f8d9c817b021c70c815b237a350422e80e5007a47b2004c0090006162c64940098012000c2c58ca88013021c20b800901220a5412780230496094421f8d3d031e1c1c2c580bc8b4b115c59c86391675165607c80230036025a05ec003017a32d22c5c00901220a54121c243049d02f60018cc30922327402e80bc898f1ad435b847f0606340c6628cff08ba17cc600445788ae2c72256c5f31bf6337422e8b0c88af2cc42208b0488a71b0462f424381f2090a222c6750cfa183c0018c9d198632c486786da882f4b440044301a6261bc2121c023003601da05ec003193a32e464c8c8f051e00f422e80e500df47ac05140098cfa19d4004914902ba063c0c682431bba35bc6c8821b19f64724312860f1bb601bc2f9816116e500268d980030d6e02f48a4815d0602114c03380091952377410d80f90c4a08e42ce85a10a1a48d42df4239800632a41ee806719b648d411c4097884e01ea004c6810cea0c7c1a580091af634041818ae480131a0433a831f00120d2c1ba80f9012e105c1818cfd1a11025e1a5886110ca2b7457084430ade112c31284450202362470f81b90b4213d43b981310e0a1c0c3f087ed0db21d0c3878013047e059401a809704a205d40588ce888a7000c2298455a54632a2229c675229219f4307830102ba1a0405e831f0696114c6bd8d011c26482c1818ade88a70c048a4815d06961a0433a80bd063e05cc1ba80f900c219d433f859d0b42) (ReplayFast.packedGroup 6 0x24001815b00da32a20adc15b000632d4036800882b700240ad806d035906ce1f88522835b4adc0018cc319fa327a0add2050011037e24784911c3d01b68cf80f9052e4adc03286b5059e45b413d400980da343c02e8d1d0116002468b91711a2625d41bf8d0b03120dcc07680df035a057469280910922031c37b87f90ea60b040ad915f25be094431c824d03662a52160cd251a26347c32d8bb4855306848e441ad9a2e343c4ba81ad08864bd20d6c0ed0312017404580c70df61fb43c481ac8473024486241ad8ca2192c06c85f10c0216840d68d1a81bf00240368d1706fe343c8b88d131a1603b40c48d2323860dcc0018c9301be056c11c815d01220aa211cc05d0ca2192c15085f12399056e0018c9301f608748728d0c81bf348c68580031926018468e89750d6e1ad468f85bb0b562e5c2208b8500d611fa036c06d1ade00246d2828300ba37740018ca9010e34cc0c280ed01be086c92f80c70dee1fe43a9815b1b7e0de411182c50cb6377c21b90d102a21d520adc21b1bba000c6548de30ade1c040ad8239055303ec03086b5086e439403d801b008609f41264239800632a46ee8de30ade056c07d821b0e0234cc0c280871b4a03b46b7805d0506497c06386fd0fc21dd40308d9105521cd406d415b9bc6086c6998da50d6e377c2dd85ab0cb6314206fcda51a6603b40c2837f1ade0a0c02e80031952021c6df837904460dd46f1815b1bbe10dc06f80c7091a376c1608dde81bf03b414186f70ff21d4c16280df0ca20a846c8415b82b61bec3f6878904710dd6043848f0ade457c44a8b431732094411b90c51b210b0e1508654847f018411f42c18932194486880d90eaa47240a28cfa847f011c03d40df8df61fb439986f70ff21c740768185000632a406f865101a603642ce85a308560b040d84239890a194432580d90be218042d08ddb035b13d48e740df8506017415d926680f318e462c406d847200248b886810cea0dfc03c806d1af636bc69c805d06e603b406f8e0f03420c7c2228d0080db01e406c80d100120dfc11c86810cea01b40d0831f035a092c20b8269047e34a46968ced1a4e0c0c10e89b8847f09443408675063e0fd48b8818f010e08fc1b980ed24de110c1ba837719e2016c32c82c286ef01748af821d15e60c0c67743759b12358c02e821d22bd08fe3408675063e35a496c837715e506b63408675063e0dfc8b881ad047e34a46958d4119da0c0c1ba423f87ea063c043837301da49bc221844b00b6031c37e87e10eea08fc31284451ac908fe0c78d891b3e0c0c98241ad8c164ae496b406d80120dfc11c806d07c635a469682031b7201740d6417396862d1c2b780bd8c4a387a03cc00906fe08e48b8818f010e000c35b80bd196a35ec6d78e131a7201741b980ed02e6024406f8e0f047e025402180f30b3a168403c85bf08561c843f086fd226a031a11fcd390d6e337c0c0817712a9037e0018cb500c234e40c780870d6e45540638b9b16921bdc0af87f912aa1c740228181036203cc2d585a71c1643bc70640bd80120dfc11c80bd047e0f8c06f842f000606ac64a444586062bca217c09122e2063c04380030d6e0dcc076842f1b12327490c804301e616742d080790b7e10ac39087e10dfa031c02d91d9239233c2217c0ed06e602440c780870d6e01742178491018e1bdc3fc871d088a010c079859d0b4210ac03c85be888b063c04380ed00ba124406386fb0fda1e2400185a109ea1dcc64891c923a232c2217c05d01da0dcc048818f010e000c35b8cc3008603cc2ce85a109ea01e42df842b0e3e1c843f687e10e061bf4063848d1bd204042d4442b8b4603cc0218061036205d421580b281bf161c8b8818f010e1adc0c0859d0b42168c27a80df1a5235045768cc900ba038c06387730df633b43f691c90f12474469b40df831e021c1b980ed085e33340bb880701bd10be0c7808700ba037c0bb8ce909221dcc0638cc50df647f43f6838b0be61e241f643e380120dfc1f181ab0006325486792f487c7105c06b80cf0d6e06048d88003192a0f8c65f423f86fe45c46b48d2d040636f402e81ad1b7208fc02e818f010e334c07080c70df61fb43c485a109ea1dcc67a91c923a5105e04886b52332092a0d6d171031e021c2b78b9b035e06b42c880c7250e1efa180c0031986327c64a862506964b0211cd1592606002405e81739b2e0d2c6d7837f1a720dcc5a4407980c201e205ec0bd001245c40c7808700060dfc0b98c9d1aca35a4694806101f60d2c1b980ed10fa2d1c5a18441088615bc5a080c71b0a1bdc2ce87f90b4612bc38e81b102ee46a4666417380120dfc05e917100da16742d085a309ea05cc11c834b060206ac20b442b895e01ea20bc5b30006325465e921106e62d1c5a1844108862d043b98471095e32446568b3f2392100c6584301801202f4036917106fe16742d18173047f000c0d58ca28473000c0d58c9e82e701740c780870d6e1ad413c818104720d2c0dc830102e6105c664825501c6297411f84432441105e20b834b02e61adc35a837314ae2d1c9068441008e2d04211c42b0901105e0018c9525ee323a180c0032472328a11cc18f010e36346678d2b02ee038c1b980df8362253c4a68721088646b205fc6fd018d01b6004837f00da06ac35b86b504f2060405f834b01be)))) (q (q (ReplayFast.packedGroup 6 0x1cc239bc31d02711cd602390ea863b1aa418b4315862a19ec18e4733a3b60f9a398c085237101be042806e8e5f017454a472b81c247b2393c06721f1007e246801e8d9f017c367472381124aba390c0eb24d91c7e24492e08e37019c665471980be4892387c05121fd1c3603387068e17121c995470985121cc2382c003219d01d602c807482cb021c0b240a3810a028a120c0890481059e043816687d3017c1f443e780be0f9a04fc085013d1126045844887cb017c1f243ed80be0fb21f5c05f07d505a6043816884130174104420d80ba0832103c05d040d04c602d8130888f022c22340a1810a0282052c08501491c0e3f987d28e031fcc3d946ff8fe61f2237ec7fd0e911bee3fc92fc8b1b1fe42c646f98ff21e4a37bc77b0edd1bce3bd87648ddf1dec3a846e58ef61c6a36dc77b0e111b663e187ac8dab1f0c3cc46d38f861c62368c7e70fb51b363f387ca8b231ffc2c846698ffe1f5232ac7790fc9191e3bc87a28c831de43c1460b8f821f8a2f7c7c10e5516b63f0876a8b531f8439040138ff6004a2d2c7fb0efd16563fd87268b231fa433440138da2004a2c6c6cd0025162e1a5818f05160d5a279c0652511072e35081ca898f024488842478122091a256c051220902e604680b8816b023405a421380ca084a10bc065042d085603282148433019410c424f8122093a124c0910491092e048824a849b024412643f780ce0fda09bc063026d04f6031813c827f018c09f407f80c201fa059c08d016502c604680b0816f023405b413b80c604ea09cc0630271115e34685ee88ab1a3c279407b80c201ea17bc69105ed05b6047816c82e3023c0b843f980ce0fe21fdc06707f501ae21d806a889f0244391444d8006486a225c39721e5111602390de888703ec872443f80ca42da21ec003198510de0018cbe885f000c65e442b800632e2211c00319690ff60018cb087eb000c65643e38006329a1bbc00319450dd60018c9e86b7000c64e430580063262181c00319290c060018c908583000c6474243800632a20d6c76103271f9c3a641738c6609da0aec28501da0dcc15f40c78b1a4bcc1ae40bd80ce0ff204bc7c10eed01e611182271d3d01ae00486810cea01ac8b0819280d71adc035843f030201e4180897480f30024121914f22a20a641b5806b03f2194406887230036022c0c1819f034634f421f8251018e025c8c680bd00f1031e00180c7192102f6004829904860dac0358651231a0344391801b0d6e10fc0c08d3d0346067c8a8914f0006433c2208173012e2d6c2d280bd1a1e33ac17f8d14817b057c181406b848601ac05e81ad00120a641b5819f163e0b0402181a322a2453c03d8a1902ba025c62b8201250a238c21a8d7e812f19f433a80970c1d0b060018c91194e0bfc64e41ad80d625d4004829904860dac0cf81a3087a15bc69f81431ba902f603580090532090c1b581a324a2000c86781ac80d70024121806b017a010c8a8918082bb313400440bd80120a64121836b017a4c0c0ae40bd84861adc0048181017a0a64035914f05821894328918c85830b0469540bd80120a641b581a30ade452405e43038ade11046c28dd51abe087c491430198ba2de40af8978858b1de43cb407980f2317a121c009230e49d412142c18d6e1ad46b28d8f199e05dc492821f1a8e43946cc847f08ba257a121c009053219d4340831b033e0d9c8c38243012207e416480da8487002414c86750d020c6c0cf918700d6090c04680f501b5090e0048003192a324c14c86b70d6a06046478177101e1c1c65c847f08ba25820d6c003192a25d435b8181191e05dc4b240c78006324c64a90cf1932323c080803d02ee038404f81670dda01de3fc870a80d7000c64f86252292330a004c00900d601dc06341738d6e1ad4211847e818f1a0433a916106320dec04780031952328c6488ca706de0bf406389a9251e088c64e40c78006328c64a83730006327c65186b524ae323c13c825514cd01de0829251226101ae0358065000649dc03580650012055c063876d2512006c0169131019a01dc03592b7000632d464f92050c4a330a063c06b00ca49d406340bd817a3672063c06b052e4adc0048003196a327c9028cc3035a03f416884910516000c8b08c9100b632540c4808b02e6031c0709257191d06b600192b7193e1894248828b22c2324402d8c950312022c14b8cb90182031c37c87fb0e7e1e540b98bad04a2090400881b70892326422e9291191d05ce37e87e10eea0a2c0018c9503120be41b6835a80d701ac001845480d700248b086810cea0c7c951806a82b701848d8407d80b60174678406b82ae1db48b08003193a32d464a8c9100ba0a3c04581890606452466184910c4a327c92d8d3d087e094464c8c8f01c200f403784411641002600492b700d64aa40ae406d837e0a94032830480d70024032800300da32a403580fb23ca000c21b8ca880d701b46ee8009256e3644954821b0c4a34cc0018ca900ca01ac121406d80da0dfc00492b700fa36bc69c8d9706e649ca03ec00900da0dfc0ad807d008a0194160416b837e07d2061c4850922386203ec00900da0dfc0ad92b7035a0114061806500ee1adc06685a10b3a16fc2ab807c8187030c0b5834b1b7234fc1b98172858303ec03b41ada55200220add2b70006328c954830080db) (q (ReplayFast.packedGroup 6 0x337e031806119be338e7b08ead02823eda66fc06300c2337c72581431cc5337e0a681471e593376112905699b7032c25f4cd9887201fa66bc01b04251b3e367820699a70664666c513027132761c3840307c9324e148820698b7049c09087758b021152062c3e7018a081a159c4a50eea1e7a021c0430565245e02491648e8f0a8c90347098722114232ac1c9042504c60c68101026119161cf8688857b041c00d82df02410836144820c857305f40b742b381e601ea120c08b0c4a06e4120872f040e1c2439c82b90caa1912120c2b304821d1c8f8865525760af432242b3856a0acc64e864492230cfc19b89a2921b0f3c0288456920f48fc0c047b98da21ee2482c065042a00a406d4901899e23f6354868891b301148a148d18ac244822eec3a909c21eac3d786cd0de61774177c66505dd224e1d486618b8a175a32fc65f0cc2316a43dc57d0b7519368c682a70c9921ce0ec82ef0ec21d8c36686d90bb2198c26e48598302012c05a48438c6602bc13c42fd90860bf443d483ba0fe3acc202908885fb241444982d9198a20ec48b868b01a600a41098c9101920234015802701221a6c10088730c62332c17e827b05ce44a42f688070c2e17941fb86890982216431c85c71201216642c88b5064621d6741901d080a407a439c2011076034c01482130fc221cc17ec0d30c9e224c41d89170052084c3f080d10056024435080bd06d61ac443a890d05fa18e480848759e8a40bc815902d0c7213f446842fd811e0d2c17e88d91e3613f47c5487381a6193c1008093012244a430e855b08720cbc666900f1e8640a43128c929077034c0148213198a024c048861b1996193c43a8873107623f448889070662080447fd00f20421894814487581a600a410986c111fe21d441e890910ba080431c83232051333e2e285d912af255c3e74ccd9ebe3aac0a08fb499970234048863103d609ea446c88d111d33263129018998f330c30e4cc581a60344064836b059e0dea661c55b16d132fe65f8ee708b63b8a65fc45d08be3dca47ac2890df52396472858911e932f62ac8b68997312bc2df4cb58db2136a23fc58308fd2e5e5cb876299631b0448b4cad8aba1152654c5d9194f1b343b04ca385aa0bb264fc08d011e446a0d9c6a5036532763059282993315243574c9585560d4c1bf4c93825e2342648c0d301a2024c1b580088feb137436c87f50d5d0c1e34e8306991f130c29884dc98b7137462bc2ed0de61eba3a1c08d004e005c047874298a30234048808f16d609ea3f0c0d10fc1313e2fc868891e30d5c13d47db8fb623c2626c5c50bb12f4e06980c9059d2eb601481f497331a4435f4b978db213725b9c4bf08fd2dae35e818096d31a84894488d8d82223236fc6df07c92d9e14b8b5493db28144f683a713b92d960e681cf0d112d5e044828125052d560df8214897b03f425e47e7871e1f9a5a7c08b091e1bea5a6c5a70b5e3b420eec221036a07725a3c04b01ea099405a4b43833605b25a0d07b081e423a598c02f14b642e40914b1f8d82321258ec6c117d52c165768c8d0d922eda576c6c10d8a2ed256fc06315bd2b962e285dc95c301543cc4adf80ce147a44ac487081222541f54add8ade111a56cc051024d2b5e312844882cb06340808164952b11d44af4a7980261b8a52ec0550065296e2e78a598d4e1a2252bc4570c5e18c405c4a198332042c09f4a178a1a0fea4dec27105a703d405a42cd85a6033c166498785320daa4bac3830e0e16fa17ed02505fa3d2a4b3c5c30bb125962e191fa92c715e435f41298af21152092c129003204924b0c7b502f50f6e1cb83f687a30f4400e83da92bf03dc05a49578de60baa4a7c68508ad25363d387c70bae198c26d494b8d52149a4a4c6a9063125161e5845692871acc93d4941810e022c49c84c50f6e1ea426e493f8b4a1e7249ec5cd0b9600ca1a8c2d706a124ee0e082488c5b022c04485c50c5924e62628576924b00640f849238b06445406d808d030110661c7841921e5240669a85f691c7013c059435d86960d72470c05103ed237e904878691bb0f9c44ac15900e90d5e348868d03ed025e14283732506025c1ab488b81c6117c01f806e911310142059062910b010c059487d8332042c0b6486f8c661202433c0cf0ca1219607c88618092437241ac199026d203e1c7851b21e52036072803f08c2028a403c047087201ea21ac43500fd1ffe07e82ce8ffb00e403a45d38ba61a223fdc57f0d1e1afa3fcc5810d7d0e6e1cd83990d111fce23786be8fdb022414591908fd70b7417b47e981fa0b423f3c41b07ed1f9624486fa8fc70a6416747e1804e04da3edc6c712211f56031819f01b51f4e01681208f97068409b47c985360b2a3e1c29b059d1f0607e84ba8e0f0a640d187068f2f068c3cb47bf824604a408382f68f67154c26791208f5b16bc25247a3870e0f923ccc39307ad0c4e189830d0d111e5e15380da8f2b0b5c1a6479388c202823c4c0fb21d511ce07b817f08e602ca3c2d0f503e91e0e34586be8eff1bec996477b8e3a06c23bcc38f01791dde17c91c08eeb487c03a4773871e0fda3b7c5910eb51dae1c383e68ecb0e3c20d83d68eab1e6c252475381ee11c405a4751871e0f5a1c9c39507261a223a6c1910df51d2613986be8e87049c39fc58103011cc6071803d04b2) (ReplayFast.packedGroup 6 0x13ec466401387fe004c0de8cfb0fe61024202840b0b6220942df83ff0812101420585b10006222406b80cb1a0612ea2d8cd19214a16c4851482599f61fcc0de88248e5f06e439748e783b60bcc65385de904b0ffc202840b1112209469548899a0e37b2412c40b080a000c1ff80d701960194031805700461afc4128f75206a222423380e905063f1c25d90a1030e11643198475091a092478688e7209534ae2058d298812423a3f9c013037a33ec03380630fe634a420981491ef134a603383ff2152103c694909c9a0b0a248f747f399f606f403180670fe63412412c0cb10491fce67d841100ce1fcc476c8ed1f85340e87182ce91db019c03181411edd239e01b88e68fe7032c1ff84bb002606f467d88ed0b62000c68387f291db000c1ff80cb00ce42bc70084110826427c8558d0311d934a62df8d19804a0054278857b07a5345e03380611d523abc2038eac99f706f467d4ce580c233941bb48d59c7a235473c4d07804a0054347868d07ad340e012801508da13c41e948ed8d7e209623784ba837b004c0308825037a16cc75848e784aa01ba0dec82511ce0ffc476840100c2009400a83e3037a3a9a680d1e106e933a63488ce899db2e6401080150d7e33a6347812699cb01940308025121f43c447dc06b084523b641280611d5923ae766845f1c69239e412806100ce3aa2412c01311ce2092233c0cb08ce12ea473c405081e019c03188dd0b663df40a08fce91bb019c0318f7902823f2a412c825002506f627781bc91a718bc311484d804a00540de482580060ffc0128021002a209427783d707a6048c41cc68d0c5e431a412c06700c620e420488251edd20e641c8f7302823f1241cc5b31eee05047e4481784423fd20dec3d707a618bc4264013902e004c0de88ec8b23032c6f041bd8d8223aa0ddc1bd037616423f7c6af0b221fba40bc5a3102e20e41ff80cb00c212fc75648c78afe2132459c6830cee148a426c021002a213409348af8d22431a456c6230c42172422b472b810e1caa438cf8102823f42435c75d05e520e640b83ff0a9620e466d908e90730ffc00980670ada13bc66d882a90633d6c0a08fb09057420c414c40520f120960a08fc2903f18cc0578482902f128c00988169037076493048178d86243a28fc12d1d5100461008f42800b004400288dc875b170c2eb412d8812103c83a4013804200540098cdf025a049a0fec6c7122504b6680851f01aa15542b0859f116e345c0308409080213bc75f40139a02147c0338063002604b40fe8409081e0eb40a384ef1edd0eb603384ef20e907f668080130ac2155406a806310d222a40978ced0b363d92096cd01002615842aa812d115a21a40fe88a8825b340400985550a3e04b425188d310e207f60978d010ac2147c03180611c860cbc672412d90d6233447d882a8027147c0318061004a005441488b3102e20e41eb801310d622b4463812d11cd004e68088390aca13d401280150a3e22cc1eb8013103e018c030881b104a20c4096c3a91d4e0bfc7234013916618742f8801310d2128c4384013804a00541eb806700c6018402b832f03fa390c7538ea9025a121c1c3840107d6200445088af0f0e0eb400948fb80c60184097832f1c85205e4148d01102e159441cc6151a0e1b1c47d8838902f147c41488b31a02009400a855b07ae22dc0338409081e205c83a48b39166340c41548178006346467488169a33051c03380631ede10246764ce9804a00541eb8ce907a520a6680851f0d1601940318061004a008400a835b105213d42ad8d291a3234ac0a38f4702460f4c69090c69a570194030835b004a008400a901d07ae0f4c67481269a330194031840f10d234ac68c8f429a5700ec20780eb00ce01940318147065e3d2403a8487070e1b848ca83e49a53019403080631d06349e71f81431cb1348e46f80a09a43009400a85e907ad33b6434832f103d20a6032806300c234847418e3f10520cbc6764d2180ca018c6908f43029a3c8a690c065028e34660a08fa49a2f019c0318061210e3b240a38f7c9a1b18c435f4d0b8db21382684c06700c61024682cf7b02823f32681c61719cb207c251883899bf1a8c67248d5828a395a459c6111166235425188fb90e2080447d476f8ede0baa459c6110c2e22ca4abc95712cd1a6e16a81d90b86259c34d917491d323a4466854b115123a629b853b11592356435820111d1147e28f8cdf1a05147e66f8d0500c63e1428f88d502823f52682ccdf0a3e341446a8063029e3cc2683c86b11d208044154d0599be147c0a488d580ce018c0308ed51c9e13f4764451f80c6337c033851f11a9340e06a8d029a0303540318d011a0a341c0a48d031ec9341e68280d51a064252682cd0101aa018c0a381531f0a340e5b4859e9a030354031806116d2167c76a8eb10296393a67dccfb00c601847328cff9c76052c72d4cfb80c6018467d8eaf028a390a67dc06300c205440a18e4c99bf33ec66f4cfd82823eea66fc0cb097e337a67dc0d50ab6167c0318061086642447c181471da133ce3ae82ec99e349ec3b186d9191d20a6414812f103533be11282211fd522ce4348201116533b643586c710e133ae31881eb129f253c17b4ce980420054317884d9732160c0914817909a0c941978816909b206c19c884c99cb019403182dd0635))) (q (ReplayFast.packedGroup 6 0x376e267855508a91e5626787949bb31c043db4dd7835205e26eac5891635260e0ed89828f2b15543ca4dc9805e00740904dc58d4e17443444dbd81ea02c26dcc6830cf236e24d9c327067626ca6dcc20f0c1d36de02983d49b5f1a943444ca999520bca6cfc1db03aa281265ac3a9112632d43e64c2f898630ba6cec1db03b225fa054c5830151366e3618c6497730eac1d48bb8929b0eac4a64d8d8756136e6c687ab09b5315e62b84e09a17342c3e64d9983b2263a6cbc3ab0bad2e5e2618b969b2b1d8436689669143004c4504d938d4e0c6a6c8cb971945363e62b8c8e9b1b1b343304d89809a02e2322c39d0c8922561918894930707644c14d8581fa0b2a6c1c6c3158935fe02680b29af703dc0594d778d3e183a6b9c6a50c1d30a608a80329837306c36386c11839306e60d86c3185130b661586c11859307e61586c7183d35be6b78c730d8231d26b7c6c70d8632326b2cac51ac71b1c56846c59ac61b0c3628ba29ac72edc3658c749abf00bc87846d781b21b5a6acc02f003a049a6abc01d03ed354626a80329a9f15ec3c147958d421472359c6b30f29349626f8d1d8db21f3268dc7f11a231d743d382ed1a1f199c26e4321866a0c844dc4cef89ae1a223bfc0f10efd2d065a08eae99cb0b2413e4cd386a21acc9304cad97221b246154c938c72308a2fac3e10be92b0656086c90d9631ca560cbb50d8e2e8a48dc3a9221d244648886c90d962b02488caa10d8e2a9a485c60f0c2a43ca480d26b176116de25785630b6d23e61938ca291e30f34476c1ed08ad231648986c1123523063608ad0913b2b443608ad2912b21c4270453f8a7e15042958bce856703ac159484b8afa241a3f6c18f0fd9211e35c88f0906b03ac44a435d85160d7200fc0eb003d20ae01e88ec9043089c677481f8686244240ac68f1201077601c81dc8f2703943c9472385161c8a38fc0ef0e3d1c6614687188fbb15e46564447890a111a3bbc583103d1d1e0cf87468c5b042c66940d7821620d206ac087011634748808d1b0112344495b8d0f25c6349433e86750c5900960b8802f02de43c40cd80088047008c06b824f0042035489891b300c6018418092a10202019c1fe802521e2108c2468ce500ca0d6c141882b086e168427a818d001248443bb836a8dff17f46494473809611ca36ac087010a05ea32cc08701120d42178c2f1122918b62f9860f120518ae286841885e3217c178890a88c71b2444e42f185e2118c315862d0cb119760df82128cb3212c31888f88c570bc423187d90dfe212c31888f90b8a1d2c42044638116021404484630c561f7c3ee86ef0daa197412e4463810a0224231865904b9118e04580850e9e1b5432b846285e30bc431788c485e30bc447c474b83b21762178c2f10e9618cc460862d0b8a1f6437f85d903b220823a5c8470c5a17143ec86ff0bb2076440a42f1810a02240ed825f0e961d7c37f85d90cca0bc26a5c55f2251197632e846290b71b1c42d4d478aa611526a2c29704313506016801903ed34fe0df8216800b03a40024d3b8d0e0c6a367c38707d1001600286ce9a73068c2ce420d8372083269bc3ab15c934d634c8695190d34ce35486a707f134c65f0863917cd34ae1d583a913b5221607988849a3301148744d178bda34260e081f49a0f01cc5214cfb81ca122c0374ced8ba200ca223c38908b6111a66dc60107ed131e0e384c699b3067c1b44c938cee19bc33e868303920a5c10a493f881a118401f80e5090e0e1c49f8c9d0f0e47742d2879f075e150c252493f881a118401f80e50a6214dc1d7893f09492d5e29885370a7a30725a6c0f919b12d0e2f98c9295bf161c2dc48e988023b4246ec4c509b52336940874516ad16d62da86be909b02140458ef68b2342648468625208d119e904809e81970a44144904c8027004c06583ff097e119c426806700c23aa475384011d590fb672f8e63080239820dec5eb0c45004e009846700c2396a009c59108ce21340de801307fe019c030818b07c632947548ea7092610041c38ead0b6a0fb446e88cd1c59237637a80cb00c2015c010808501c200fc94c828f09763a9422c80a102ea05dc5a18e5287db01840338ea900c6390c281849301ae1e3c1f685f10be6194c75948cd8d7e032c23a84ba91971004725482b8b0e0354033806300c20094010867f0cea0c0487891310a4e140c38288ca8b23119c03280611d05119e033806500c623342338f4902823e9a233c1bd08ce20ac2c885b5000633b22c8c591105723a420788cd11b9119e474803b081e2334426801307fe035c065806700c6015c011882b1eba119c0ca84bb21023ecc22c863308ea123c07382491e0a4104144806f04aa0b3c82b48ed84b2028a474c84d119a019c47648cd909a018c2028830918f13bc1e946dd8dba12a2444c3ff0c4521c63d786f305e521361ff884d09de06f2426c06107c62132412c8251d52104483a48258816100c75347f3880a41ea0dec1bd0042005441281bd0d6e1af41ff87f30196231c25c48258afa15e409147f380ce345c69590850b63104c84141bd8026161c2dc83ff19b6161c56f81bd0b6223a42c38adf00c601847328ecf1c9a16ac28188cc8b63018c204840b10e106f61ff8cdb0b0e2b7c03381bd11d2342485441bd8b0e2b7c033806300c239847638b4d1c92) (q (ReplayFast.packedGroup 6 0x50c7574e4da382390c0a88e4c9e7f470c0a78f3ea38739e40a28e3ca383053c0a681411ec546fe4928120a37b1b044bd512d885216fa0b3d0630241040608081669bbf14e434a833b0d5e44b46ef51b9804a4a8278fd1b91e3d46ee1c5848d07cd46e60a781451c713c7e72a81411e3d46de06684baa36700648d951b5834204f28d9c02f07a946c6018802f05ce0e4a8d7c6410de910d607d8434853b06842ce41c7838e0a7410951ad8206494409b51878cba011c06790ea821f461c10c810f01b204da8a8c21901b204f2085c10b22a146ae0228126a3530e5c05e496d80a205aa4aac96d174606a44aa496d835e069c4b647ad880e1eb28d3c103027546961528218a2bf067c09e44a7890a129a7a8c69122bd3bae7a882571dd546662bf8482a32742e422a519189ae148a194c05522410016141800486430c841948323066a2bca194caab06522a620cbc0f1032d461e0e48216993b124c64e5185890e13f464e5183891a0e2c1f247918f4e1e4279fc1411e7d23ce074807483fb07f44795181a0e617cc834504b9d0617cc7544a7994f201d22dbc57b0b6d0d760c7835c9c0f02bc82548f18c6623c24a2c62f128920ae071882a968710843e04b319c0e4634880800888fb00c459840978312025a23dc47d0d7a11ea399c5f30e662d0a8bec2c9058e036a8bdc053221a048a897c55d0b714466897911924f545de13e827b058e093a672c0a719c912060468093090145c609983f70a4545b6099831a99df42dc67750a191320cdc42e5061a14241841bc8fc0a2d71a1433b8318a2cf068c1b3516589a644c28b1c45111f543760c0810515b130be0298126976f30bc5db4f73a03608847524dff89aa0e8269ac6a91bfd26de69a8f72903f26dc40f90dc9fcf06040898fe6a2bf0b7452d515d846e096a8adc05103e144f61bb913d05813f9e04780329df340fc7f382591df145668988180a243024c8904bc989862f22680c3770012340418242cb8192034c165515786aa2a62125c29504950d3611b834ca2a701248a15151833204e28a3c0d9230944f60fc925304aa0dd23c9c03f0f2544ee0e0824ca26b1b0c1a28a2a99a708dc6694925805a2492891c0230302023c88281052492014c0049121872200ca889c33d068a2692888c4510b960e4422b510f853e093a680c1f91a014416018802d22fe43fe8788008a1fb0c6c18b819f0271380634688fd0d1a33bc70050f99d5e41741129024a1df03342d050e58546085286ec33d068a264a867c56d085d3dd68678a8e985f2df41aa8b3c91fb0b7447e47378e6e0c5260acf75185e305286dc11321912ec635390b70d112d261c790c295532d2411b8bb090432aa473788211fb937962a68de4a1a70c6c868c10f0d11433e645823716f933be3548ceea18b044c01950c385be0b8401950b785c642da3a9c04f0ea52e2e28a850b0d112aa65c58aa8a16f0b940194e038a9215345e042418522090267eceb119fa3d926fad06d0b5e3eba60ecdf51c0630725c5c22b043a3a0a535cb8b14d511fe057847ea1571a1c18b50a186de0dc47d64e0d866e2692578c5431c192aa680988211d390f4e02983d3024e0b741c949b79552207c19c89d686572bc4195833f136d2bc6578832f13ad252e09a894aa09b1a8c826509f8afa1e0a831c10702121a22826c2e5062d412e2c1886e8643269419089d8a08f029c0c0502f81b6029c425502b8b2e04d42934f738d2631025e2c57d0d7d2e4e5e2854717252f16609853b178d29ae5358b8e971715245c54b938a622f425c5c53d171529c65e285470a622f3a535c531172529a653485450a5e29aa534ca710a7229a25e2cc110a762f127b7cf731c8e10247b747cb8a461f2c28e50198d2a3122808c69716753f5635586229f9f11bc2df4fcb819e03341b44fc983b607644c64fc78afa16e27e2c38f07f13c8e0eb8f230d5d283e2618a0e9f8704bc7b14e9f85aa3a7a7d3c7f10d5d3e2e2ab8cb88beb18e42fa44a9a52e12a2572cae511b93e162be85be9f0724c43ce4f7d97363dde3648c5e98171a446054f75898a13246084a938966036a4d9c9b306662a4a7afc1c122453d26352868919db173c6764f47806207d2554c81f155134de1d58d0b1a6d3d1626a8a5a9e5b347446e46f98df21bb2466c1b9050223323b7c0f10cb60a1c8ae432785aa0c9c3b74f23a186313278dcc650d8e31fa6ccc1db1b313c3660b8d8f85aa0c946c74ee79a3a34da572cd1d15c9136e1d4854709b5224604988909dc70b5419282ec9b3336645274ed58b02376a768c5c50c513a7e0ed8cce95230cbc548493992721ee63dc86269cc7137c68e8660981718d435f4b0f961e04bc6054e618756237470fcd1d0bbd387629484dc9c3316742904e15803600b40934e138302383e02581269c1b152c29b8bbe9c17151c2988bca9c07152c5e24e0189aa43226eccdd9068137fe26a86889bf713242c491129bef006c01883d294b31a342e48a589beb150c2a38bd89be30ad412d4b73811a024c0648b728a7f37c429f854d16ae30426f8cdf71bea37c26fbcc09183a14e45e04df58a5e15145e54df197b214b461c4def897e120a6f5c6970d262cd26f4c1390629379e2e386390c512aee55e85891575379629e854f1795378e87884809bc30a541244ddf83aa0baa6eec5c907ed) (ReplayFast.packedGroup 6 0x147c841530d9d5e110c847530b85460862984c42519b54c1e2c08d46a60b083c0e85301969a0e0a97ec2d9060d4bee081813892eb15f44ba837ca5f317244a252f7a1ba09f297ac3f10d4a133c28e4fc38a7a3f0a944c68f12c542a694490a8a5db317c0af897aa58f321c6468639191538ae7158ea49c173ef47b381411d6530263528522978315246094bbf8a9e14f42a48bbe95e32bc47058bc10a76302291dc57f08a9484627792c69e9b022491d4edb80a6484276ccf4d1db23b6a6facdf520dd4bae2e48daea5d3482c1cd52e78a46040c3e552e3825e0c22970c05309de443409352df9b2a0bca96ec31906360a8c0e452db9f4a3d0c0a08e82a5b317a430e52d785ee19ec8944e0185ba3802969c61316a91c4616c8710a35f00fc1d791af014121ce19c8872a5a31b0452152cf8d5635ba965c433096d3dc628791b49693019c5a44ad789222b5a695cebb08ba3ae24faccbf1ee127b669589ed13e94b1e0298d5907ad3d3604a8ed91e6a09647a652c5812a095477c52c1867e0cbc57352bf806e00f401f8e70a57b0e6c87952bb803600b4091511b820a446a4f6c9ed1a560e944f152b98232044c67652b580a61e62695cd2b13d94ace878847aa5630d545c14add891e2b726f3c2371bcd398e1d58e629aa304246a852af927a07ac93f4d7b809635ea059c04b01654ab61cd83f89953076465452ab8af235ba953c691218643fc34450e38cd619d4871529d83b24a7417952a3805a00640fa529f80a21faa94ecca70bb53cc626a83f30a45333e0ec8cce96af18cc13e454d8af216fa2a1cb570a8615242a68c088a872d5c2a18c38982312bc873454396ae150c6084e678b123122727c19d226133f667e8e4f1e62051c7334e4f829a050c72752998cf21a1c18c4d0d8d1a3432947c0d904294a26701840f1d8d4a1e31984baa4d7019493552858a1a49da397c2890e5d393607e84be99ff393467f5281899e479293fc63108ad49de0d1859ea4eb03dc058447f8c6611fa939c6850cee0c5a938c2f7020e012c0bf80b30afe048a863c0f5009a02d486391f4a4df11ac38447e581de1f9256bc38915ad49b6880847aa4d706fc52e45938b56164a075c03b081e03aa934c60107f5499e25d925521c517be20480ea83bf08840da803901d6077c2f786e8841308248bcc03922f107260e48214a4bf48a403d5259808e450a3b5c48708021daa7dcc38f1f71340e25d925501fa340a92ac4bb0af612fa5a7c18b169d492e07e924a8c1b18243068688a1ab062c86a4db985c636e46e25253892a17cc1f3524f844a23ca925c29b01b5491e20087a2a4872d9412752418c0e085291ec50307d504fe0cf813ea46f12141c484488eff196c3bf424189220902868c10d21a145e68bc8074a1ab122486a5235884e181c1fb523380c203e406d523183120a1437d50a381120a2c8f14a5d87262972627c1a102711d5e218915281d703ac03a472f81121cba0aec15d06e606243ab45ff8bfe313a7dcc41b19b5380e7018ebd0812428a701c401080a3b3a60ecc1d0a9e380a797c2f716e301440914a5f97562ddc1aa8b348a232cbc5d4835516e1142628885090d1129565338a5506aa297a67fccff1cca3ee40a38f2e99ff33fc0a481531e493cde06690ea9db33b6412b82531db93b6676c82551e6d48be85b89489e5304d43548520906320c40a681471e5148b635d868b0d1e16ec2b64cb3995647fc659522b8d1a1a440df81f6a45300741fb522788c233ea8ffc04f0d1a1a3c1c891fe894f116c2534921a44e06bc0d48920a44f27340d38926972303ec03f4b5f962e2d7c1aa8b9096c72d8c58d83551729264e4c98d9d139d489607c8080a44703e403f5221803600c41eb521b899e36ba193c697064d486631792188e7f0234047873ea43315fc1e58480a42f0f1c6a3482f8d8620ba427c33d0686213a3dcc017005207da2b8c4410f7215c2909c633218d38ae7d781411eb106b60d6915c9c5338a49098e2504a638aa909c25504ae39b2748ce7f0c4a3a42908c4ef07ad48363c791c89c5338a473582591d25482e018802f05cd23b631883cf11d9481e13d917581ea02ca6cfc6c30d822c9a53ac68d0d2229d255fd19f070529f6346868b0c45211e0148091002e02344238cc4949303ac0748db0841306d411082089443266c55f81d71491260e4c18a7d03aa288253ac26d03e526066cf868d0d1e29d44c04d9f8d1a1a3c6cf4a7583b229d2523c1d7148d11a623480f70975175e8ba85d69b770a441418dbaa40706d41418206a40346543be51ff88d60f628fec47111c547ee346868f0ea10c7e353831ea3f335cc1f886228ff31a3c3fc51f783b20c8c16a8cce8617183c8f8830b0d1147ce286844aa3e30a8c32a51efa0c600ca8f6c68f062e0c6c0cf90d3102a04e27ffce7708163ffa8f4c04b0171479e16f82f6a3cb15fc1e5845499df33bc01951e180b2016c02f8e489c7706340c28e3aa3af475c801848b1ffd475e2438495200d47562d581b0817f01640748281017d1cc61b982850e61474e35e8278a32716048c951d1a1fe0e4400451cf8af215448e6c05308a9351e2678d46a15719e485551cb8546084a8e4c18901de4a628e3c2a1049d1cce24a8732a38728cc4d181db131947060ea81d7158d1d5e0d885a90ead39368e08e4d028a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45f27c0c01322413dfe0098fe69ef7004c86d4e0180263802614c01318513cce00990c29527004c5494e1d802642da6cac013205d11f6009847c9247004c491479780261e5a383c0130e0d34ae00990c89a43004c86540db8026036a68ec013217500ce00980328faf004c85c47d18fae1f42438cc8f066e21c266fc63317312f3e14686fa979746dc43d4b4f8d8e2f2a4a6c94d1f4d29e63198782933b0d4c93c492d9a3a323a45bc8b71899244e70e912a918b18cc057827a916f2d3c3e748a99b2a2f3a450c62f21cd226e01e8257036e027c949872290ef140c46f486980260464862483f94660cf44ce480181fa24b22fad0d10271141e6958e2e875f101481943078b8e17d216dc1471e6507f61c383ae837718bc033c57b1731019684290250be6425a031c22d044e3f8a030c21d1935008672d8eb10b563ab200ac5632255004e0fe8021002a004c46288772256337c2af812680af0f8431c8eca8027004c197883e804702741304013918a004c0118cc3116d004609780108047008c489806300c233fa011cf7b1142004c45484c31002226c033806500c6018402b85311efe337c434812f0d3a3d8c7a18f5d1c8615940118c8f06fa34843d28f2506a63d6c3b387b10376039c1c3803b060e141c16d8493031629e40ff918e9eff005401081269ef707f47bd85610af244a433c912d02513dee00988b69ea3121c1f242ef8f8e1d74177874a96af02bc5ab4f2b8c62427a789c8311d4d244e2b181fc9137226c36489128047008c0108015213e048a736c2231cd93bc634f91289cbf20c4723ce4717af050c72f4b598d862f5a5a8c29f24352d2e5ac8b4b09422d425acc49d09462d62510c98314412b16312905895772aec5624d35819201ea677c0bb21fd2d3e377915c94d702ec004454384a63bc2095c12b24b1129e2008cee873b118401f8401070e1dac90083b086bb16ac5a7430f81a20d9a135ca8d05622ed2095d187008e43ac0678b550d4e03ec06e80c924a206ac8cf8439061e04ac21883ff245606fc0348061246a185430985fd0c0622cc0b581f705ea0c6465f830b23de42e41ce838504d643bc2de426b84a2180c2f8859b0a8629ac1358d351e260d747d6814320b90d761ae90af216a429432d84a686bb065479581431f9a0d747eb4f2ba12e0d748424f13a61a050c7e8435d850e0d72445c2871115129e3b5878723ba48243cf880d094e3c4a77dc18711153ba624a83ea8c93122c143865b0c9122ce3548523116619fc3438c049dcb185c6b74a8b85620aec5454edd8d2a473a051c48508ba129494b80a29a6b0224042808b1df533be1c3835c980b34d467747718c7228f21aec05f092a477a0b4c18f06ba0d2c3b8919d02d10dc6602837106e63d4a602cf5906f23d524ebc6c118090c3e023922b037e467c8c390eb035603240678b550d4e275c18786130bfa05ac65f8e3b1e8a47ba4ebc04721d6033c5aa861513ad3b5e1ce8f50997f1ad4535d2b704f127d665f89f51dae3b924ebc04721d6033491f804721d6033c5aa8603246a461c02390eb019e2d5435385f101f603740d5919f08620ffc91581bf00c2184c0b581f704a20b7418c80bb265a0e147a28f5108fa13441ce8175030244242be838314d6275c65f89f51daf11847bf49d7814a150c7c089d71e5529ae76f8ee91dae29ac76e4f2b8de21bd48ee864707ce12947bd85af1e554cb68c3804721d6033c5aa86a7019248ac0df85fd23dd429e3198c1094d70de453545418a5e15045084e51a0ae13f47a949d7890e122c24290a6931b28fc4c682b713ad119e23387868957122c32d84aa9c77040c92881389c7338ec72881871c71497e26381f9062d48d621392350c0e00c492f80cf0429237e86388df10191d36043874c969f12140778b4f0ea94cae2048004a65303f493387c2a64f033425f45db8b8607642ed53258b122f428f7c061008a47ba990cd99134a293e0eb81d9149d1dfe245877ea28f067c1be91469bcb022414091e29b2b13d46f2853717b1255e0ed89568e7b1cf41184bcf9bca2f3c2a58c38866b07646ca8334a63f4af4307481ba3ca1a0c4a24335866a206a98ec55525014c6e363828ea6332d9413a53179fee417410e90249e53165c7945313854e0d9a988c02702414c3e1fb88b29a774a641518d3aa347034c85b91a2a45f01542f68764a3471aa48d1922ea48f133c094523d87fe01d28abd157153548de34292dc999f41b4829865b20e52a9e16b8cce80df038c037428f851e275419c8aa6851f0cfc19b89a085170a3c145900ea43719ec33986810d0e490a8fec10d027d473e34b8b1aa3371a7459e513d892648f2893c68f243502fe04480be832f122c0cb50e388b648da869c57b21c5431e24392469ebf09a47af50a9a33644f24a3c08d128d327627c8c9c936f1aac4db50a1899e473a84ec0f723f911f6015847c87a744341e9502b85ca434a3b7c48b0edd242e34f890a812f03b404b4d9985d23662120c05d048123f634888fc909f213c8504bbf8d5240aa538cbbf14e13e2e2bd8f8a9bbb172c6ee4dc585c6371284dc051224d3e0e13690c6891f123c22d85ab088e3e0c3904eb78af616fa150c2a1127534ee33c8d3a9c073adc701840b080e100c75d4eb7a13a3adc208840d1d893ade84d84131d6d4276854909c8a3f) (ReplayFast.packedGroup 6 0x185466187af0a524b5c8948679225634fc8d38a07188e14dc0088129086233fa503d1a7140e14c462347af99861ebc89591a71ec62ce40978c468f5f32242b187ae940f2c4c5038c0d1e85281e5898a070402308259bceaf080a421248dc3a91c3e246a480c901166e2f942a3853b0a96309c6228c6d121242e431185ed26b12cde294912b25ae2da48d3925919fd2406480815525152c962f585e91f460bda51cca2f0c4505560aa8c88944b17b48f29259096e2d02008cb2518ce28940088c34945f13bc675415582aa1eba3f9cceb03d62fba3d7c6c718dd055665e815525ae3744894869f0db610545f346dba2521a7c33c857902524b645cc441580a2048c01783f9210a236430e8eaf0bda1fca0aaccbd0abe467420a8b37184a310c5f184c3025e13743d786db02aa01cc51c47e387061f8c1be4415882a192c65e855f233a469c1c18b4d147a311c7058d3100e6390c0978b38882b32f42af919d234e10545898bc3181a281c03993011c8510563088cdf17722ff45ee8a2f093e01cc20a4bb98c22157c66f83d1197a46748d38bb907062d347894cdf8af6157c8ce838306fa2d341f18cdf0fc71f8c0668986a33b1a443f582dd0d463cbc88492bb0212040c1f1919d06361a243c8c5fd21c910561d284150f2213825d8c93d1c3a205252dca5b19da2ec214acb57118a0a5492144b3816212cc2df53658122023413d4e959d563acc3128e948793010c432827c877707ac6658ceb05ee0eec1e48f32a6c718bc45653618af2485a9a2d21910364d148f2523f874648fa9afcf3305ed29860d48a60a6bb1724893535b834e25429acd31f05ed4a5e2b682e08ef748c43bd523f89821f728fec11b022a24f27d5c2251f5536761129052948b36744c981d71489475633d82e107de3cca1eac6a5099e15441ea4969928a486494b495192a206bc4b44fe7822e047c7f34399873211528cdc5c9247d12ae07884aa8d2b1a548cd45938912164a3d6c0ef0f59448e07791d49b37366c6404d138d6e448a67ac30d23f932a60c28d13030e458467a444f84fa113c13d433b867632a2797c2dd1e5d1dfe143877ea58b0aac962523181da48c23f2c18b0fc9164e0c5859284130884104415d81da05723d6c4870f5947560c591d4800b08940024fe799963f9a183c699060d3dee7bd933097df014c3df4aff803a02b40298de2874f0ea41d38aff025e2fba9abc6850cf6194430753558d4a0fc426785530f950cb6360832ca69b4d343ee535387522bfa9a8c691099e428408b8f48861f034c1875313a626183a9a7c4bf08f530360978c0ca69b0ee48655349a69211529a5c3f10d4a2e229a4c4d121954d1e2ae8974a68b045c2688d2aa5eb068c4c3433386664bd2169c26d05a54bd61a289b49f870ccc7e149d58aa64bd2198c54916290cb619689d506622bba9a1c6c9138d4d060ac91baa67f0b54571533d9eb2052475248779f763edc7778fb11f6621dc792533b8b32425299cc291037218947a649299252262404e89f8a66f066c0b753358d4a0fc42a98b89899e4b9a4c8c33d066626425adcb8906aa2d6a554caa914cd4cce8a3837d0346149a170c68705c21f2a998c2f702323cca5b8c2f725462dc2997d25907c54cb69768b7aa63f0f0416f90caa15f1a3c85743d587aa0fcc973530f8206313a949c2dd03ce07bc949530d81ea02ca95cd06302454ac626b9170a4f30f0493c52af8d5630b27c6c23702be3e32383c37d0b721c1c2df52a78d82290294bc5cb0b9a432a928c6770d0a19f4341868d25ba040c09c80d9033e49422a0c2970ffd14d62a08534a5271f5c52c52798b920f3c50144bd897a0e0a794c4cf0aa23ca2928c5cd042a49ca8b8c6a922e1492e69585cb1c01491e2c48c6aa47f172c98745718b8e15c291ac139063130a61dc8c28a3df1b2c4e851ed868a0d0c4e751df8062473e00e81f4a3470b743f5896d062d467616e8318a32725b48c3d2fb063536666cc89a4907f1aac1a2883ea2fb23ec8544a038d1e1f5c5d84535940214d4501447d803a11f2865c11f219544b67b081411d59448613b90b704f10f5685083d4a1cf42842a883d587aa491a5e0c53d1781436e68e85bea1a304140b840139e5e4aec0998012a197045c01950c989a202f2862c6c118fd430e081831aa1770d8406d4edf813a3b7a6d7cd511b5d42e62a89246916f075c45b4bed815e160c0c04b3f8af6337a58ecb1d17d925d664f89751f8d2b9e85c8ae721724ac459f50b996a60d5457e4fc19eda3ad40a08fc0a16f01340fb50b596ca0932768c333068a26aa334c7c50cd23b42857c4cf1e913e8e34381289e7f033c25d45f98c0617e48f648d59e7e23547d181491e4142960a082211f3d3c1e76f8f3904ae3d3a4f3c3830fc60df24f0c9e70d8e27824fac9f50a0e051c719d0a511d723ac22e845b1e0523ae83b84611e0d141e28388eb08b6118471950a59e12422c22f90789ea73d4c79c822b1c85257e4af85bea137067c29348b38d061a1c98f447583362f2c43d847516d502de07a80b68027004c4594c058026301282cc013213540be00991a292eb004c4ba4fe780264aba6a8c0131aa133b60098cec9e93004c7a44fe380264ae27ebc013254d29760098a5c8653004c1944fd18026492a5d8c013176124f6009893c9f9b004c8c94fa78026)) (q (ReplayFast.packedGroup 6 0x741be86850d021a1c2b487658d2249145de4395a53e0b7418d8319257607d430890e482ab07a42b487f30a52015c0aa86b10c3a304c601837d12160f5c3b28395248a183a485c5690a52015c0aa87f30d6218746098c0303d20e0c8fa826f0ad229c4294805702aa1594091802f0d22491448590f10cfa2cfc2da8b07065e27e64fa89f8960f27d45834c1394e20b745178bc30631303e7a383d6981b120c5f94c03a54a452c1bd405791b2015a5fec02f003a048a5ebc6c116763f0c6244067a64e453425f405780ae1aac0334b439e823cd43128f3c94e3469c16e8608945f0b74353831706c20b74353918680af015c4fbc04500f603e41c1405780ae019e31086230b9215a4538842f00ce276e8d38cfe8937181495e40678d22126a02bc8d900ce2f5c30e864b00ad0c1e117822d044e3f6a02bc37d0baa0c1c17b82df0fd6085c96b868119ea2d442b287bf03760074029804b17fa0fe42288a2f17ce2c3c283821f13ee276c4fd805713dd28be5a189f51062051c51789da97fb1f041c14bf1843e39fc12b8e2697cf39cc73e8e251cd239dc73885f307392f9673a8e7d0c4a39aa5efce731cee10047384bd780ce2f5c5eed24506f92b6e56d8e8a97af1efc00e87eb05ee1a1433d86810d0e1a441be8bbda3e2242a5a1c22d044e3f947ec86251fbd032e5ea932517b5019e1c1837d060e2d0c922837d0c221a7c5e180cb00ce07a434f91290aca14a40e98123005e242c33e8b3f178e2f7c5de8e6117a9032e5b8868505be473c485406784c607a413782510d3e18445e191f50d220bd40918609005e04141eb8067089617ec47d906280cf1a7c89485650d2235dc33e85b500ce11440658b3713da20c25e1c691229617f41888f2f1727418c5bac30302860c025a7c6c717b52b6e74284011d0d032e8f08b131c722b6c58789010a0e100401f80cb19f63b2a03cc0791d4618947494b438c3a07ac1be87678ece1f8a59bc227075f0ebc207840920610ebe1d79036962738bc71a84011c612c468068cc920292c3e7488e8895b73a5c76086251d7129be0a38a2f1edd29465eb8f6e945f103c2028f78944b38840a18e22940f42a41bd49019da63b343128e988a3f0c1c038851e905318d46de847a8ff710ac1fa840107f9147e3fd851f11b20f8c2bc8b990d22188431181bb0bd6178417b838306fa1a1c33d932916860c2a28fc7fb0af223641f18b990c42188c0dd8d0d0bd217ac09682f70fd6112c30082df234e093408f8901017223ac5f88a6f161604bc783412d8a3e04b44148eac8ff71fec2a5853b18712406849908b0c4a410a2d8c5b11d5a101c75445b1881616c23fdc56b11b2341c75746db879612da20ac62f0ff501c6038852922564b5c89491a70cf219d434f86db0c9623642c88beb1a6210522c8c8d90c3a17b48f284b707f6380a038c59100e22404894869f0c96425c4dacd3117d524062c8890111b20f8c4da85f98d3e4c0c1be83830bf2261a4dac59106fa240434f88d907c61a442fc92770706462415e80d1116617443448b1317b524063258beb1a622d3c1be8767234e3d9c1be927721320fec397c503211116462af8dd10db501c6348807125ae44a433c8a2521c101c62c880710d8e30ea038c07106f90af695284f3057a0bda038c72f0d3e23641f180710bf31a4416e836108fa4bec18d84e30bf243cc2fe830a80e34cdc1f1869f0d22469c93b8383167249144c380d10ba2240495e8b5100e204bc472c6c716511cbe1be87670fa21f8a2c8c37d18921cbc46c83e30d3e18444498691136a1fac16e835f06c211f40f185f92196093c2cf809311ca16424dac69f0d2249dc922918901a217441c1890108964af45a88591135b281c63948938fc61fac16e836123251cbe39787d1945e1872397c72f0ecf1fac16e86a306be0d845aa91868e5f07e48d383fb0e5d17462e785d121951cbe3b3812f1e9e3d741f0872e8ecf2b8c5998a5307c208dc820472f96ea2a1a183cb93060d10567b381491d650c1e20a83070ad2188c95d87f3049a3dd4822449b9e5e1a9c83143a7966e41ea183c30717a20c1c1d3861111b22f1c26183e309362cfc5de8d8d17bd126e5ee87e2874f0c1c3b38bdd234e192c6988f6715fa04bc5e8430797ba1d9c18383a70c22469c24d8893187d126e46c83e309861f8c59f87d1025e136c59740718be2390c7a78f1d1ec23d940388073093610240c8872f1eba181c7a143a797ba2f8c30e430797ba469c183861111b20f8c1d38b3f0fc50e9e1e887d1161e0e9c7538073135a04bc50043078c3a26d43f98c13025e0c1a4dac64b19263d9a3e8c3d11eb6390c03989ec860f2c4456d8a51060e1f446f3476797d62f745e18767136a224c61e49b597ba2f8a449c3a91a16224a3b3cbdd1786323c3d2876711b20df41a98bdd0986469c65a89b500e6390c0978b2d17c71fcc3f14bdda33a44aa5e1cc0f234e2c540978a0900e62bc646c8e42936b26fc97e89b4882b2f0c6b78af10aca44a496b869f0c9610546989096978735bc578856522524b5c34f841517d52ee624e8c02967339341c1476580aa1d92589c6870d021a145a8830b089616449928bd4940f399c62f49018d22183c18592a50d0e0bda096c12d08023a9a3d7c4c31891004600889008c130bdc02890e88863182418d4011a516) (q (ReplayFast.packedGroup 6 0x39dc10f8e8a80af0b7c2ea84b70ada30748bd87bf0fe60b8400e804b1bc2336c228892900ae147a494c9bd168224a410f82271cf124a62fc90b31e2a413c858862512510af6310838300220af44fcc2f513e34d7431142bd8c460bdc16f8011057a0fcc8658ccb19890af617b868500221a9415e91490c1d27be0f5862280270b74348856d002527863528ced0c1d276e0298b48937b30f453848d3a2021adc33a867f0b6645cc29380d70301232e0c281872542458418048c5823a307421748af8f8216fa454d1011abe1f2a449c4ef22f520a614b86548a1317ec28447ff8e3a448a396c1e70b9236ba394c49309123b12320c02f07ad17e62fc849d094627ea2fcca27093e27ca250c4550d7a115a008c8d9002212842fc811d0aca19041be838305324a6c3944475834611d2394c0110bf2160c37f837c8c830df41c18299193e1fac9988031221e23148cb8635a22a0b3a2fcc0110c6a0e0c08c85f90fd60b4c39445f9802204642fc863506fa0e0c2be864105a61bfa394c37d0afa1bfe0c0819b120d19061be838305ee1a0484f89bd232e2daa31ac011094204742b245f98022128408e8568894312842d8d12b13b516b623788ae8b231a445e28d6e8ad71724928451f9d5e423c7fb90451e16409412b81de894300442508f851add128600889750022047429f842f096e160c311862f17310ef6993802f08d245621dac96d145d0e765f48bbb09422f62008c8d900210d1e2d88c2680e3128457b401180e200443f587e2837b308474140579da20d1c4f4401180e2015c00881bd198a224c02b801109de1a4487041bd802217b402b801109de055689586228023015c0088155025219e489485790cfe06f45cc43479da20cbc57d42ffa2822d9c1bd415580ae00442af80710af20b6c0aa87e30c4617542f58621173217c451783f508560b041ce860707f90b6e8fa838282ab0e0c1be82990ffd004602b851f05ee0b7c03887eb198a432c3408011263e13c41de8c0a8023147c17b868700ae004496b84550d7a22b205cc3ed0b222942008c51f05ee015c16f811f00e21fac66290cb0ad61a4434084ed0d7e2ce400886ab070a09348d384d906da0ba42fc86350172175430883fb042e055453682db1db2051c71442db86fa0a6432789e103c22fc45f341e1845a089c16d415582aa29bc5ef8b13043e06d495f81e10e521cb42d68641068e0bfc7b78e4b08c20ed22fcc51f05ee015c08f80710d221a0427686bf167225a42fc844b10520e0a2fcc51f00ae15ac4b4861d05ee0b7c3f586870d0a1a44340867b0bf230d22c8c1431196392228fc5910a3e18822c8c8a90a3e015c89486792256164437f80109153015c27788a90a3e015c03883fb167207bc0f385eb0bca0e0c8fa8bd321961f5c1d0919917e522a628f861c8dff2bf419789ea8a3f0e0c28f8ef100e2015c5e986ff0c46224e0f387d18782432a37fc51f00ae01c477891f50dfe1f0431185d505ea17c434887d11126380c4548c0f0b32032c4f59095044e40f2449c44b11f6126a3e8c1e7254a0a5c92082cf1c060324454842f25251bfe2bf923b09a2234c6f1451f80e215ac34f86110a3e224c1bd451f80ae01c42b5861109de1a7c8fa851f0c6a047c27681f502d61e0c01891628a3f15fc348811f09c607d401890f50d6a378a038c0570dfe01c43e892d70c4101c602b86ff05ee1a0403885791a1a28e428f407180ae1bfc5a886310a3e01c41c1451fa5ae188a038c6ff05ee0b7c3f584f3058e01c4225935680e3147c1be40118d56015c03880108a3f1bfc3f591a70a3e032c2cc8cfc8a3f1bfc17b805716a21fac2b586ab09de099c08f863322ea0b7c27984b7234e147c4fc8b4317ca43cc0158fa7034633f44fa89f313de16244f84be58d0a1a1c1d08f3313ea208a5a1c21f00e6349a4fccc3f13f2310c3008be5028e2d0a621ca6f17bd30fe0398e3d0286395a5a8c2f705be45dc61f827716a20e0261fc2f7023e1a1434082c922ea49c44a28a790c450cce36083328dff1bfc0f5861c8dff015c37f8c3f03d2078c04990cb07221f5c0948a398abe28e261fc6ff00ae078c04990cb07220e0c8fa82c904de2fcc2bf8dee8dff0e0c0f580570c461a7c89484ef23ea015c13781eb0c461a7c89482c703c61bfc10988fb102713b43c1451f8a3e004237fc69f22520b1c517811709da138c37f924102e21e0c1d092a106060b0486581771025052661f902502923d0a61fc153028e3d2a61ecc3d1d1610448194c3d882610347424c39803a0fe261acd77061613cc1bd4c27a10a34a47574c25a54e290a610d01f0812408a609c21f1d1d303e75e8ecf1d8e0e7471b48e99d7e23a47644b03a6a62c0a5dec4f323960dfa583ce79200a10248004adb80a60f5a538ca711d192b1602890f50d1241642e581f494e340d42079038921717b4607407980f2088c1128e9480f301e481f8ac520bd01e611380788ecf43e43b2c7650446089c75047659d1a08bc80b43afa0ae41542028e9c80af236402b4155875e2b6a02bc05702aa1d9496b928a8ecb015c94581550d2244ac870839583d61f8a033c067070105560aa87eb0fc61fcc30e837d02aa15a43df801d05ee19ec34286810d0e1fac3b2415582aa15a41ca861106fa1d9c2b443958ad229c40aa86b1072a2dc430e82df03ea) (ReplayFast.packedGroup 6 0x13bc3a84791989604bc59e414b82a2052a3a8cbfd15b51cb625a85be8e37047c26d414b82963c9a1dece5b077a3ec22c2cb6f17460d545944541819e194a293d20704ed147e4248237111d0e765fc839c82a73f040a9933c8a1306a40d38ba089b71f5c9a643ed8d922faa0a9c14b02a639121dec4051f650e568368f6b02863efa16dce2b05b605340a18e4485b73c9c0a38e5c857b4b1c32641ff8c7231ea0aad1451a72149a02bcc7518c21624625401191b20042009c39b0a45004600980570022327c2be838306fa0d841af890701c303d406d401180ae1fac0088013023a055407083830d520b7494f81ff0c220bfc18b88fb06c20d7c924892317e507fe35b861d03fe09440f1826d1efe0b041f98d1307fa1adc33e84f507ea37fc46f83bd085507fe8ef816b121d06c6285831a82ab015c3f581d300221aa4009811d05ba4a7c348815503d61e640d880930192381c933862316d214a430e81ff057a227c45888a51a6e22d215ec69105ba1424049808d057a17f447e8b8b098227d446188b909b622fa15ec12d01a6024c04680910d520c6c59b850f0a0e23a41f68651117a230c2d5890083ff208c41988371a6e209a0d8c05705ba004400986910fd605540f580791e8a18720aac01300ae044c00887eb02aa492c5e9838282ab015c94f87eb175a015c94f82dd00221aa4009869102261fac562816b0d060c6c5c5815480af004c00881b112ea0e0c1be80570d02462c17b8597254a21ec46988fa8363015c34082f7072a004400980570d020bdc64887e300f2300c30e867d0cea19fc1f98d732606167428f40e18ada231202bc01300221f8c07081eb19d6332c69082f726620e3c33d805681c3038406881fe81c3004c00886230fc61a443508079006200bc00e84d50c3a33b41f98c350d420e0c1be81ff05921e5c84d4079a662078c434405786fa451429381a303fd004e0088013197a01e434082f713de015c03c868105ee1adc00982db22760b04503837517a60384880800911f60d841af85410e3616ea070c02501aa46e42d183fd00be0db4181837d119603840bb9245036210f438e8495179d015e03c868105ee00440098cbd13de01e434082f70cea19fc00882db00ae4404503837d2666462a03cc3830b0a004c008869106fa0d8415e86a905ba4a7c3f586911e5e4ae4304802706362d9c2e48fa700f10af62a8857921720af47e786be8bf332f431045858fc6161468687f309e23f9a2c2c013002210c665e8622857b15442bc88ae8027004400986750d020f8c17b82bd0862072c95d860912920c6c5e190e488630af4009868105ee0f8c16d82c1167210ac17083610b3a10dc18191b902ee16ac4b58345124d0b8635b86b50012474460642bd80261a0417b805100220e0c95288fb057a072c6af8122857b004c34082f713de1f8a02bc009084642a4952806a8027004434880570d42072c009929f05ba4aec95c860922d61e4418d41ff937a0e0a009c057002600440e58be28027187400880570d42072c00986910c221f8c31982bd05ee4ad495d81e903fe36bc2e790f105c20e0a15ec01300ae1f8c31982df057a07a40569176857b0044350868503961a4495c41ff811a07fc5b9405780ae1fac4f7801100ae4a7c3f580130d520b7434882bd00f2182421892b8857b1a44267811721ea2b1490c81f4845f023404980c9269d07fe04980c924aa11ea03cc2dd16e101c603c8b1111fe08bc58740578c42004c02b81ff0122023466291d300e107fe00881ff002617e402882f50c461a4439640578026015c0ff8e4d0ea216141ed82bd23ea1dcc23d4751802e02340498cc508f6332c3a8458583fe015c00980110d221a9472685f923ea014417a858503d61e64936458585ea1a942c28b708bf30bdc4ed93630c45161617a86911a422b143448103086315b48cd42e1a3ea393423d41ff85c207fc31042e1998a332c31141ff8022015c17082f700a24aec0ff42e180221a9494b41ff8d4a35442b692e680e301c466240578026188400889f900ad01c63198b7280af25a4311401380221a4402b87eb253e0b74354801303964ae4304831b0bfa0bfa009c01100ae1aa416e869100260e6c1fb801100ae4a7c00980710d520b7434892b90c1210c2038c2dd102a377431140138c42004402b929f00260b744f840138246009c00940578022015c0e5882900e207fc30e85eb0b0907fe0088b690d2214241f9838306fa1f8c4c381e901a23cca038c01116d2143428981cb0f7e007466d83f70c22181c038838283c30b8411682271fc101c600881cb0f7e005c3f18fa703060944025803517de12dc1be819b03fe27ac03881e11ca600847168e5b02ee25620f0d2db0442429479c4071896e0784170832f15f201c457a41ff896e17e44fd883100e64b6c7058ea71c5a3ab402e81ff244d20c60398ea71c5a20c475649fb80e60b841978a251c8e20c62308b028bf312dc4f685f910623aea414c05710520e0c00881cb0fc609bc2c2c5850f0526f64c3837c9053015c00888290022072c5f7861d19d61f8a494c12d017329bc05c482985ee1a1434381cb25761a843488bdd1869147e90e8526857b48a43df40578c420e0c00886910c46172402b805105ea079c0f58bd31b5d015e34880110d4a0e0c17b86871052188c15e805685c3)))) (q (q (ReplayFast.packedGroup 6 0x22d494540a9896202a23dfc4250c1d165e2cb807a8edb1db478e81951f2d1db60c681911ec91a5e19890588b2f03ec05443c38b562882198c0311aad06760ce8bca82e30ccc5768171066200441e186971b3e3e2c76e43c38d5635bc0b885970c660cc400886910af61db436087bf0786254a3dfc5c5114a2dec61587bf18bd1db64bc876d16f1165e9678331002205c493188c30b2e22d2461c4af0af615742df48b58d5630b41b292a70a923c8a452cb17164215244614331a4c60cc445286c31b3e47dc51548a59b060cc60b883310d1e22943198963124e009449b8a9b157a057c68a48a59182498c3608b3b1d3e2a32198d26311820cc48fb898711690cc6452829f0d820cc23b6c6bf0eda057c62e49878a920a7a4a9d0c10fb905c62ea81708a7b1b4c0bd4171a59e275c5768333129a004419d87f500a205c40f183d59962136a0b8c7f5129a004419d855d0d821aac6c492a312f60d9404e932d02e23bb430d853d07aa31224a6c9271181251e16b933e924f1b0435592a7167647dc94542398472113a26fc3ab09bd0cee3558b05124e1fac889833a924f0ccc19d48ff8d8223fa486c579225d240601792b0915f089445742a9a202002469c86b70346168428685bf05321a04154867506d60c6c2108cbd0c0e1882471c6b70b3216fc2578bf313f20022459c0ef21a922be243932a90c329d47c147c3909609c45e2433b90c21f0c95386ab2516171419d4861a59e23043f58861023a1fd43e14861918200443f580810d56218408b855d02e21b044eb928b1962317c996871b088200c42288f990c3614f44138c4890c323043e187eb0feb1aac3609011124d1f0e04090c48f5f076452545978d8240422abc3f10aae3022272d20d07c9134e2a28c2c863f04cc96e40e5989e16e2051c0e5014508e6025898c816f19f422b408195da0204309823901020c7c1e380b70c622184014808d22ed02de040831f047202dc35584d306be0d846b78581193e157486d44d381020c7c1bf86ab04720f1c9918d6f260e16844b4431f8472020405b894906fa0d7c1b084d322260c7a269c6ab1ade131e64f8d1d12b10c7e4db86ab0fea1b043d78c2c849b1a0c33e923684734b3c04080b712920934294823906be0d8426383c70af21f74269831e8473020411c84c7930e093604080b7129224341e385790aba1f74269824d06be0d8418fc121002e436a126c081121a08e61e387dd0d0649fc2bc921706fe4c8c2d0912e8103020411c890084970f3c1e08bb0847308e41c18579010214a4457423992a602063558d6f070602041258c9f0b0225243469223047218c435f886125c210ba125c6ab010225241258631115a44346b786310d1a15f45e28d1324de00248bf8e1284971aac6b783830d5602043e0894d0b9215f42df887b0ad214342cb884b01ea251c3e18d7281030e0c05b894d0b92092c164927f11c60204486863104f6172493f86a70d1a45dc95b911111f62d9427286be84971aac6b78239921a02dc4a685c90706092c11c894917a6488c12690b90aa210bc93c424d8d561b0444e8365163a4a9c6248b7b05ae377a11cc2e3260907e635381f9098e093411c90b5039a36e418f85191165264626791cd132127768888008932337248b88120926b184c60e490d921a2524889490d929223e6355889d053e30b205bc94911f202da480c6c113e121868fe927e816f02dc57689230c621a346728861178a4b3a430c67d24fe21841f140b7816e25244c88345016d14e64ee853914011fde1008c22853f197c68d86ae816f02dc4a486c1053e2a5c80883310d5e1fc43ae87a713e90a7e05b92af12921b04568869719461bcc3fb8c98816f4b3c2bc80b70aba485c8d38bd6816f15e405b86311a1a19f4888890d24fe002429383c9229e071c14f88e311f6105a05bc0b7129223e61a28990816f1b044a4868d140e02dc911894d0b92404495383e311f21bcc3fb86af13de4284352816691f323e448081d505e5240649a8ab3155a02744804a0787062bb24fdcff71d5e08ac82e49f9834616824facca305da343c58a49f18a9e2d624f7c54f0a7a2f324edcb6315ce0f8452f49bd833a036a47cca4b11f2294a4c6c5270166033c127494992920eee57683bb0021261e2a492ae92d7004457649699f8e10cc43d49598aae3e124a9c54f0a922f1a4a6c6ab0c410d0e1a1834513b125263f5892291bb151446e4927985a152449343d5a66a0f5245fc9230fc622fa499cf731fdd249e3608c2b129a275a491c7e315d922fe1b182cd117e2edc1959052920301cc71647f5985a2f043fa48ff8a7a312245fc8bf131923f61c985d291d317f495c45358a6a236246fc6910f09234e364897e918b48e42df48bf95162ecc54588be8cd319a462645d3a1ea174a169c04d05a51efe16c87be918713143fa48bf856a299245ec613002122e62628a0e916b1b0450448b1842e34fc8f348a58d822c52447c2f703c6432a396cd4504320a8c1bf45358e5a43aa295c5351452284c2958a0a90634d0c5044829823e42ba413c11726a91ed63da8c8e9047208c36486cb18c5208e5ce86c717491fce6bd85be8fdf00cc6a881030a4117be01c85ee834f06bc0d389328f7f152426287ee8a1314243df81af12d51efe28489528f330eac6928d96876f02bc1db90a68ea3) (ReplayFast.packedGroup 6 0xdf417f93231c9a0d7c06d80f52566114447d881315b102e605c83d522560e74072861706fa0e0c1af82cf01ea0f341db835f059e03d45a6859d17e607844d043b79a26136a0f0ce4d0a620edc0f080630b560ce40a68507156114c670a90e489b71a8c34583d2879b160c48343b7944a087c1168e58873b28bc05cc12506fa44ac2aa9277073a185c1fd83831c9a2d341db8cfd09de02e21dbc37d06c244ac2aa92fa873b27d48954063940e018c60941e9877e0f3470e40e59e36032e0f480e50196247a0f4c9130f860b7406585d513821a9c1ce81e91fc60edc03c84d507e62efc6ca8211062e0a9c30743b79fc604643f586a705ba05ac6c98317026a0edc1b382a723f10ede008835f098d07a61ce89c112261f0c16e80cb0baa0edc3f581e903c6354425986090aae188a259c7eb03c607a426d43b7873a270448987c305ba17545b886a705ba15e49a890a10aa214d43f591df02d643c418b917d096636221cec9c10d4e244c3e180cb01ca1754474811d0fd6044c08c899b03a6078c0198c15133214c4495839d076e188a1cec39d138d14c65098a3b141628742988ae51a6e0ea44fe83b713d126664db87ea91d327043e182dd133215143f5812b13a618245ba87c305ba1a9c3f581e911d215124e9c7c313321fac0f482dd1382151410780cb1226175426dc4db0c4526663e182dd0baa274c5b8439d873a2662474c69111d1274e4e087c305ba17543f58545023e05aa4e3c33f171d2706065899d8baa186a4ccc33f170d24ae19f8bae9053045c41445458d4e1512489c0cb1add22e619c885c8f87032c44e83390196039452145d986722b3a2e0c339158511ee19f85d8866f0b742e0858f03c61faa065c6a3019644a42af85630a5232f419b847b00221fac0e987c312261eac36688b892271384489911f07522f2245ccc4d0bbe0ea452247c3802232b223dc0cb197a0cdc3e1847b098a130c19c8ab888f71a8c89485630a5211ec19c8aae88f732f423d8cb503b22b323e1c0cb0d4644a42af87c290631a8c894855f02491f0e19c8ab68f4b0764523433781961a8c89485630abe32f419b80110fd6074c41888b912261eac36685df189a0ea44f2433781961a8c894855f0ac614a42ea89df0f4a1f0c4cc89c71402131465a8acd066e274a3e1c6a32252157c2b1868b07aa0e0c42587c3169a02bc4f683d107e91e9651380cb0d4644a42af8529141a287c49589a51382447c0af87a5242a26741be49df8d4644a42b1855f197a4c844ef499993320ce419f8a9e9333272c19b8998938f271c4cb40cb819627e43f581e31471291619f8b8094732b044e8c2dd0d46004466186150b1d267e4cf89d0938f0cdc4e3498b867e262a513ca2706720cfc5554a279c1a2762500c9c3066e26524fcca01134327e4520499f866e267a4c5c3391549262615d82b114951ebe56681d91311076e0ed87af1315076e0eb81db1341170616e899b0b81283e87e914116aa0c6406c813893370b743f58119022605ac87e491ba6361c7638e833f06722a8238ec99b066e27322ecc3391539170695d858f8b1e439486190fc8b1f0c6418b928f25f5032e0658ac088f70ea448d85df1e5a30c2065c6a30baa032c16e87eb00224a8c4b68cc321f9032e06585d503e644ac1b6868b14720e0c1be82ab169a0d7c32882cf01fa11ec5078a4f028e0c1427a81750a52143c28983110626475c50381e1144a1704891818b0b56176438e87cd0f9e1ef436c86ef0b1e447c5398b5d22ba3062507c47b070644ac5a683d50baa07cc97d8a4f028d11ee1c1837d06be0b3c07a80fd141e44ac2ad85d507062d349088d5921e211ec5134a0f870644ac5a683d50baa07cc97d8d99028f283c72b81471e41262656681db131128e60658a2f87aa16041c1837d06be0b3c07a8181022a44c2065c383024a4c8c2ea912b169a072c2b08e4d0b3e37243a892fb21e6032a513c5d503e636642ea83d113da3e840a68e70940f018c73d4307940e0c1a512cf9d044e395a507c143029a38f2183c3071cda39a2503c229043e08b47404a0186723592189c50b062527e63638a2a93eb18742b08124916b0b948b640cb99fa02e605c80ca8d5b154c08d88b48a4f41346f444df8abe44aa1eac36106f90e7677384de809b013493a4343873a31c45dc8be883eb2d9429340e58baa0f540728017005207d43f5911281cb1ab41a183d50baa444c16e913501ca2dc40e2c38306fa0d848b4884a81cb17541ea8343226a444c3f5929f03ea07144b692a3157e004416e85790aba10bc40a80e5062a0d7c1b090da93e30d144cd49df93d6283448d8a148a8b364c08190fc8a7314e4297854513bd27be2ea8a44905f0d14417498da40207f21ead1130fd64b3c1a18abf0022078c0f486ab0baa186c4db83d5131926de2be838306fa09b437f498d8d4e0b7434886091e5e364c2fe8b92930f0b7401380d1061e48d2185c6a705ba1a4479786090212364c18c82110c06181c2fe830b252a02ea4bcc30f0bfa49ca4a9c3f10d4e154c26789d50a4604d42ce4937a21e4adc18b43d7802e00ac1eb8480924f0d9c94c48b598523f323fac17115d912c60a08cf682e30ccc0b8894d096204743fa44b18d5625340b884b11ade2296057863300222cfc6898c10896305c44a68011259e04747c58edd0d56)) (q (ReplayFast.packedGroup 6 0x48470e90c2831f0b9488b41318e1a183a065d1bd12f902e680f8493204d020e02e88b4802b005406880d30106024c0048367019600443f580c9011a005c05c90eb25a645f2038c093012220f4038890881cb147c4844083802a00ac0418289011a005c01480d1017204c466582cb01ca063c18782dd0d4e261c9ae85c90d1a29642e08b8b041a08442be8f7e8513005405c81310106039416e86a7130e4d740138f2e842324d4830420d91320d1440e418f81ca184405c40e585ba005406980d10192009c482830f0e6d020e09880150172213c3088131002a213c05c80d301a2032404680830056005c048808f0c9e2414875853105a20a3c0c78cbd0c2e1c7425f80e507ee128c1068639159a0ce441b420da15a40ec8288ed31f36419478b8fd300be0f7c1448227030a09548e2418f8262005442780c901a2034c48283670a4d04c605c8015004e032c0088131193e3cbc2ae8579164a2e62098c0cb002a00a44e8882f0fb5032e00a80cb02620d1445c40cb8196005400b80270396049a065c0150196009c00b8c9f024104c640c833d1079032e1db8015019602e430b912b0e7e1592065c017262102e600a80cb026202e444b4131867e20ca05cc0cb002a00a405c883313a20d1447b40b98196005442b83391065005605c801506f21adc33f86a905ba19f417f81310fd6079c10683d50c2600441858f7b07e62efc0c79313062d063e05c82dd002a1aa41bc87eb0cfe19f402882ff07de1adc09881e7041a0f5430980110bf20b341bb830b02263dec1f98bbf22624a842f68dff14f60ff402f925f06ea0a0404482f90422180c1b3843d048612541b7818f25e6162a1eac7d10aa24d22106c0b9002a0bfc1bc86a905ba1fac02881310c2618441f7820d183a433a106c0b9002a0bfc1bc86a905ba1fac02881310c2600441f7811d12aa0c0a098c015019604c42ec8cbd104504c605c82dd002a1aa41bc87eb0cfe01441f782ff0be213d4008861507e20ff42c881e3126e0dd425981310c12155c23d413180220ffc1b682f902260f544349131070a4a841f4878b0f1a43ec978916f0262162c1808243062208341ad44b38966254a2c8c01107e21aa43f58051254605ac8d1924513c10de617f801501720de42e48e010fd50de600a80b905ba1a4417f8f45120e014432680cb01720de417f801505ba20a42c8890700a2176434892a3059a05ac6768d931716185446c891b0d06151c3b34683939e1b24518437986f202e417f801505ba4a7c3f586911e8a19360f18daf006617f429a437981720bfc00a801107e24a7c3f586a911be25b48d18683248a35ca17fc0b9002a244c2fc86a905ba249c92f87eb00a20bfc1f782cd06f10fbe875812b227e0c5a1bcc37506ee2aa41bc830285ff1fac16e86a90bf2497c27a82f900220bfc55f83ff0a6a0c5c1ad83751a5619341c283ef07fa12541f291db0e31249e05c8913002a241c409c05103ce204c7004913922600540658cc70bb1246e5bf833f13c5244e00a80b90022163e661861a873b17b43f54015873a00542c7861116090ade15b82b122490ade4c282b7146120c63f488428b1f032c1ce858e8b23281419f8b8c8b1f28d419f8ba8873b005405c80110c26032c1ce834514690e7605c80cb002a004430a8c80802b091c05c80150fd60e742f587eb05ba044c50786a30cea16421cec7eb05ba044c50786a30739005600a8247868a4a9a00ac8310b1e02e400a89070bf2079c1be90d1048e4b1c3258a8f12fa2df49458f8d18c1241e3f580b89063163c58245f983d61faa2c7c01501721a8c16e858f03ce1faa00ac0b9002a032c26d85d9a3da28cc19f8ba689b70b743518337022e283c3f54015817211ec00880150c3511ee05c87eb08f6078c06589d11b3511ee00882dd01962dc441f8d9a83c31f0c23d87dc817327e405c801501c3444c26d40b9817217644fc8cbd103e07841c183d5058e03820f0c0cb13f2176465e81e1017204943188507217242842f68121005a08e22ecc5f913f202e406585d903c2207c346863110620e0c5e283d524464bec5ba48318bf2176405c89f9024a032c0f0868d0c621a9c2bc89630fae1a040129143254220c448383751b9215142288603084600248c68a6b0c4a45d4181911312ee05dc16049078d024adc49b802d21f920c634086310d4e4be41e58dc9024215146f181030c0609b405d83188bb3032c30885d88bf327e42fc883091d3192c21e48318c4202e430e89f90d46137c4188f2b0cfa1a04513863107060f54163884b25f622b4136831b08ae37dc10a4831906227e245ac1b905123d32456c0af079920fe2b0912a8d8718c422743b78d860eda409c68d0d0619f42e5831f8d52387418f80328faf18c40f683cf11591f0e31885cd03ca115a23dc68311da1f5a1dbc47b076d1b0e36184da8bb328d419c8ac883c320fc0f045c19a76249a29ac6a9116902e688980b9144d14c64c5899e81c3038442540b98172136a0e2c3c70fb902e605c81c5106202e2283c55125010e760658c8081730e7423d80b8873b1b0c05cc0b9076e02e4363839d147d136e521833915a507860f08a3288f70cf44f843b78b8228a21cec0b90bb1078619c8ac6817302e448d40e588f6280205cc0b90c22039205cc0b9225644240f99139124a17ac2f686170706) (q (ReplayFast.packedGroup 6 0x387418e407d801245f48a5806f802a0f8a001c6b7079a1164318825100064adc03e81e504c617b4134910f238e21bc241863d08764404221844d23b20fd48dc8377058210f424a803f02c601ba03ec003256e0f3401280d50d0219f433a867f0c6214141e283bf079246e4182807d121e09f203ed2b706b60174048845904a249bc055847104ca0024211842b06ee1214078821d050601f421e8cdb0f2e0ff421b838b15ba06441ac407d8cb61dbc50d8161137d000e33e88f1079a18c4128800304f6295c0b9926f08e2219400488fb06ea108c18280c101da0d4c3a39205036e030c10d83010c4a0a3402d8f4c80071adc33e8675079a18c42f68481000601f413c886f0906452488080fd088610f41fe80db100246e41ba829906b6183c12185f306962dda03ec0ab0cfa23c409f83cd23ea18c433e88f1000602ac128807d01761adc2f68479220210ec04180df23b243ac1bb91b906ea090c21580c1089a0d6c1a584871199037e954812b0879020e8fa82450d6e17b423c9101004a035406f8083025646e41ba824308560d2c3a040df8c6e0ddc6d68db31a5a36a41018da50256017c1c38401239235a43c7925281771adc2f68479220247d401280d501be463405d863b030636b46d98d2d195236a46b485f301de129a0c1d18d010604fe87580ed91960c0a06fc2a71121020e35b85ed08f244048ec802501aa116487587fb0efe10aa03ed1f522e6110c00491b906ea0ddc1818423248a0614076843d01761894248808306b5000e31886b70bda12041e6802501aa116406c80cd0306000c0178de321fe43c48fa81a30faa11e4221924507ea0dd41bb8303060210dc211843d19de18ec56b80ed00b645541ac40038c621adc2f6848103ca19f447883cd04a207b439591f500fa000c1bf8361034604fc2dd8ee480fb060c06680d90cfa19fc8b9844307420024211837506ee0c0c1ee924103461f5492280df01da2cc403e933906b5000e2f691f5019a036435b8481004a035423c843b072e1cbc0d080030faa3cdc8dc837506ee090c21b842b06060dcc5a24003804a03542f691f50342060c06681a506c60be4875802501aa000c22691b906ea0ddc21b83010e520304140924c8343033433a867f0b3234e40d084f50a460914403844d07ea090c8f0842b0606121c90690c68e5f033406c86b708b2168c75b85bb100e06848b3844d06ee090c8f087fb08560c0c060848724621d52395c5ed0d6e0f3422c863104f221bc24191490876110c21e82c1089a0fd48dc837500be125401f828d0e560c0a1e6c68d049f02bc3908bed020a484c1e6917f220a0364170824f10611c865f6810522fe0df236bc6d722611b0e3e186c28e331a8c008870d0c2a20fc19b470d9986004237cc015134a0c944dc4643a1321cbc7b345058d1a115c35a868888f717b41e844698a761412224c38908be2b7437c80a0885f13bc61743eb80361f4a1bdc64308910a6e3d183eb20fe17cc80e42418d1a186a114d1c3045247047e48a4c845328cc8e08a82827f04fc00e870d005e00c41f18241042e472c279824300120dec1bb91011f022bb41ef8bb704521fec308830508d232fc0b54241803a1c341f1813f0cfa19d4017803106b6090414d88fb00d644047c0844d0c1e0fd43fd840301fa12fc21786210ab204ec23d429b803a1c341f1835b048210f4018837704460a6c0048423221e0dd43128a3c853710f41ad867d0cea10ec880844d0c1e17cc51b4241805e00c492291c72606219c121800906ea44c444882fb25420a6c1a583770446269a09fc01d0e1a00c409f91cb04862ef4573413f827e49149818867048600244488ae705360dfa09fc35b0cfa19d40178031087a26d42f8860f07ba0fcc1cb844d001223ec887917f027e0ddc1ba920f04811c36021807b01f6453c17043ed87da004400a870d15222652386c01506720c944d546f18afa43721f6c3ed002a4b044e146b38d6649ea20bc4171085193e332874a856f0adc3274683960e3ffc20984071ce5193e5d289cf056a298a1f8c0171a6907b60f681e500650dc623084010de21e048ee83870ed60ec42f8899c865b0e4c82c415182a20dc493e832b802a0cb41954371a20e06ac83781451eb2236410280fb06e10e563f58c2e82a306ac0a8815b01f6441c46c83718eae109c327415182b6050c00a86830356033407c80fb02a20e0448b83f1072a3cec77083711eaa3da446c8259045211842b1892112fe2d5c4e24683808e43ac07d80cd24b206ac884842702a21d5c3274151802a050c0a8921d1ed9193e8378f0120da419c49f90688c9b060408291aa835f28840d7864193de264c55181d514c50fc61f8855b00fe450c0668019026d06a64a881a926b62e7a2ecc51302750c1e18388208b83067c97d45919d56162e758856f1ca5145e1fb86050e4e145c95e42ff8d1a0bfa2abc46121b21daa298c0cd01b210cc681452781c6379228fc48508b61c82259c08911e911ee5ba83e287e304ec09e80191e6d0fa603f9143019e335a1efc9d90d9229021ead1b50b710ede16680fd250d0e9e008837987da2e0a1b7c363001210ec12189db08990d160e38d4504e90cf600c864085ff18bc85f42d1935204bc4e442cb904a0e9a147cf051c5a1014781428980b2017c7544211892e1254843420d9b92) (ReplayFast.packedGroup 6 0x118401f87ad0f3e1e748ee8781241246140fe80a11e8613640ba8d18803f002c00f901f01463bd407580f1203a017c0919023090e11840b0901b01be037469c90ef0b4613d425290d7218d05867d280f92026021491886ed030903c648b80eb82c6002a055c0dd019a05bc05040a3801603cc0b1404f8a1e05047a1401f801635ac6b6850d084a126c1fd400b8016048c81190270b563e92005d0270146407c0058ef51f4a021402f81232046122406f80dd003e1f943cd80aa803f007c09190230912037c0278e8301f2404c140900f01d61e7c3ce91dd126248240789021071611748c18add0a063e248b08f4281e3048c81180f110563f740e091c681e3116423080f081d7037c091902301ba02aa027c1232046122406f80dd009e1e7c055c4a508b2117423080f12041013e03480df0246408c06680c91ad635b48ee814f25b6036c812810325f613d4354850b218e3d4480e838509de41641ca401f80be048c811848901be03748148fa5003e40841c5845d094a0d743cf879d015624c41bd401fa052007c80980f91f4a017c06f81232046033402780eb0e3e1e6c3de859325b613d497d40eb8246408c24480df01ba18fc2ab901d01561e7c25284590e1102ae06f80cd23ba3ba489e84f502e5013e7418fa50316021409190230912037c06e80cd0fca478c3cd91dd029e1294812845902c2014c27783912585007e042805f0246408c06f82870cb622cc7d2400b8146407c02f902701be048c81180f520263e9400590210116007c81482870cb622ca00fd02107163e9407a901301e63a0c02f81232046409c06f8637009e007c80e404f891200ec28f845b05661e7c3ce835d04561e044988281076219a4871401fa0423e940c580f5202603cc74181232046013c80782810156007a027c04f204203d40798e830246408c075819504d2345a0cace83060e17bc7ee40eb8246408c370919501561192005c1232046122406f80dd00161b8437591950c8e03ac252838503231164228400b8246408c24480df01ba002c252845917e503c6384901c81d7037c091902301ea404c255902901e63a0c38580ab8be21502005cfa501e6017c09190230912037c06e879f0f36477405587e50e9a002c96d8f8907ca13d408540ab81ea404c14382812052403c05584510062471a055c0f520260a048078287205203cc7418123204602ac23582a1203a0c1c07540a3a04e028c0789101204103c60919023091203340c8879f0f3a487c3c08931241203c480980f91f4a3a0c0a792db204a144c97d40f18246408c14282870502406c81481951dea03c422387930ade05d499b8f88832b03cc741902901be048c8118fb9203a00ec22d80eb0712438c1d8822b0cd1064606f812320460374252845d08b63bd480e80f520260a1c0d040a3a04e028c77a80f301ea404c0c88e8300b23e940919023091203743cd874d029e4b6c7c4862d2049064606f8123204612ac81486010a81028e0919023204e122406f80dd010a028c7a1805b032a0642051c0a31f4906867dc902881e33ee480e40a3810a048c81190270912037c06781a109ea03c43f2805900023a0c07c901303464084051825104b209547ee893b201d068e02c8e83084e112a078c0df0246408c06e879b094a118422e901d204210642259025083a03c20d0d0270316021409190230912037c06e81a103231bec3cd81910949068606f812300b23a0c21388a71156144c2de40df8246408c6b58d6d07fe037c8128413081a101c741901d203e03e4079838f1f72404c77a8fa521e640a432d85af050e06b481381a303161c9c0d0851900b63d0a0d6c1232046037c8128407203e103480e83ff1f4a203c0d2c1451e85068e091902301be4094206901d08263a0c0248407203e0e3c0648e1d1f4a16bc07c85bd035a0e042c2901a8343048c8118489010a037436e819188b21174881902081bf06841ff8123204606447dc92690c02144c28680df07b63d0c81380f901e623ac426805b20263bd47d281850dda1f9414082c3201d06460d083ff2052068c81381a5203a10642898f4300b606540c892da835b033406780c91c3a0daa0c8c1232046122c06e80f901e6404c77a8287010a47ac0c841a58346409c0919023091603742078e8301f203cc8098ef51f4a196c23081850b5612a20d1c1232046122c0d083ff01ba033431591f30a1a407481090f3081e022c22d802f1d0603e40798ccd1f4a404c77a8f43030a0a1c02d818723d506861ff8123204606f480f840122a640720c8c049030a116422e90210722231a0c2c82b22123f720c1cfb9203d05be0ba817702de3e220b9d2fb1e85048e07d8e8300b203dc77a8037010a3e9407e9013019a03246b58d6d029e4b6c06d902525f6040c27a85130a1e142c28a901f0172409c0c5812302e61b8490f91952462149c3d183e52036403c80e83850626073c0298032824703ec7418fa5029e409496d80cd25f6144c28a810301b635ac6b683ff10ea014c27783d3024616b4617417380b203ec07e80dd019201d4183843320b22fac1c282af0dbd058e96a92da82c34b6c97d84f50a260a6c80f413f829e3e92078c14f1d0503b60a7902481bf3a0c81181bd081e1f9c80e40dba43a4b6a061c1ad24c1030600a894d136502ee30a801081231a8c66383368107))))) (q (q (q (ReplayFast.packedGroup 6 0x159c3518316801b05d480d8f89010e168c2be837d03024a4480983730ef5002e0cf817501b23e24813818b0206039c034842f203a21d401d800f02760be418b86a30016356470785670ad23bd45b58c1108921144810400b9f1202e481384ed030213640ba819f2036036480f818b01ce0164034800d003e002c01d819f01ce01a40e080370dc601d41838265228d00de018901b0b4a07f422c8451168e4084809838125c9003626c901f070e00ec80d818b01ce01640348bd10f4600342ae87870f1e002c55d85a50dd607041d9807503b23f72007c06910ea407480d8f890172407c02c8d6b1ada13d42858515001e3bd4921800c80570124034814f204a058c05c8007204e062c96d810301ce01646b58d6d01b604e435484f50a162e2c0158ef5011a012c7a4893d006e383c2a987950c3d00de046901f1ad635b417b90f51ebe1e141368a5d201e404c80e8875013e3792015cd6d1ad6040c09c8b8b0a161aa47c480b9203e409c0c580e7006e05dc01e80a1012a3e2417b8119023a028c0c0802b0126160c81084490bca0f6480e403d806e040c09c84f5010e0164000842f009e40743d1844923ba00f481040a39ad635b487a905914ba0e7c80e84492041028603480a10c1213bc2a9887512b9028680f9027020610bc0278121024a407402884d90aa61e541c391af12b6116419d40838c120492024c069029e40940b180b9000e409c0c592db0206039c0cc82b91dea01240ba816c8093042c28584f501ae407c0818069006e01248108083085e013c80e918308be348a041c4f50d52023c80f8d6b1ada0bdc87a8051249629743c2901d10ea094423387a28093042c28580d70d52023c0818d6b1ada191482c82f7010a042c27a819902060164000842f009e40743d191dd007b478c13f8890800f01a40a7902502c6409c0c592db0206039c02c8d6b1ada1a1c33d8685000e3bd4042803700920be418682e305ba406c217901d009e020c80f80b9014200f48b08f88807b409c0c580e702ee00f2050c0d904fe17d48f184f5013f47743d1403d82ae406c01b902700b200f404f801fa01e0a2c00f409f810a09248e382512052027c14991ea8107040c6b58d6d0a2604e408580d11f1205dc2249021072e46a422590590f7e3f748e3889b201d013e081842f203a00dc03483ff10ea144c22590f3021640846e48f8902ea1122024c0071dea01a40a7902502c6409c0c592db0206039c06d914501ae469c2ec80d920363e2427a901f017205dc01e83ff00e606f443a90cd00a613bc81081270ade00444d789bb06aa272a01ecf892036003c80e805309de049c17a8fdd1136486c807400fa03600dc042805900021e8c3c391dd2412478c04f828504a20b3c80940078d0a19ec034814f204a058c813818b25b6040c07380591ad635b40258007033e06647c4803d234e176400792b909de154c3ca88751639003e05c901f09ea021c80d804b011a00040ba800d039a00cc1c2800f07ca47748f182850526404c814826506fa1f22007c3ff037a21d423891b6801b407c043900f05161fb48519283001e00348ee87450e460f9412881bd0ea621d201ec1991f12021c0cf901b01b2012c04690270316040c17c82e305ba387409a8121024e0e140ba84ef0016403c145834b003e2d842b79021072e407c05c88750dbd007e1a58087018e05a2005d01b04920944132826920260e04183837302ba272c2c489c8800f012c04686850cf6058c96d81031ad635b406d85f5061a0b8c16e808309ea144c80d82b9024e0e1480f80b91f1213bc043887507ca477485191e3201e0a4c8e390288003032406680070cf6000477a80f3001605d406d82dd00960832005c00700023bd40798e8301ea404c09190230016409c2448fa5031600f42d480bf201e073400f810d019a033c06d82dd009609240538120807b000477a801f01ea404c079800b204e3e940919023000e0334891837320360c3406d40018016409c7d28123204616ac24480df01ba021402484a50f3a1e6c3d092090b52013c89180a1000200f401b87e51fba3a0c8cf9013055a0292027cfa5019a05ba024c1232046118480e812301d6408a00fc0f325b5002e877801f1f4a002c80f850d0a360694812400b801640740798ef5007e048c811846109ea431c3c392090155007e005901d0246408c741801f203e4b6c2879025127e013c77a401f8a1a146c0a4400b8246408c005848b090e060c814400b8016409448b81628017007c0058529000e19ec34380c90092028c291838f1c3a453a051c0070cf61a1c186810d0a361f2a00fcfa52036007c74180490146245c81240a3803e3a0c07c9013050a013c77a808509ea001c06f81232046033406481451e86146c90e901f1c3a017c1c284e4809f03cc7418fa5003f013c076400b827e3a0a003cfa5000e3a0c00f80ec800f03340798ef51f4a05bc0798ef50246408c051901d08c2001c80f801f204a3e9407c90130016037c3c986f50c8e065c8148145084e49a428d8f428147001c80f800b1ad635b41c7841d0a2d001e0798ef5003e409409190230146407400380eb88b211743849020800f048c81184871f4a007c81280df019a1eb43cf879d23ba4824055800707ca13d427e8172815703cc77a80ab1f49028e7d280f31dea037c091902301ba) (ReplayFast.packedGroup 6 0x1cb404141b7a2563bc4011812915a22cec4588083148104a60db8245004644a433c8b6922562904126826504022c6419c8129162a33c45714129825226b499d4265a2563bc41228a410e5a0ce4000424d848a06dc1748023225219e47788b69225609344ba812902490936520824d163214dc593423b9a822b62116c201064600020dbc26b048a0ba4894867522560a04596823b0c2e17a42f68beb04ca29040db8975251204920dbcb691de23f14011912b16320f848948675164e06dc2998683068e08b47634281848a008c778912b049a290211dc26b048a3bc45b4912b165a294c30b85ed17d63f14520823b03aa0ce47f9426b848a0e8c0118a410bb607643e786f304930ce41794245804609ac30b912b1de209241268245074628d47718ca7075909ae124824500463bc45b4912b1f8a09ac140828318760f84192853b21090a0e8958b69049209141358281225219d425183250a96423c25b827f08da1e0a140cbd107da2f6c0978537234e3d8a13fc46f096d09ae4ba826b05d22e442a6812484d72da42d8424996d244ac58d826b0c2e2bf429d802316d244ac58d861715fa0f841748ef1049109ae8958b2f004644ac17489b903b2036c96f4245804644a433c8b692256091458d826b165e170c4dc874b0f9a1b64472812904f3323c58b426b848a2da48958b1b05d2008c89486791de2185c57e83e104d6092606d824884d714cc2968b2902522c5a124c3fb2109091601191291de22da489582450c2e0c9412489a10cf204a416a8a15141a28d426185c30f32255c4ff90d3131d0916192912b1de2008c1268ef116d227dc4f583fb0595008e011826a836f12dc2368a7880c7018c0008ff904423ac2011c02305d244a433c8975048a04a42bc80530242009c0db426998822cd46118be1146e130c29683231b2109160118ef116d244ac6208b351b1e308a011cef1048a308c13f92d703a6004430b912922563bc417e826b12ea09a433c812904f202fc46883a323d20a0c0118b2b12de28b453f828117f5008e2ef87cf0dde28dc600897315120ad4011428394822ccc5ff8971150e0a06097832f1dbd09fe7788aca84f32da489591a684d73bc463582691de22da48958b35146e469c097832f0a6e3d8a134cef116d23102122cef116d231041228ef10022185c96b81d318f624b46268c82848b091426c812484cb21941c1424984020922126c201064609263968000848b25d46b242439b9243ca11ec8e30b7108ee59983e1163108c640b8eac844f07ac17b4223834e248210fc2dd0d2211f444741a984022c020d3c1a9056a069c530892e84370f444f6820d9cbe3c4a101c27113cd00a6014801703e107f640d808083db000c20a41e58afa34320f0c0110c2e1c620e7c8130b92380200fc401003d073602e84b2837b34fc1a241ad878e07820c6c6770359050e34981428203063408041b78e0e0e0a009c4d5002506c616e91d4835b19bc12641a580aa242a0d1d2a7147d046634886a305ba44ac3f5899b11b204640b583e3031306c43c240918616024204dc64b20bd0266220815f22320d3c93d81890ec21d6c3b186d1223a485436990bd0aea0d440bd86630996133411d823d013602643138497231d06861128000832f09ac52041958ee229020c8c73d24c1061645880838402020a0c1c1d9057608c4177873a82ef21c460f4173878a22820b7c55d0ac235ba0b6cdd91bf505a64a2808082c7010c0c04161a36236da006c3c70af21574028800c81c30cac00880e082bb323c27083a517a1055e02891be829b15e42a885be8293000c68641438d32312a09fc5cb08ad04ee82f8ffb04563aca091cd9d1d49042634692ea81e34c8451a8a8503aa2b22076d1ef144503ae04e802302f61b4c3a740df81be0cbc52140df802a0ccc59e40db802a2a6419c86f8818f0054579833f137102fe08f871b0062078c9af40b980861932055c04b020a05f409040a387be02ac05180c701460d8c05580bf067e02e4089832b19fe2da409d40b98eca02e40a68e8c8173087c17d822715aa39e469e8e9b0696395443e8cfe8157011488580a3235a02ac11180b8818f3ea41138e64817f40b41138eb481733eb40a18f5681573ea40a18f4a814f0e6c28e40a58d922cea051c32b01464b5c19040a386563bc469f40a19d66089482f409fa0963aca04bc8b10001020e197800080b3121c2ab404f9e7239bc0a08f9e809307ac166403d976e3eba01bc1ab15da0cac64380011c6627f41008b0a805728343fb8b16803f431c01f8461131900060008fa4801f1e0c2b6400d824a0484084845480171ee434b4007820610ba000c001000e056c741400780d2053c96d90250206058c81380070016144c2ec810b0a8a3e243bc91a907f64074810841f0ade123c811400b800e01a40a7902502c6409c96d810301ce407c05c80491f1200ac005808309b213bc80e887500760e1c00681211b92012c77a8177089246bc0c89020801b00ec0cf901b1f12021c0c5810301ce016417b81d3001a47d48a38d3d1dea09441458177251900361c3803b010e062c073805920260a1491891e30efa47741d983e507ce13d427f85010276259417c8349012d002e0cf80d901a202e4813818b0206039c02c8d6b1ada05d400582f7023a003400f850b0a2a0cb4007401f8276)) (q (ReplayFast.packedGroup 6 0x217c01185290ab2158c008810104a2157c04980db100a15f405c811702370bc484f41178112035492d837482031b5438b875f0f52040426e866701260bb2080cc8f10a50386080891d022e02ec0f088b101c2240a08bc1170236216c178808b02660d0446b80230aaa2322099c023010e1edc3dd87010dca1bdc6eb86590266240c0b0815509921624234887e82c3008c2b088808267058430a8023114604cc2aa8bd082c3008c1ff813302ab220c2aa88808267008c04584f502da159443188050ff22364037411b804614a44a041178126215406d8886820323bc46d8101119e1324043808b022e15dc6b287bb0dee19645b7411781760784458882d1206020c4364101804614a42aa8941183d038643c80831081036e4a18658804f009c017888f254503260bc87150ae502b61af90ba8127024c37c40a78ab23592049c32f01b500de2b18d648027032400985810126046c05681cb0016029c1958aed06c62edc8378ea5029e00da053c4cf01921dd400980a7023a072c005868f01c246c41e086a50c31038600580c901c216042678775014e047408a80130d1e040482c82951a1a0582080c6a500260a0a070c4cf01a2327c3f082fd0d4a3862064c5510167072c6b740ad80f603cc0c040a781261604009800b099e029c2a884ef014e19d48238163015a05540048bed17e502b61fa92a102ea0f74289850d2202113418087051c0e040425c871308560b1422340a78cea22a4004914506c614844ba8d388127072c08e817d022a046c04780130016133c34780930d4a33b407080a721be0f8c89382e72416070c5b2829504f618c48738d6e814f002c00980e101260e0c5768363014e2edc6df40a7811e046c08a8ced0d4a04740be800b099e1a3c89382e703864c62049c0130c4101c66348201164d004e0059335002500f6964827c8027004c1e3858e806f0d8c01e40178016209c08b8013078e154c267841b0f961a8430d401380164cd4661801700e2004c0288553260e1ecc00584cf1b92316c081809308a2154c67f93351a7e330c3d980368127004c267855300a2316c081844319fd01c61c185530026467c02884cf00e2316c0818cfe80e3002c6619335002f3f9c30d40139986002c99a8d470d7a1ecc9838017261a09ec21f90b900e24d940098553023e06c417b40139b921144195930d0676004c0e480fd02b501c600b93070f66002c99a855300460b2405986c30c35005e6a386bd260e1ecc005855304fa221405980cd243a33fa009c81f190e38cc4fe8ab5045a2c2a005c0ad0126005c13c801300160154354801507de0f8a005c279015a024c00b80130aa61aa4267868f11fa06cc0998071023a002a038c0170d1e02b4049827900261aa426790f50aa623f40d9813314ba032402a89d5026a20540e5859d0af200b439a85ff0bfa2e641378cb100e1004e2a986a9099e1a3c85c8d470d6e254c2e980a7053a004a069c645082e2fca00bc0170126072c30d401784f2154c3d98015099e06cc00b8bf300120f8c89f8204802f09e42a984cf036604cc3d980ad0d521a3c6e280170d5a296c8e686bd03e9005e13c8553099e06cc09a813313aa1fac00b80d30242131c2ce41f583ea08e213cc281012702b413c88150b9a18c404987b3078e4c1c2f28238812702b413c88150b96173426781090396005434782850af215fc04987d7063d024e31880c907e24d946ee84b90bce024a142c2791a190a0e0e5862084f31adc90b867d11da00548a183e284d70f8c89f807a805b00b409041f5803607d2056c68505ba0b9413580ad11da09e476a812084f309ac132d0b91add07a61758ad0815b02b413582e505c60b740f486230aa64c1c132812083d302b413582e505c60b74267855504ca316a056c26b05ca0b8c16e81e90afe18cc24080ad006604841cb8e0683d30b9417182dd099e02b409081e917d909ae17282e30d02014c135808d0066092c1dc828084d7014c17182e504f200cc1dc826b0503072c311427985ba0b940298743024109ae17186310bda113a056c633015a01442274265899e473435e8581095a08e20f4c2e51c9e252c89841c9867614240008fb11f3e396c7da8eef0442117c4fe402d82661aa401681c9083646420e4c42d005b0064013802d002a0724132875111264cbc0f44265839224043548019026646448fd925904c90726099802f0032009c01686a92286072456d91b31db6045c8c887ef04d61ad415490ff21e2443c8908d0084d71a3c09986a92322045c2bf899109ae0b9487b426589ae0b9400a853507c618320e4c0192286135c09982e5005e1aa400a868d205e14d41f18109039104ae09583e283d31a340f485e71809024e049808d1c6604b444f424f8d2a312a126c371101906fe0df90b6848b02fc09241b7824a2b641278924830b033c25f413d8bda2b82094c12917120492094cdc907ed02fe0d5864c8047008c7788b69225604a400882fd11624b5c30b81d3027a06dc05f824512ce1f3436c824d030a09e458d424d942a323c50641b782524b5c0e980110c2e008c5b4912b036e28d44dc8a151456259c3e287b11bf6287a0dbc1291de244ac4588023036e020c59441b78d8e06da09ec38316d204a496b912b264604f455f8cfe848b2cbc0418a34825304a48958a99004604a4778912b134a) (q (ReplayFast.packedGroup 6 0x40aa82f902ce17c433686b907fe10b421982091b82372c6a685ab10c2016466a416b82d205543358673063505a60b386710c0e05a46048b4d02c7058c67b416982aa0c441be813082ab055435d868f0d22091409882c9058e211c652837d1a5e1f54258415582621a34345869103e605541148d4c82ab1a340aa41318d162c1207ec6bb0d1a1a3c35c80fd02620f5c25d41318cde19ac7e8813082cf1a2c1204163994a0504697415d98fa18e463f414d98ee07fc63c413d97d62d3c58e837900460e9c1f685590abe2f445a98aaf19e22f1a069c0d30c41038e0718259057d038677c80e10a863bf202bc6af0fe21d743608056823305747d3405780ae2302089cfab1cb503de2f9908681a7034c04c87f10eba005407b808103a60bca07bc0f70c26034c3558113023214fc29c81d5029229a208cc0d301ee044c08c813d0d8228240ea8a77029315ec0a4413d8d56046407b8c1a8233034c00a829e8227034c00a809910d61fc207bc0d30b9205a400a80990fe21d740e992610121034e46086130039026657686ab1ade1b0400a809901a600543548cb101ee044c3f5929f00220b7455f895907c6073c46f84cf16e1044e07b86c1022614a42a48f851856428401690b882271b0446080f7002a1abc32f814d185503de3608cb10d52034c35581130a5215242a7897518562c7485090b926c212d407b802c822700543608cb10d52034c3578693190a044c460865f1856154485090b912ea00b2089c0110c2612d407bc0ad2345034e1be8cb107060b240564099a03223fc35740918d822dea042c0850131023604287e480db02142c6404d810a1bea019cb4b16dd009e0cb931514ce0aec4c7401d874e003e013801d002a05c41de87eb00a2009c00a801d02e20b2c09683e30d2200cc147808d08e601b4007804d023a15940e7816a801f1fac00a817107c6009c00e812d059600cc147800f0d220144239806d05ba089c057818502cd003e348805108e601b407b8d7f016a0474139800e80db16d43a48a948067034c0b1802702e2005400e8011025a1a441f182cb0fd6034c2da83b7075e024404a857d0302023c2d98113023a014414482dd0862042c2b486a30232136c87e825103c62cfc7f1803300da086c41d8287042201cc7538e431df63aaa069c091023a025409e87eb00a2009c00a801d02e20b2c09683e305ba1594354817902d6004434887e9096e08bc70380d300f105ae35482dd0d2205ac0c44179839e08bc25b4091827a009c00a801d02e204b4008809102ce17e46c28223075d059e0088091004e005400e8171059604b41f187e9075e004449092cb034e1874117821f061502460b180110c461a8c6a5809082c71a4400a817107c6009c00e812d05961fac2f585b4827b009c00a801d02e20b2c09683e30d22033c09e81850b6a4a1c25d801502e20f8c16e82ff16e2137c311413d819e009c00a801d02e204b425f80cf004e005400e8171059604b41f186910b6a4a1c25d801502e20f8c41c81190c45009e1ce813d0d4e454c01382dd00221a4400a83e300a6040c95a84e90d1225e452d413d873a1872013c2dd0022058c3538d9306320c3c17b820f0d4e00548a983e305ba1a44935813d05ba49e4013416385ba058c18c86a30c41058e00a915307c600441878621031a0b7434886a306360e4c87291412662006c89584ef257100760b3869105ba0e5c00e800902c500760b3801d05ba1a4400a826b02c7058c1cd416782ce05c692c87ea82db44fc170416787ee00541f18d3305ba1a4487b85fb0c0e40ac8558d93033e146409c41638d461814310416183aa334a063c32f018d05763dc8c50800718c400189dc82ab05c486240c7818e037e12380de818f005459d801502aa005406383ed0046158c47241558d922bca099c3a90419046e0d28b3f08f5031e1ff80930022031a08bc8390c3904162af8022806f00dc011410188a631840828101157a046c590845318c2045c5ea855b0ac23c34618411b82022af42298c61022e2f5400a8f771736008c41f855b16da305c6788c308203114c630810103c23df2080ca1f16420cbc0808f7c822f045c2298c60822f04cc3088f7d18aa317c50f811707fe00440118abd012607642ee811b182d04ce1ff8f7d13ee3df450f83ff0022024c0398c5f18b2192c62e86391d65046e2af86c718a5045e294854f18c204160118f7c8203287c17c845318c202ec04b820118b1025e05d809681c33be496282571fd50326709812480af251c0f44017802e03242c3890d00ad03260af801701c21664877855d02b64c3c78f80c9189503860af80df1f2d036e06d84c109ce138c9a28613258e321c6b78adf180e31842b88c8a81b70f1c3ee8d6e81ab15f40c0819d1095022e0ea8df0811311dc5b58105085d021604286c11229021e092868f02cd00ce353869120c63b5c0194085810a118c48a408581c2247401185630abe0044042857d0172022c044811b01aa0dd42118d5f0dad0216070891d01b6058408080230ac61564294808502aa05740994085810e021440181171089058601280d482bb021c042894102ba258440541558af629e2099c087010a202445d81178f6a05ea06dc0e1123a008c2af85630022036a080c0230ac600442af810101b7214404980db1101040601185630022) (ReplayFast.packedGroup 6 0x3f1a0d2c57d02aa09c40c0911b1096393c0d2887a8347158c01141198022236404981190afa0e0c1f1819d84e2055208cc0c9002215f40c0819d02320e0a0c6c52d0279032645280c88267156c011412d8c6601ce2bd8154805f01cc09e400f801e04b406381b107fe06d2007c1a30b761adc35e887b0d6215642af83ff024a00440078363031a43cc01785d907be04cc0638ea520ce103c836418d87fe1564308894f05ea06320dbd07d20ee15bc7c841a38ab2068c1ff8f71259a005401790f30259068e35885590abe0ffc4948a1721e6184430381b707c6068c0df801d1ab106fe2af83ff24160bd4008813306c624cc1ef41338a2204cc5af41b7818e024c0dac01107bd06ce24884951d8506c6049812c800b00140db41a7800a4ba20d2c0050a61068e00292bc831f00140c74197800a07e20c6c005255906260028b8a82fb00143c2417b800a4162087c005021d05e6002921282e30014831416b800a2f120b4c0051b89059e00285b482c7001432a4159800a43d20aac0050d7d05460028688824f049c2b0802302a216dc5604151824e15842bf87b31972166209ac023158104c634e92e2824f230c6b740e985ba1512071c0570d5604f4269805701c603a436090110d5e1fc468892ae81d325ac460405781d2038c4b58fd5259e074c2f690b911fe3b7402b40fd82121882014c005005207c431081c31e9103a67ea808101c625ac35580e903fa4be42948deb0d5e1fc43ae86c1113a328c59d40e981c625ac09e80e78d56134c47c40e392d6444a044c00501122f12064c0050afa18cc90980af17da2bfc88281f7089d03160a88fae8183024c1f140bf87f21de41cc40758a9604f2030c49f027901661d4813c80ab18c49448c91035a496488983e28077036c00e4005800a1aec3478691048900d6206813c800b00ec00280590d1a1a2c0b385f100aa018405f8ca11b16359c5248d0523421b8444480590d1a1a3c34887fd00ea352401a8d41024d02fe02a80590d1a1ae434880bf03e6448400d8d4119d1018601d80c700c2329406381a080c301640638da080ab01540e0805106ad015602c80bf1a9200ec6b381b5194200e40028a491b621a2c03081a302ce17c4346868f0c4601541ff82510ffa08240ef86e10dc646548d08595040e07746dd86c105aa18045058dab106a1dac385869d09860e342eb40bf8d1600ec03081a302ce17c400280590d1a1ae405f80c1196e326c32d920319821ce431180550c021e3c1ff827d195e46ec3b58cb28183059c345803b00c2068c05f85f1000a016434686b9149203046be865b1b0e188c02a860107fe09f46ba87fd0dc24654232876b1af247fc6b840c182ce1a2c01d8061034602fc01c85f12406468437080c5249d02fe2f8803b000a325c6a18d5b115e196c6aa86011ac1018605f8061192e08946a140618456018205fc059194235241108d6680ab059c2f8868d0d16188c1ff80550076016434881a3017e35243608228817f17c432d80bf192e350c6b088af0c02355205fc68d0d2203c202ac03b000a016465b8d7d1b62356c524822522f2480a01dc68d0d16186c06080050d1a1a44303803b03e6015465b8c970c06330432d8ad11482076c0ea8a8080ab181c062803b0182001405f8054818b1a343458888817f180c09e868b0d1a1a44582836d03e617c421680bf018a196c6b08e1b045600e411480c91c0a14bc41a40c98d1e1a444c08996818b290406380c4817f385c6fc8d5b050e08ac01c80fd0dc21ba48ca87592376038c70491ff19c1015634686910c0e00ec0f980c1000a180c07380c90be21a34345862307fe01547028df31ac21dac0ac80fc80ab196c520822b1aaa354c3b5878d0c16192201dc0c1000a00ec65b86031982196c52080c7194900ee0608005007637e43018e050cb629040638dc28077180c12880c10be20014346868b0d22188c1ff805501ce02fc6f9803b0ed61e1c3c792090dd6203407e8ce7037e358205fc0c10cb62904063822b017e3532073c6910126372a02ac0590d72015413e827723fe039c6ad8e0900724d0407e40e781ce3584708803901fa056423240e7838e005432d8a41018b08ac6a640c1800a016435c8db10c0e36ac06280c104ee071c00a8da08183016400286071b5636c40628d490d1a1a2c348822901823682062c0590d1a1a2c3488055245606fc0f98da7006a3344128824c80ab0154915400594fa10cc53e80050d1a1a2c0738d5d0842031430d40e781d2053c0738d2e81fb08ac47940e981ce3292062c3ff0be2016465d8db51bfa10a401c822b01d237b403a83870dc246548d083e7092a386c3018d81036a0312064c0c91956010464b400581ce00146e0805500b21a3434786b90d2207cc198835707b211c401e400580b21a34345868f0d220cc40738da1194a00ec311861b084210cc1ff85f11b86373c05f8001044a493c00286e1091a46546e386cf09ea14ac2578450819300ec01c8d52817f014491540598d761a3c3488131017e039c02c80c901f904c634786910249032635d868f0d22058c0cc8103019103f697d816280b30164073c691012501660aa867302d219ac18b816b00b2082c652405980b234bc0a78dce80b304c40aa835f02d604d40b481670a1e016407e922c80b305ac2878dd30a26370c69780e702d2)))) (q (q (ReplayFast.packedGroup 6 0x2c028802d099e004c08e81150b2e0f8c0144047839600b405490b901d212dc2678047022a047404e80df001601446e68028815317b40054047801617b4005809d039600b485c84b701d2011c0088156813b072c06f800b005a133c00984ad0077236401d400b8396002c5824047865604ac7db400b805a004400581cb099e037c05990a102422364083803b87c603f2005c1cb00761b14009800b0fc500ee2a88975039600b401d855100160d8c06a88d902a500ee01d804707960f3c05482f70016040c06b921d0242033404e40a9808e0f2c1e7800b0fc2040c1e0803b127a487433d8681099e03340cf8199040e02760098858808f002c081803b005a072c26790b908aa035c966810101be011c342894517e60272023c03b099e115405b81890bc200ec05b8154807700b400584cf0d7a160427884ed0076011c250813f0cee17342e487e1219604a2023c6b70bca011c0168282808f002c26786a526ba05c40ac82f505cd00ee0e5802d09da466c27886bd08ae15e435b84cf0c421a940b6852102e205ec068859c805b072c05993610c36154c9a5800b8396011c00584cf023e09941e391530152011c13283cb023e00ec00585790aa200b44af8115193e344c12540a987960f041e3803b040a03a421586210b9205a40cb8a0303e2032405480e5015a07547f440b78d6a02da08fd0a11add03ae83c8ead03ea420a023c6a90016133c07582dd023e1fac00a817d008e0f8a075c0eb029215e42aa813482934aac075c0eb029206b42aa8023104506b60758ddb0746002c00a81ad0cca171456682ed0ec21b343d785de835b05240758555004624440758ddb035a0e8c0d841ad9bb60e8c2aa80230016005452088e711a5052665e80eb81d604540058d6f217215447948f850ea64562075c02d04c9026e309809a816316842dc409d896e03a4040c2092115003630d86310c4200349b281ad0c3605240018631257608e2006c6210c36000c0f5800d024901f604e80b100fa020456882b501d5027617987630a7a44dc04e8094841f0f8c07a420b83aa3092101c02f1cdd03d61c1815501ea080a104d0910ade3e52103cfd7010d08161e386da81ef03dc84c41ff87fe12920fec3ff076507e61ff83e4827b100409e41f7880e04f20fac405027907be204813c83d3102c09e41df881e04f20eec4110279076e2a3813c839f128c09e41c9880604f20e3c4130279070e29d813c828f0f8409e40478cea011a029c2dd111d013e0a3804e805b014c0164191818e0642006c0db001907060638f52837f031c55341b98d6e08f20c1c0c7030505b63528f3081e703cc0b640db8c2e036a0dac0c707c5011e02383ee83630ce494e4123818e048a09dc0c70275069606389fa82d7031c4994161818e4c5a0aec2211c85056e0ac88e082a3127409e409b81c6026a004c009190100ee004803a802f002400b40db8012036a0a6c009049d04ae00485088233002464340e580120392074c0090685039e004879081c7002496340d580122eda069c0091ee90326004885c8183002440840b98012247a05ac009123102c60048ab4815b002441e40a98012212204cc009191902560048c06812300245be408980122cf2040c009149901f600489a280d70024625405782ba053202ac2b115dd0026967806b048e0024317805700aa25ac1e280a902d6056c1f1405580aa248c03580090c5e01f41e28c11012a15ec24080570152015495386ab01321fc437e889d01020aac01380ad06fd02061b281d504c101f609e800900d6024435580e301321fc43d3807d26c60e8c08088dd185901f6004806b0122001202bc055001201ac95382470d561b041b2928b16f6015c44e92ed02c1015e4b5808901610156004814900d50026035808103a6040400483bb00ae0154460806b077601ac12386ab0d824a2c61680e71676131409e83270c26171c58f405780d6020400481d300d602643f8875d0776091c35582f3113900263558009017244da004c0570afa01ac0408aed00a22fcc55f85eb02aa002403e914f016902e6035808101321fc437e81d30d561b049458b0516f64574155838280af01ac04081d30d56015c04c87f10d82275c1b2928b0dfa25ec04e825f046e2dea02bc10100d602046c492a70d560d9436089d7251625ec59d8441013a015c58f8d3f04022fcc77b405780d6091c309813d12d6015c07340b18c5e15ec1e28c11095e02c42dd80cd1f161682048c091024e015a035c06b2189024635581270a0e034a044c1ef129101ae03580150fe901e616e86a701d204ac0a8406f800635ba035c06b0fea02643f8875d24f60242035c7f5118202643f887c724c631340e987ea801f008c09e86bd0d6a041464f808906fa0e0c23a80b9001e0a645494045928a4c742b540438706010c02280af035601bc92b810117e61c12022c6b70d6a113c88281808087010c8cf86b706fe06ac37f404387c600540638c9107060b1c13192a501260dd41ad806b002201e432881b9089a0ffc1c287330879000e001857d008a0f3406a8043002203046864003808a0f342be8d0d034603243098081057a000a064c045193e06b42be81eb21ba09b41c1404581920114885838281930e0c08c80c9034a25a4037cbf3001201bc97a41a5858e0b2464f857d02aa09c40c081a5137a) (q (ReplayFast.packedGroup 6 0x4400985f10432000402392ff20e61874036816b0092048a01dc009198617c4009865301160224023801d00fa00ec93b906f1f5e053c2138ea4807700242f88089011601f48d480230026011c01d8a1919b23e3c83590710ade040201dc089011601f42f88047007641bc7ac84fb20e100ee0048013043200048d48023003a0da40cd8101007642548468fbb084e053c2c5403b807601e203ec0090046004c2f882190002011c00e918119b249dc03e408b8112004c2f88219003a49948d384250872027c2cc80130be2086400086430be63d740a08fb2811349948d380130be208640008047003a022c047809120e63d9c9428088812300042f984251eba022621c809f02820222047c0130be208640008047003a49dc61d9181084237d2045c08b084a109c67f408b802617c410c8001003a03dc61d808b086602242d590830be6424a045c00100ca169c044cfb30be63ef203ec00100ca03dc27d84f91eb9004e0098299070601f2042c01106c5004e06c80128107330c004404180121c3405d803b8082080401d407d81b20d8c009c047018a004a023c35306fa011a03ccdd5165101be0f0800880d71844004405395e60aec59d404795820076004806f003a014c30a8d3f008e01ac1ef8a5f018e000410080a515e501be004804700d600740298cbd11b22d8c1ef809d018e070c0178eaf0abe2d7c037851100b2046c753406f8012011c00e806b07be00bc06388d900a607ac30882cd14aa34fc52f8e9d0106015615a8054808f01ac023406d832a28da035c00903460042023c01d06c6011a02fc3b702cd011e023801d801244ac2b1801c808f002465e91a7008e158c46c82da808f011c0a9814b0189014e00480530ac64b5a029c0090022007446c809d00a61a7c30891290abe017c5af83df0a22031c01780591cde3a9c0eb83d1167e295202fc009003a014c34f91290abe1844008836311b20f7c063816b007e181c14b84f30fd2488405940538012236400e8011197a014c1ef89db018e00bc1fd8ea880a7004446c801d06c622c4025c16b07bd011e051906e808328542c48a2a807f031c7528fef0456414a012c59103ea011a00fce9d03ba415200bc579026a0022006c5bf236e02c2004cb05020235bc0068003004a4a2c00b889d016a032c6128091018e06fc042800903da0252006d137004a003400b801f2516227401f81d325f203c201fc0df05e61d6c90a809105ae0354061401f812a116400f80251ade002c9a380df11b20f8c1be83830ff211d43e085a110f5007e06f801708b2227410580910196057c03e400d801a038c3258621004a007c6b781270af21574025895e803f0094310861b007e007c6b7800b2192071201fc0250c42186c2f58d6f0af201bc0aa401fa26e0464012861b2516171c310800b0286005c00f86290fb21f7c38186ef0bee00fc020889d0416096a020d28b0232171c31487d90ebe005c12c889d0492309201fd28b0c521f7c3778ef3007e3bfc10e8c24807f0aac12e401f878e175400584d9046608d400f8ef31e1e3c44020825300be0e1c0fe8eff0efa4c8c8ca806d01fe00fc78c849303f2140c09c8eea807f002c2d0401f878e175400584d904ae09547fe90031fda00fc02f8387264607f43be919500da03fc00f9009193a1684805401f824e002c26c855d2596167c09c900720163d04281801e802f009400880db001601ac00b80d10c35005e035802501be004406d800b002e134430d87eb0b9e01e200bc06b004a047400880530202023c4468017018101ae03580250022036c30d406b80d635ba037c55d001606e2035c025001600442ae857907aa04740a680db0012049c05c8c2501ce022438d85d105be01bc0f188c50fe60c045cc88d525160094005806b01be024416c808b01321da409881fb044207441338e40813317143e38711247e1982045c2ab043a08ac13a92b71c7d01be012811d01960044093809501be47a476f9136804b01bc01288be80df309404c8025226e0ad4045809b00de2c14008861301c5022e582806f0fd630940638011004a022c05b861303ce14946f080d3209102de0128099184a44dc15a809b8012024445b928a811701bc3f5929f184a031c04c8025226e0ad40458d0901a640fa045cb0500de30940638099004a44dc15a809b002101be037889c804b022c0128c2d012a2c14037889d117a00240648e632515022e0068b04804b022c05b8b0500de2274048808b0196004421d8d6f0c6604b408084af004a057c87681ab254102de9458c2d01962c14037889d0122004404c8d6f016e04b408084af001200940af85c51a3e195c49c408b8e422c12037c06f05d20492037cb0500de02649689137018e075417987610326034c04540d5992a0d32068c3b50fd502de00881bb016e184c0d580e311d103262628100816f12bc0b940ad8c2a041459c802309de185405680bb13ee008c049800b0d3e02cc2fd837d09da05c4107824322fe0602059c02d01d502b630a80ad017602a604980a907c502b630a809d01532e44079807e813b06d41ef4047a10e3e4c2b790808077491c620402d805a3a9c0f79074805b04f40ef8ea8801b00346b740298c8e07fa005c1cb001600b43114013a43a0b6a005c00b002612b40e580df005a133c01d4013808e0f2c31781cb01be) (ReplayFast.packedGroup 6 0x7dc0f78eae81d303a475481dd20e903a60e481e91d4d039e01a81c703ee3a9c3b98ea881bf054406f40e581760fea071d157012d037e06f8b0c814b02a402e40538402029404440038006014a02ac00300a9017e001805e813b000c04e40df80062d6a06ec003035d036e001871c804f000c01340d980060ada06bc003076d035600182d08013137c00440d380060dba068d12b0011032e00185848193000c5b140c78006297a062c00314a9030e00186408183000c49040bf997a002205dcb69001102e62b18008816f156c00440b58ab20022058c6b1001102b6350800881531a7c00440a780062e52051c0031709026e00183668133000c5d2409780062aaa04ac00315d502460018aee811f000c166408d80062732045c00315d102260018af2810b000c5da408180062eaa03ec003174501e62af800880ef05fc0ce40758c2e0022036c00306c5019e217921100121ac42f18170806f004c0498fb700ce004c04980371d5a053c896908f000e040c05992cd0a26112c08580810201019e00480030026024c01b8ead1f6e053c896908f0ac2156c08185c115b2383c02492fb20da3fd4784817525de416c1158730806f004c0498fb7220e423c0a28f61020638ec00591aa801b0024033861d0016157c2bc80370cf24794006406780062b04004869f006d018e7d98e5b03ea3ec202ed1290011012e00183de808b307c02c8c1f1aca076c62b4043838e3aa200bc017001602fa01dc1c300ea30ea01cc003158100de6a58008806718540044029800632b2012c1d900b2225200ec7ab0d9a0072011cb971945000e001804a80230094080400f9fe63fc40fa8e6e80070e0c03c802900060b4c00884b700060e0c03c82d30022003c010c0130125004600980110de1003e1c18079000600a4222800f148201047568fb702823d8400480110046159423d8036801f0e0c0018029088a003c0178eac801f0e0c03c80030052074c155800f005e06440194003801200a403c801300464b840048021000600a400880230aca0e0c0098093007201e425b837d053205d41b680b30a1a144c6ac80452612490401d8a410082338a01dc00100ba12dc03182311c1600bc1488e5b011a1ffa01cc02913ed00861be8383053244cc014801100f200e41e883830f82004c04980b300ce002400883d10026024c059800f00461564286803b13da00bc0368021130500e600480790052004c01192e10012184403c838300521f040098011012635641fb80b2806f144c0594029801200a403e80130e86185409981a300f20df41c1829906a605d4007801106da4c8c04982cf097a48cc06e81011ab201142e0859b08a2456c872876d0b2202040008cfd009e12241108039247a1b843738077039a16a435991231e4a05947c3402980fa010c01480f5030100a60048133034616640118013012610cc216842504a20df40ba85c102fe21dc004813303461664011842d0872185c008836d006e33f410685ab01de448c2448c1f18ca1c941d5802880fb0024009837d07060a64049802324ba10e41f186150c2e066c00486a3226204440c7407986fa49241be838305321c8431a406d87a23fc40368e6e80df0f4483e8eb100db00bc4f6403b83e63fc47d89079078641f201bc4390866338a007c009002600dc0048013012600ec011800f11b20e0c3e0806d25c202ca036c0130022019e6ac90f2801f002401d80110046012c03385650012004c054800f1a9d019e0048013006d012e008804980260492023c3e31b9a03ec25f40458026004470a403b8012004c05380228023002401185610022024c01d9153015a0f8c27592d902a900ee0048023260200240118561001602b4008803b1b920fe40828093016601147268066808b002401185610022024c00580ad007637241fc80b30012008c056803b0ac20044082861d096e01140f68156807700240118561020a02b4023803b022e12da01dc0090046158446c8011012602b401d800b07f602ca012c025036d011e00480230ac20044054403b801216040118561002200ec05487828083073c03089f28077002405680230ac24b6200ec64f10e5004e00e801300de2b02009c01d0026031c4d040138012012401d80130c2a28da009c009008e012401d801306c6008c38680bb012e469c6208439166a04bc0ae804e8027002402486150012004c32e8001008e012401d801d0096156c8af806d157e49dc1c187e304a209b42168433084a21dc03c8b350082040203ccf6502823ac2036c363008d012e0048013008e008c66c8fcb0e6a33fa023c06d008e012c8d38f588097012c01d806d188204bc59a406d8012330c024404b80121854024c049010a011c025906711b20f8c00e806d096e09fc2368b9880db011c46c8ea520da071c0f7906f083241a2024c0090092021402388d91d4a002c025906700da41b40f790690c220fcc56d406d808e02140259067003a12dc13f846d11b20f8c5cc404b8092021402388d91d4a004400981f503be41a483687e90c0e414c0d083de8093021402388d91d4a004401d8013003a0864000804920ce077c83687e9024603b2024c047010a2364024906907f6002c0098219002248bc0254049802608640008085008e23647528011007600740f7906d0fd2048c511801123dd00ee01d808511b2))) (q (ReplayFast.packedGroup 6 0x79409240118096000401c8009017e000c05c80150026023c00b801100d600141f180671c2a35642b5915b07f2115c18380b30c5e3cfc10a4017811e000400480030172005400985d503e600bc00c80c303b21e944c48059002e415200cc0030172000400a88d91cdd00460008009017e000c05c80150026023c06c8da311b2019c6ac8e9d20aa07d48799056801b000400a80108017000400a81f50456415a003c001002a3a9c1159054800b000403f9143019e033400d8019042a04e404d8314800300040018013001a007405b85130126001c001801d0026024c006809d000a00042858513016e02d4056800b264e061425b8e4d026e058c19e8d4100c60c1c00780c1115a0372002c01d0002000c05b80b5003e4c9c09b810d001a027428581091c9a12dc0058049115a001200fc0010006007428980b7001a004c0498007800e02ca002c00d002618744928004803b469c000400da35a0002002c06b00060004058810f060e012a000c01d006600344d0801d11b201ac00f800d0026001406d801d004e000c010808f000248443bb4001811e094404e80370006004c0178e431cb64b8402d818701de02cc75386070c020004705848b05220134376880d00ee38b2010c01f006e003400980051aca036c0138023004200bc7218e9d014601845938c63025e0b5461b800b0089008e00980db03e6288410140218c6602bc23f877716ae00f46a08328803f0034009800501b6007405480270006126425b8e4d264e10d4023858300d6007c31980af16ae2fb497b916502b5007e00981f31442013a002c6cb0042000c00980050052002c0b780a70126007c097802f15e1007e00980030126009c0b7800b003a02a40068a41008203540e7806b19f200dc21a84e302b605e40114005803a00cc00f84d9003a000c2948005148201ac0128098800b004c049801d004e003400181cf006e011c21a84b7002601ac0bc80050047030c02740218d8e024200ec00d0042007400180b70046029c046802d0115008e001816f183e004c6b28093016e00ac61d8013000605bc6b28c1f016e14a40bb81d900ea008a015c9b11b1e284200ec00d1342000c010816f016e14a436580a7005200ac0168075191e007404a402d8026024c01582d50d3a04bc679876906120804040402b8026025a010c02b001a00c401084b7006e00b4000930b1a8a469469f8035148200fc06f80ca8063012c0138583001a00ac010809d00da00ec21f8d45043234fc10b8843019e00fc01884bf07ee031405980e108ee055201dc021013a05e4000806d0026023c0918307018e031430e91390bda08041fb80551d3a415c0fa9054806b00dc0e780cb199d00b601680350082073c0d48bf4806b29045ff8201161100b60a8806100e22902015d1070005009e024802d0056004c0018049012600340b7800b01a6009c067821907f613bc01a80b300c63934060830700a217940588086804f00ac00680490026000c049816f0016372427783f9004d00ae024800d005601ac01ac02d0026000c049816f00163724277870f21e602cc0318e4d060e0302016c00302de2362015c003009205bc1f4800d0092004c001809302de002c1f584ef0426033c1218027897e02ca011cb23004630ca00fc0131ac5005e00180b900264842006c0030172236402580030026024c03c80bf0172005c2d9800d003e03240178cfd1c86356428190f31d51007e03683e3017e000c05c80131d4a419c0fa906921e602c40d3400d8026024c1f1800c802f00dc001801301260f8c03c80bf0172356400690f30059003600180130172019a001c00d000600cc0098093009603446a2800100a6005a006c0bb0026024c00f80030072034402e80a91a8a14941fd806515960034134401f8006007c02e8675004e00dc3e080d700e5009e05d80a50006004c049803503ee010c07c922500f630e483a401f817600ea001c0a50006005e04086c91909000e00b80750096004c04980030002080400f80690055007e00f804b0026024c001864b013d007e00b80750096004c04980030002109c21083070ece00dc19880bd017e01f42d78112802f000c00f80cf0026024c025861d002e03b418385ed01ca03a2001c01f0546034400180130126414c82e8217006202ec05e91511ca20322001c01f0546034410b803121fe006c69f82a50026024c0258027000606f405d80bd22a2020c03a80890f1200dc02b908920e63d9c84b84fd0191015e02b865b15a2021419a8b7a8113454469f801f05460a940258013034a04ec01f81c100ae032407184f70d35020e00d80cf0026024c025861d007201ec3e181e5034a039c84e8036803f03c4025801301260004100801f00d2005c03a802b81a22cec54c8b2f0306022200bc04b0026024c00082010106058405d80d11636000c0a3818d20ae005c01540838096080430e80130126110c11f85ed006e150407585f30176004c049804b07f603440019056803f192c0258767060e004c04980010402027c050801f00ea0cc404180bc80fb31cc364807c803f1dcc00f40a180960344001409f8002028404f85f319b903c6068821881472fdc4f982bb0145010602084b7006d03b63b3823f02c103ae84b803520fd010e07680eb0ef2010c84240ed81da00d40e38ea681db41ec0ef8eae81d7) (q (ReplayFast.packedGroup 2 0x8ec00080390012004c0018d59017202fc8798013000600e40008009009600140088125002a02e446c83e302f235649088251017e0a24059800f0b66017c22891b71e7e001c0378063001a4bec328800b031602ac7058e9d1d5606cc4458e2c800b00440008039001202fc00180b9002a004c035800507c6) (ReplayFast.packedGroup 0 0x2600e40008009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37738 : (runProg 6 (evenMask 217) (s37738,get4 s37738 0) p37738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h63 h64 h74 h76 h80 h84 h92 h93 h94 h103 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3927,Z7548,(R u1 Z3 1)⟩,⟨Z926,(R Z5148 u84 84),Z926,Z926⟩,⟨Z1819,(R (R Z5746 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u116 Z2645 116),Z6642,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4383 u93 93),(R Z7748 u92 92),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5300 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,(R (R Z5862 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2960 121),Z6807,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4706 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5457,Z1352,Z1352⟩,⟨Z2206,Z6212,Z2206,Z2206⟩,⟨Z3390,(R Z6992 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5063 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5594 u117 117),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u126 Z2393 126),Z6434,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3635,Z7283,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4147 u84 84),(R Z7591 u92 92),(R u65 Z25 65)⟩,⟨Z973,(R Z5172 u84 84),Z973,Z973⟩,⟨(R u116 Z1850 116),(R Z5779 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6714,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨Z269,Z4474,Z7804,Z269⟩,⟨(R u71 Z1171 71),Z5345,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨(R u121 Z3047 121),Z6835,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z4908 u84 84),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1395,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1395,Z1395⟩,⟨Z2238,Z6280,Z2238,Z2238⟩,⟨Z3472,(R Z7188 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5085 u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5636,Z1706,Z1706⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z6494 u92 92),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3692,(R Z7403 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7645 u92 92),(R u1 Z45 1)⟩,⟨Z1046,(R (R (R (R Z5191 u63 63) u84 84) u120 120) u127 127),Z1046,Z1046⟩,⟨Z1879,(R (R Z5810 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2837,Z6753,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z314 7),(R Z4539 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,(R Z5400 u120 120),Z1205,Z1205⟩,⟨Z2083,Z6026,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6862,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4967 u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1412,(R Z5510 u93 93),Z1412,Z1412⟩,⟨Z2254,(R Z6348 u80 80),Z2254,Z2254⟩,⟨Z3521,Z7214,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,Z5665,Z1746,Z1746⟩,⟨Z2507,(R Z6538 u92 92),Z2507,Z2507⟩,⟨Z3756,(R Z7457 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4313 u93 93),Z7701,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5240,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z6786 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4640 u109 109) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6082,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3351,Z6908,Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z5008 u117 117),Z615,Z615⟩,⟨Z1585,(R (R Z5551 u93 93) u109 109),Z1585,Z1585⟩,⟨Z2282,Z6398,Z2282,Z2282⟩,⟨Z3568,(R Z7252 u92 92),Z3568,Z3568⟩⟩,⟨⟨Z888,(R Z5131 u84 84),Z888,Z888⟩,⟨Z1773,(R (R Z5701 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u116 Z2587 116),Z6588,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3823,Z7496,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4079,Z7563,(R u1 Z13 1)⟩,⟨Z941,(R (R Z5154 u84 84) u120 120),Z941,Z941⟩,⟨Z1825,Z5754,Z1825,Z1825⟩,⟨Z2655,Z6654,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4392 u93 93) u109 109),(R Z7753 u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6812,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4716 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1365,(R Z5461 u120 120),Z1365,Z1365⟩,⟨Z2217,Z6232,Z2217,Z2217⟩,⟨Z3439,(R Z6996 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5069 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z6448,Z2402,Z2402⟩,⟨Z3645,(R Z7322 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4154 u84 84),(R Z7596 u92 92),(R u65 Z29 65)⟩,⟨Z981,(R Z5176 u84 84),Z981,Z981⟩,⟨(R u116 Z1856 116),(R Z5786 u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6719,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4478,Z7823,Z288⟩,⟨Z1177,Z5350,Z1177,Z1177⟩,⟨Z2054,Z5996,Z2054,Z2054⟩,⟨(R u121 Z3060 121),(R Z6841 u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R (R Z4917 u84 84) u117 117),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1399,(R (R Z5493 u63 63) u127 127),Z1399,Z1399⟩,⟨Z2242,(R Z6300 u80 80),Z2242,Z2242⟩,⟨Z3493,(R Z7194 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u12 Z771 12),(R Z5089 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1726,(R (R Z5642 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u64 Z2462 64),Z6504,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3710,(R Z7419 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R Z7651 u92 92),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),Z5201,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1894,(R (R (R Z5815 u63 63) u120 120) u127 127),Z1894,Z1894⟩,⟨(R Z2850 u63 63),Z6757,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4587 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5407 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u57 Z2095 57),(R Z6044 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6866,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1459,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1459,Z1459⟩,⟨(R u12 Z2258 12),Z6358,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3528,Z7220,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R Z5118 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R Z5672 u109 109),Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R Z6548 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3778,(R Z7465 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,Z4322,(R Z7734 u92 92),Z141⟩,⟨Z1108,Z5248,Z1108,Z1108⟩,⟨Z1954,(R Z5844 u120 120),Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6793,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z5436,Z1288,Z1288⟩,⟨(R u74 Z2171 74),Z6100,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3357,Z6913,Z3357,Z3357⟩⟩,⟨⟨Z623,(R Z5039 u120 120),Z623,Z623⟩,⟨(R Z1604 u127 127),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2292 u76 76),Z6408,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3574,Z7257,Z3574,Z3574⟩⟩,⟨⟨Z907,(R Z5136 u84 84),Z907,Z907⟩,⟨Z1789,(R Z5705 u120 120),Z1789,Z1789⟩,⟨(R u116 Z2598 116),Z6608,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3833,Z7507,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,Z7577,(R u1 Z17 1)⟩,⟨Z961,(R Z5158 u84 84),Z961,Z961⟩,⟨Z1833,Z5759,Z1833,Z1833⟩,⟨(R u116 Z2694 116),Z6670,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7760 u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5315,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z5964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6817,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4724 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5468,Z1384,Z1384⟩,⟨Z2223,Z6248,Z2223,Z2223⟩,⟨Z3447,Z7021,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R Z5073 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R (R Z5616 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),Z6460,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3653,(R Z7354 u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4166 u84 84),Z7605,(R u65 Z33 65)⟩,⟨(R Z996 u52 52),(R (R Z5180 u84 84) u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u116 Z1860 116),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2816 126),Z6724,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,Z4492,Z7833,Z294⟩,⟨Z1193,Z5366,Z1193,Z1193⟩,⟨Z2069,Z6004,Z2069,Z2069⟩,⟨(R u116 Z3105 116),(R Z6845 u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z519,Z4925,Z519,Z519⟩,⟨Z1403,(R Z5499 u117 117),Z1403,Z1403⟩,⟨(R u12 Z2246 12),(R (R Z6312 u80 80) u92 92),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3500,(R Z7199 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z782,(R Z5095 u84 84),Z782,Z782⟩,⟨Z1735,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1735,Z1735⟩,⟨Z2482,Z6514,Z2482,Z2482⟩,⟨Z3716,(R (R Z7445 u80 80) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4275,Z7681,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1076,Z5212,Z1076,Z1076⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5820 u109 109) u120 120),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R Z6764 u80 80),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4608 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5416 u63 63) u120 120) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6058,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6875,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z565 12),(R Z4988 u120 120),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5529 u93 93) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2269,Z6368,Z2269,Z2269⟩,⟨Z3534,Z7237,Z3534,Z3534⟩⟩,⟨⟨Z859,(R Z5122 u84 84),Z859,Z859⟩,⟨Z1759,(R (R Z5679 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u121 Z2548 121),(R Z6556 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,(R Z7479 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4358 u120 120),(R Z7738 u92 92),(R u12 Z159 12)⟩,⟨Z1118,Z5268,Z1118,Z1118⟩,⟨Z1963,(R Z5850 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2952 121),Z6798,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4668,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5441,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u74 Z2180 74),Z6184,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3375,(R Z6949 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5048 u120 120),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1612,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1612,Z1612⟩,⟨(R (R Z2316 u46 46) u61 61),Z6418,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3608,Z7266,Z3608,Z3608⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5140 u84 84) u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1799,Z5723,Z1799,Z1799⟩,⟨Z2613,Z6620,Z2613,Z2613⟩,⟨Z3859,(R Z7523 u92 92),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4128 u84 84),Z7587,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,(R Z5770 u117 117),Z1846,Z1846⟩,⟨(R (R u116 Z2713 116) u120 120),Z6688,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨Z262,Z4464,(R Z7767 u92 92),Z262⟩,⟨(R u71 Z1163 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5976,Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z6824,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z4729 u63 63) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1390 u92 92),(R Z5478 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2230,Z6264,Z2230,Z2230⟩,⟨Z3456,Z7035,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5080 u84 84) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6476,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3677,Z7384,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4178 u84 84) u120 120),Z7623,(R u1 Z38 1)⟩,⟨Z1034,(R (R (R Z5187 u84 84) u117 117) u120 120),Z1034,Z1034⟩,⟨(R u116 Z1864 116),Z5800,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2826,Z6748,Z2826,Z2826⟩⟩,⟨⟨Z298,Z4516,Z298,Z298⟩,⟨Z1198,(R Z5382 u109 109),Z1198,Z1198⟩,⟨(R Z2078 u103 103),Z6012,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u126 Z3204 126),Z6857,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4955,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u12 Z1408 12),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2250,(R Z6328 u80 80),Z2250,Z2250⟩,⟨Z3506,(R Z7205 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,(R Z5659 u117 117),Z1740,Z1740⟩,⟨(R (R Z2503 u80 80) u128 128),Z6524,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3738,(R (R Z7449 u80 80) u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4300 u117 117),(R Z7691 u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5223 u93 93),Z1088,Z1088⟩,⟨Z1924,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1924,Z1924⟩,⟨(R u64 Z2887 64),(R Z6780 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4620 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5420 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨Z3323,Z6903,Z3323,Z3323⟩⟩,⟨⟨Z603,Z4995,Z603,Z603⟩,⟨(R Z1577 u63 63),(R (R Z5539 u93 93) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2274,Z6380,Z2274,Z2274⟩,⟨Z3550,(R Z7248 u92 92),Z3550,Z3550⟩⟩,⟨⟨Z879,(R (R (R Z5126 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨Z1763,Z5691,Z1763,Z1763⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6572,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3805,Z7489,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4367 u63 63) u127 127),(R Z7743 u92 92),(R Z189 u76 76)⟩,⟨(R Z1126 u94 94),(R Z5287 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1971,(R Z5854 u120 120),Z1971,Z1971⟩,⟨(R u121 Z2956 121),Z6802,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4691 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5451 u120 120),Z1341,Z1341⟩,⟨Z2194,(R Z6196 u92 92),Z2194,Z2194⟩,⟨Z3384,(R Z6972 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1623,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1623,Z1623⟩,⟨(R u126 Z2386 126),Z6426,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,Z7273,Z3613,Z3613⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5144 u84 84) u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1815,Z5736,Z1815,Z1815⟩,⟨(R u116 Z2640 116),Z6634,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3866,(R Z7528 u92 92),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,Z7551,(R u1 Z5 1)⟩,⟨Z932,(R Z5150 u84 84),Z932,Z932⟩,⟨Z1820,(R Z5750 u120 120),Z1820,Z1820⟩,⟨(R u116 Z2646 116),Z6644,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z194,(R Z4387 u93 93),(R Z7749 u92 92),Z194⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1976,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1976,Z1976⟩,⟨(R u121 Z2961 121),(R Z6808 u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4707 u63 63) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨Z2207,Z6216,Z2207,Z2207⟩,⟨Z3425,(R Z6993 u92 92),Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z5066 u84 84),Z705,Z705⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5597 u63 63) u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z6436,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3641,Z7284,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4148 u84 84),(R Z7592 u92 92),(R u65 Z26 65)⟩,⟨Z975,(R Z5173 u84 84),Z975,Z975⟩,⟨Z1851,(R (R Z5782 u63 63) u127 127),Z1851,Z1851⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z6716 u80 80),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨Z270,Z4475,Z7808,Z270⟩,⟨(R u71 Z1172 71),Z5346,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z5988,Z2047,Z2047⟩,⟨(R u121 Z3048 121),Z6838,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4910 u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1396,Z5488,Z1396,Z1396⟩,⟨Z2239,Z6284,Z2239,Z2239⟩,⟨Z3473,(R Z7189 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z751 71),(R Z5086 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R Z5637 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2454,(R Z6496 u92 92),Z2454,Z2454⟩,⟨Z3696,(R Z7407 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7647 u92 92),(R u65 Z62 65)⟩,⟨Z1047,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨Z1885,(R (R Z5811 u117 117) u120 120),Z1885,Z1885⟩,⟨Z2838,(R Z6754 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z315 7),(R Z4540 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1206,Z5401,Z1206,Z1206⟩,⟨(R u57 Z2086 57),Z6028,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6863,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4968 u93 93),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1413 12),(R (R Z5513 u93 93) u109 109),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2255 12),Z6350,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3522,(R Z7217 u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),(R Z5115 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R Z5668 u117 117),Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R Z6542 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,(R Z7461 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4315 u93 93),Z7708,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z5241,Z1103,Z1103⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5840 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6788 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z5428 u93 93) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u74 Z2166 74),Z6084,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3352,Z6909,Z3352,Z3352⟩⟩,⟨⟨Z618,(R (R Z5011 u63 63) u127 127),Z618,Z618⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2285,Z6400,Z2285,Z2285⟩,⟨Z3569,(R Z7253 u92 92),Z3569,Z3569⟩⟩,⟨⟨Z895,(R Z5132 u84 84),Z895,Z895⟩,⟨Z1779,(R (R Z5702 u117 117) u120 120),Z1779,Z1779⟩,⟨(R u116 Z2589 116),Z6592,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3824,Z7498,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4091 u109 109),Z7565,(R u1 Z14 1)⟩,⟨Z942,(R Z5155 u84 84),Z942,Z942⟩,⟨Z1827,Z5755,Z1827,Z1827⟩,⟨Z2658,Z6656,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4402 u93 93),(R Z7754 u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5310 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6813,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5462,Z1378,Z1378⟩,⟨Z2219,(R Z6236 u80 80),Z2219,Z2219⟩,⟨Z3441,(R Z6997 u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5070 u84 84) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5608,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2403,Z6450,Z2403,Z2403⟩,⟨Z3647,Z7325,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4162 u84 84),Z7598,(R u65 Z30 65)⟩,⟨Z982,(R (R (R Z5177 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨Z1857,(R (R (R Z5787 u63 63) u120 120) u127 127),Z1857,Z1857⟩,⟨(R (R Z2743 u54 54) u61 61),Z6720,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z4485,Z7824,Z289⟩,⟨Z1182,(R (R Z5351 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2055,Z5998,Z2055,Z2055⟩,⟨Z3071,(R Z6842 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z493,(R (R (R Z4920 u63 63) u84 84) u127 127),Z493,Z493⟩,⟨(R u12 Z1400 12),Z5494,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2243,(R Z6304 u80 80),Z2243,Z2243⟩,⟨Z3495,(R Z7195 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z774,(R Z5090 u84 84),Z774,Z774⟩,⟨Z1729,(R (R Z5646 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2463,Z6506,Z2463,Z2463⟩,⟨Z3712,(R (R Z7434 u80 80) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4251 u63 63) u127 127),Z7663,(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5205 u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1895,(R (R Z5816 u63 63) u127 127),Z1895,Z1895⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6759,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4590 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R (R Z5411 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2100 57),Z6048,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6868,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z556 12),Z4979,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1461,(R Z5521 u93 93),Z1461,Z1461⟩,⟨(R u12 Z2260 12),Z6360,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3530,Z7223,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5119 u84 84) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z5673,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z6550 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,(R Z7469 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4342,(R Z7735 u92 92),(R u12 Z152 12)⟩,⟨Z1109,Z5249,Z1109,Z1109⟩,⟨Z1957,(R (R Z5846 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z6794,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4662 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5437,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2173,Z6172,Z2173,Z2173⟩,⟨Z3359,Z6916,Z3359,Z3359⟩⟩,⟨⟨Z625,Z5040,Z625,Z625⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5563 u93 93) u109 109) u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),(R Z6410 u92 92),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3585,Z7260,Z3585,Z3585⟩⟩,⟨⟨Z908,(R (R (R Z5137 u63 63) u84 84) u127 127),Z908,Z908⟩,⟨Z1790,(R (R (R Z5706 u63 63) u120 120) u127 127),Z1790,Z1790⟩,⟨(R u116 Z2599 116),Z6612,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3835,(R Z7512 u92 92),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4120 u63 63) u127 127),(R Z7578 u92 92),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5163 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1836,(R (R Z5760 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u116 Z2695 116),Z6672,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7762 u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5321,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z5968,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z6818,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z472 74),(R (R (R Z4726 u63 63) u120 120) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1386,(R Z5469 u117 117),Z1386,Z1386⟩,⟨Z2224,Z6252,Z2224,Z2224⟩,⟨Z3449,Z7024,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),(R Z5075 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5623,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),Z6464,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3661,(R Z7355 u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4168 u84 84),Z7607,(R u65 Z34 65)⟩,⟨Z1023,(R Z5181 u84 84),Z1023,Z1023⟩,⟨(R u116 Z1861 116),Z5796,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u126 Z2818 126),Z6725,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z295,Z4494,Z7845,Z295⟩,⟨Z1194,(R Z5370 u120 120),Z1194,Z1194⟩,⟨Z2071,Z6006,Z2071,Z2071⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6847 u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z535,Z4930,Z535,Z535⟩,⟨(R u12 Z1404 12),(R Z5500 u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2247,(R Z6316 u80 80),Z2247,Z2247⟩,⟨Z3501,Z7202,Z3501,Z3501⟩⟩,⟨⟨Z811,(R Z5096 u84 84),Z811,Z811⟩,⟨Z1736,(R Z5650 u120 120),Z1736,Z1736⟩,⟨Z2485,Z6516,Z2485,Z2485⟩,⟨Z3719,(R (R Z7446 u80 80) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4279,(R Z7688 u92 92),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1077,(R Z5219 u120 120),Z1077,Z1077⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z6769 u92 92),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4610 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5417 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z6060,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,Z6877,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z566 12),Z4989,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1553,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1553,Z1553⟩,⟨Z2270,Z6370,Z2270,Z2270⟩,⟨Z3545,(R Z7238 u92 92),Z3545,Z3545⟩⟩,⟨⟨Z864,(R (R Z5123 u84 84) u117 117),Z864,Z864⟩,⟨Z1760,(R (R Z5683 u109 109) u117 117),Z1760,Z1760⟩,⟨(R Z2556 u117 117),(R Z6558 u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,(R Z7482 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4360 u120 120),(R Z7740 u92 92),(R u12 Z161 12)⟩,⟨Z1121,Z5270,Z1121,Z1121⟩,⟨Z1965,(R (R (R Z5851 u63 63) u120 120) u127 127),Z1965,Z1965⟩,⟨(R u121 Z2953 121),Z6799,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4670 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5442 u63 63) u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2183,Z6188,Z2183,Z2183⟩,⟨Z3378,Z6958,Z3378,Z3378⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5050 u63 63) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1614,(R (R Z5577 u93 93) u117 117),Z1614,Z1614⟩,⟨(R (R Z2318 u46 46) u61 61),Z6420,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3609,Z7267,Z3609,Z3609⟩⟩,⟨⟨(R Z912 u84 84),(R Z5141 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1805,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1805,Z1805⟩,⟨Z2632,Z6626,Z2632,Z2632⟩,⟨Z3861,(R Z7524 u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u84 84),(R Z7588 u92 92),(R u65 Z22 65)⟩,⟨Z969,(R (R (R Z5169 u84 84) u109 109) u120 120),Z969,Z969⟩,⟨(R u116 Z1847 116),(R Z5771 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6698,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨Z265,(R (R Z4466 u63 63) u127 127),Z7798,Z265⟩,⟨(R u71 Z1165 71),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z5978,Z2036,Z2036⟩,⟨(R u57 Z3033 57),Z6825,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4730 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1391 u92 92),(R (R Z5480 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,⟨Z3458,Z7175,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),(R Z5081 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2449 u103 103) u109 109),Z6480,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3689,Z7391,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4180 u84 84) u120 120),Z7626,(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5188 u84 84) u117 117),Z1038,Z1038⟩,⟨Z1871,(R (R Z5801 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2828,(R Z6749 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z303 7),Z4519,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1200,(R (R Z5389 u63 63) u127 127),Z1200,Z1200⟩,⟨(R (R Z2079 u103 103) u120 120),Z6014,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u126 Z3205 126),Z6858,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4958 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1409,(R (R (R Z5507 u63 63) u120 120) u127 127),Z1409,Z1409⟩,⟨(R u12 Z2251 12),(R Z6332 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3509,Z7206,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,Z5661,Z1741,Z1741⟩,⟨(R (R Z2504 u80 80) u128 128),Z6530,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3741,(R (R Z7450 u80 80) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4303 u120 120),(R Z7692 u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5227 u93 93) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1925,Z1925⟩,⟨Z2888,(R (R Z6783 u80 80) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4623 u109 109),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u57 Z1251 57),(R Z5421 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6072,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3325,Z6905,Z3325,Z3325⟩⟩,⟨⟨Z605,Z5000,Z605,Z605⟩,⟨(R Z1578 u63 63),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2276,Z6382,Z2276,Z2276⟩,⟨Z3563,(R Z7249 u92 92),Z3563,Z3563⟩⟩,⟨⟨Z882,(R Z5127 u84 84),Z882,Z882⟩,⟨Z1764,(R (R Z5692 u63 63) u127 127),Z1764,Z1764⟩,⟨(R (R Z2584 u52 52) u58 58),Z6576,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3806,Z7490,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4368 u63 63) u127 127),(R Z7744 u92 92),(R Z190 u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5288 u109 109) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1972,(R (R Z5856 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u121 Z2957 121),Z6803,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4698 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1346,Z5452,Z1346,Z1346⟩,⟨Z2196,Z6200,Z2196,Z2196⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z5055 u63 63) u120 120) u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R (R Z5585 u63 63) u93 93) u120 120) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z6428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,Z7274,Z3620,Z3620⟩⟩,⟨⟨Z917,(R (R Z5145 u84 84) u120 120),Z917,Z917⟩,⟨(R Z1816 u103 103),Z5738,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u116 Z2642 116),Z6636,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3868,(R Z7530 u92 92),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4067 u93 93),Z7557,(R u1 Z6 1)⟩,⟨Z938,(R Z5151 u84 84),Z938,Z938⟩,⟨Z1822,(R (R (R Z5751 u63 63) u120 120) u127 127),Z1822,Z1822⟩,⟨(R u116 Z2647 116),Z6650,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4390 u93 93) u109 109),(R Z7750 u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6810,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4708 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1359,Z5459,Z1359,Z1359⟩,⟨Z2210,Z6220,Z2210,Z2210⟩,⟨Z3427,(R Z6994 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R Z5067 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z5601,Z1659,Z1659⟩,⟨(R Z2396 u109 109),Z6440,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3642,Z7287,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4150 u84 84),(R Z7593 u92 92),(R u65 Z27 65)⟩,⟨Z976,(R (R Z5174 u84 84) u117 117),Z976,Z976⟩,⟨(R u116 Z1852 116),(R (R Z5783 u117 117) u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2735,Z6717,Z2735,Z2735⟩⟩,⟨⟨Z271,Z4476,Z7812,Z271⟩,⟨(R u71 Z1174 71),Z5347,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,(R Z5990 u92 92),Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R Z6839 u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R Z4913 u84 84) u109 109),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u12 Z1397 12),(R Z5490 u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2240,Z6292,Z2240,Z2240⟩,⟨Z3475,(R (R Z7192 u80 80) u92 92),Z3475,Z3475⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1723,(R Z5640 u120 120),Z1723,Z1723⟩,⟨Z2459,Z6500,Z2459,Z2459⟩,⟨Z3707,(R (R Z7413 u80 80) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4219,(R Z7648 u92 92),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1049,Z5195,Z1049,Z1049⟩,⟨Z1888,(R Z5812 u117 117),Z1888,Z1888⟩,⟨Z2848,Z6755,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4551 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1207,(R (R Z5402 u63 63) u127 127),Z1207,Z1207⟩,⟨(R u57 Z2089 57),Z6036,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6864,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4971 u93 93) u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1414 12),(R Z5514 u93 93),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2256,Z6352,Z2256,Z2256⟩,⟨Z3524,Z7218,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),(R Z5116 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,Z5670,Z1750,Z1750⟩,⟨(R u57 Z2512 57),(R Z6544 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,(R Z7463 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4316 u93 93),Z7726,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨Z1951,(R (R Z5842 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z6789 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2167,Z6092,Z2167,Z2167⟩,⟨Z3353,Z6911,Z3353,Z3353⟩⟩,⟨⟨Z620,(R (R Z5032 u109 109) u117 117),Z620,Z620⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5559 u93 93) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2290 u76 76),Z6404,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3570,(R Z7254 u92 92),Z3570,Z3570⟩⟩,⟨⟨Z897,(R (R Z5134 u84 84) u117 117),Z897,Z897⟩,⟨Z1787,(R Z5703 u117 117),Z1787,Z1787⟩,⟨(R u116 Z2590 116),Z6600,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3825,Z7500,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4092 u109 109),Z7567,(R u1 Z15 1)⟩,⟨Z943,(R (R (R Z5156 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨Z1829,(R Z5757 u117 117),Z1829,Z1829⟩,⟨Z2659,Z6660,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4412 u93 93) u120 120),(R Z7756 u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5311 u63 63) u120 120) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5872 u63 63) u120 120) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6814,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R (R Z5463 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2220,Z6240,Z2220,Z2220⟩,⟨Z3443,Z7012,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z5071 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5611,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2412,Z6452,Z2412,Z2412⟩,⟨Z3649,Z7342,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4163 u84 84),Z7601,(R u65 Z31 65)⟩,⟨Z984,(R Z5178 u84 84),Z984,Z984⟩,⟨(R u116 Z1858 116),(R (R Z5788 u63 63) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6721 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4486,Z7826,Z292⟩,⟨Z1184,(R Z5360 u120 120),Z1184,Z1184⟩,⟨Z2056,Z6000,Z2056,Z2056⟩,⟨(R u64 Z3090 64),(R Z6843 u92 92),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4923 u93 93),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1401,(R Z5496 u120 120),Z1401,Z1401⟩,⟨Z2244,(R Z6308 u80 80),Z2244,Z2244⟩,⟨Z3496,(R Z7197 u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u12 Z775 12),(R Z5092 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1732,(R (R Z5647 u117 117) u120 120),Z1732,Z1732⟩,⟨(R u64 Z2464 64),Z6508,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3713,(R Z7440 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4254,Z7672,(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5206,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1897,(R Z5818 u109 109),Z1897,Z1897⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6760,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4594,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5414 u63 63) u117 117) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z6052,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,Z6869,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z563 12),(R Z4983 u109 109),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5524 u93 93) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2261 12),(R Z6362 u92 92),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3531,Z7227,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R Z5120 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R Z5677 u120 120),Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R Z6552 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,(R Z7470 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z157,Z4343,(R Z7736 u92 92),Z157⟩,⟨Z1114,(R (R Z5257 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1961,(R Z5848 u117 117),Z1961,Z1961⟩,⟨(R u121 Z2950 121),Z6795,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4666,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5439 u117 117),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R u74 Z2175 74),(R Z6176 u80 80),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3372,Z6928,Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5041 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1606,Z1606⟩,⟨(R Z2294 u76 76),(R Z6412 u92 92),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3589,Z7261,Z3589,Z3589⟩⟩,⟨⟨Z909,(R Z5138 u84 84),Z909,Z909⟩,⟨Z1791,(R (R Z5707 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u116 Z2602 116),Z6614,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3854,Z7521,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4123 u84 84),Z7582,(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1844 u52 52),(R Z5766 u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2700 116),Z6680,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z247,(R Z4440 u109 109),(R Z7763 u92 92),Z247⟩,⟨(R u71 Z1158 71),(R Z5323 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z5972 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z6819 u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z473 74),(R (R (R Z4727 u63 63) u120 120) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1388 u92 92),(R Z5470 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2225,(R Z6256 u92 92),Z2225,Z2225⟩,⟨Z3451,Z7027,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z723 7),(R Z5076 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R Z5624 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),Z6468,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3663,(R Z7357 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4171 u84 84),Z7608,Z35⟩,⟨Z1030,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1030,Z1030⟩,⟨Z1862,(R Z5798 u117 117),Z1862,Z1862⟩,⟨(R (R Z2821 u117 117) u120 120),Z6726,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z296,(R Z4500 u117 117),Z7850,Z296⟩,⟨Z1195,Z5371,Z1195,Z1195⟩,⟨Z2074,Z6008,Z2074,Z2074⟩,⟨(R u126 Z3197 126),Z6852,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z538,(R Z4949 u120 120),Z538,Z538⟩,⟨Z1405,(R (R Z5502 u63 63) u127 127),Z1405,Z1405⟩,⟨Z2248,(R Z6320 u80 80),Z2248,Z2248⟩,⟨Z3503,Z7203,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5099 u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1737,(R (R (R Z5651 u63 63) u120 120) u127 127),Z1737,Z1737⟩,⟨Z2491,Z6518,Z2491,Z2491⟩,⟨Z3733,(R (R Z7447 u80 80) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4283 u109 109),(R Z7689 u92 92),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5221 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6775,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4618 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5418 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z6062 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z6878,Z3321,Z3321⟩⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R (R Z4990 u63 63) u127 127),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1554,(R (R Z5534 u93 93) u109 109),Z1554,Z1554⟩,⟨Z2271,Z6374,Z2271,Z2271⟩,⟨Z3546,Z7239,Z3546,Z3546⟩⟩,⟨⟨Z875,(R (R Z5124 u84 84) u120 120),Z875,Z875⟩,⟨Z1761,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1761,Z1761⟩,⟨Z2560,(R Z6560 u92 92),Z2560,Z2560⟩,⟨Z3801,(R Z7483 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z164,Z4364,(R Z7741 u92 92),Z164⟩,⟨(R Z1123 u94 94),Z5271,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1966,(R (R Z5852 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u121 Z2954 121),Z6800,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4672 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u74 Z1322 74),Z5443,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨Z3380,(R Z6961 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z652,(R (R Z5051 u117 117) u120 120),Z652,Z652⟩,⟨(R u64 Z1615 64),(R (R Z5578 u93 93) u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6422,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3610,Z7268,Z3610,Z3610⟩⟩,⟨⟨(R Z913 u84 84),(R Z5142 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1813 u103 103),Z5733,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2634 u52 52),Z6628,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3863,(R Z7526 u92 92),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u84 84),(R Z7589 u92 92),(R u65 Z23 65)⟩,⟨Z971,(R (R Z5170 u84 84) u109 109),Z971,Z971⟩,⟨Z1848,Z5772,Z1848,Z1848⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6700,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4467 u63 63) u127 127),Z7799,Z267⟩,⟨(R u71 Z1167 71),Z5340,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z5980,Z2041,Z2041⟩,⟨(R u57 Z3034 57),(R Z6829 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z485 74),(R (R Z4731 u63 63) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1392 u92 92),(R Z5483 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2236,Z6272,Z2236,Z2236⟩,⟨Z3469,(R Z7178 u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z5082 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6484,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3690,(R Z7398 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u84 84),Z7627,(R u1 Z41 1)⟩,⟨Z1041,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1041,Z1041⟩,⟨Z1873,(R Z5804 u120 120),Z1873,Z1873⟩,⟨Z2829,Z6750,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z304 7),Z4528,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1201,(R (R (R Z5396 u63 63) u109 109) u127 127),Z1201,Z1201⟩,⟨(R (R Z2080 u103 103) u120 120),Z6016,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u126 Z3207 126),Z6859,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4961,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u12 Z1410 12),(R (R Z5508 u63 63) u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2252 12),(R Z6336 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3512,Z7209,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5110 u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1743,(R (R Z5662 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R Z2505 u80 80) u128 128),Z6532,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3750,(R (R Z7452 u80 80) u92 92),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4308,(R Z7693 u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5231 u93 93) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1928,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1928,Z1928⟩,⟨(R u64 Z2898 64),(R Z6784 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z334,(R Z4632 u109 109),Z334,Z334⟩,⟨(R u121 Z1265 121),(R (R Z5423 u93 93) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6076,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨Z606,(R (R Z5001 u63 63) u127 127),Z606,Z606⟩,⟨(R Z1579 u63 63),(R Z5544 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2279,Z6386,Z2279,Z2279⟩,⟨Z3564,(R Z7250 u92 92),Z3564,Z3564⟩⟩,⟨⟨Z885,(R Z5128 u84 84),Z885,Z885⟩,⟨Z1765,(R Z5694 u117 117),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z6580,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3808,(R Z7491 u92 92),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4369 u93 93),(R Z7745 u92 92),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),Z5292,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1973,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2958 121),Z6805,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4700 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1347,(R (R Z5453 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2198,Z6204,Z2198,Z2198⟩,⟨Z3386,(R Z6982 u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z5056 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2390 126),Z6430,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,Z7275,Z3632,Z3632⟩⟩,⟨⟨Z919,(R Z5146 u84 84),Z919,Z919⟩,⟨(R Z1817 u103 103),(R Z5739 u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 Z2643 116),Z6638,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3875,Z7545,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4069,Z7560,(R u1 Z7 1)⟩,⟨Z940,(R (R Z5153 u84 84) u117 117),Z940,Z940⟩,⟨Z1823,(R (R Z5752 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u116 Z2649 116),Z6652,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4391 u93 93) u109 109),(R Z7751 u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5304 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4712 u117 117) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1364,(R Z5460 u117 117),Z1364,Z1364⟩,⟨Z2212,Z6224,Z2212,Z2212⟩,⟨Z3428,(R Z6995 u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R Z5068 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z5606,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨Z3644,(R (R Z7297 u80 80) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4152 u84 84),(R Z7594 u92 92),(R u65 Z28 65)⟩,⟨Z978,(R (R Z5175 u84 84) u120 120),Z978,Z978⟩,⟨(R u116 Z1854 116),(R Z5784 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6718,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4477,Z7822,Z287⟩,⟨(R u71 Z1175 71),(R Z5349 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2053,(R Z5992 u92 92),Z2053,Z2053⟩,⟨(R u121 Z3059 121),(R Z6840 u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z4914 u84 84),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1398,(R Z5491 u120 120),Z1398,Z1398⟩,⟨Z2241,(R Z6296 u80 80),Z2241,Z2241⟩,⟨Z3489,(R Z7193 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5088 u84 84) u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1724,Z5641,Z1724,Z1724⟩,⟨Z2461,Z6502,Z2461,Z2461⟩,⟨Z3708,(R Z7416 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4239 u117 117),(R Z7649 u92 92),(R u65 Z64 65)⟩,⟨(R Z1070 u93 93),Z5198,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1893,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨(R Z2849 u63 63),Z6756,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4562,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5406,Z1210,Z1210⟩,⟨(R u57 Z2093 57),Z6040,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6865,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4975 u93 93) u117 117),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1416,(R (R Z5517 u93 93) u117 117),Z1416,Z1416⟩,⟨(R u12 Z2257 12),Z6356,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3525,Z7219,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),(R Z5117 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,(R (R Z5671 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u57 Z2518 57),(R Z6546 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,(R Z7464 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4319,(R Z7733 u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R (R Z5246 u63 63) u127 127),Z1106,Z1106⟩,⟨Z1953,(R Z5843 u117 117),Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R Z6790 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4650,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1282 u93 93),Z5431,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u74 Z2169 74),Z6098,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3355,Z6912,Z3355,Z3355⟩⟩,⟨⟨Z621,(R (R (R Z5035 u63 63) u109 109) u127 127),Z621,Z621⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5561 u93 93) u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2291 u76 76),Z6406,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3572,(R Z7256 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z899,(R (R Z5135 u84 84) u120 120),Z899,Z899⟩,⟨Z1788,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1788,Z1788⟩,⟨Z2596,Z6604,Z2596,Z2596⟩,⟨Z3830,(R Z7502 u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u117 117),(R Z7568 u92 92),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5157 u84 84) u109 109),Z958,Z958⟩,⟨Z1831,(R Z5758 u120 120),Z1831,Z1831⟩,⟨Z2665,Z6664,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4416 u93 93),(R Z7759 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z5956,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6815,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4722 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5467,Z1381,Z1381⟩,⟨Z2222,Z6244,Z2222,Z2222⟩,⟨Z3445,Z7015,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,(R Z6456 u92 92),Z2423,Z2423⟩,⟨Z3651,(R Z7353 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4164 u84 84),Z7604,(R u65 Z32 65)⟩,⟨Z987,(R (R Z5179 u84 84) u117 117),Z987,Z987⟩,⟨Z1859,(R Z5794 u109 109),Z1859,Z1859⟩,⟨(R u126 Z2815 126),Z6723,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,Z4490,Z7827,Z293⟩,⟨Z1189,(R (R Z5362 u63 63) u127 127),Z1189,Z1189⟩,⟨Z2067,Z6002,Z2067,Z2067⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6844 u92 92),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z503 12),Z4924,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1402 12),(R (R Z5498 u63 63) u127 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2245,(R (R Z6310 u80 80) u92 92),Z2245,Z2245⟩,⟨Z3498,(R Z7198 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5094 u84 84) u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1734,(R Z5648 u117 117),Z1734,Z1734⟩,⟨Z2472,Z6512,Z2472,Z2472⟩,⟨Z3715,(R (R Z7444 u80 80) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4264,Z7678,(R u65 Z68 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5207 u63 63) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R Z5819 u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6761,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4595,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5415 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2112 121),Z6056,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6874,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z564 12),(R Z4987 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5528 u93 93) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2262 12),(R Z6364 u92 92),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3533,(R Z7228 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z856 65),(R Z5121 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z5678,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6554 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z7471 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4354 u117 117),(R Z7737 u92 92),(R u12 Z158 12)⟩,⟨Z1115,Z5266,Z1115,Z1115⟩,⟨Z1962,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1962,Z1962⟩,⟨(R u121 Z2951 121),(R Z6796 u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4667,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u10 10) u58 58),(R Z5440 u120 120),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R u74 Z2177 74),Z6180,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3373,(R (R Z6936 u80 80) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5042,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1611,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1611,Z1611⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨Z3596,Z7265,Z3596,Z3596⟩⟩,⟨⟨Z910,(R Z5139 u84 84),Z910,Z910⟩,⟨Z1793,Z5708,Z1793,Z1793⟩,⟨Z2611,Z6616,Z2611,Z2611⟩,⟨Z3858,(R Z7522 u92 92),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4126 u84 84),Z7584,(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5167 u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1845,Z1845⟩,⟨(R u116 Z2706 116),Z6686,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z259,Z4448,(R Z7765 u92 92),Z259⟩,⟨(R u71 Z1161 71),(R Z5324 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z5974,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6821,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z476 74),(R (R (R Z4728 u63 63) u120 120) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1389 u92 92),(R (R Z5472 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2226,Z6260,Z2226,Z2226⟩,⟨Z3454,Z7030,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),(R Z5078 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5625 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2434,Z6472,Z2434,Z2434⟩,⟨Z3670,(R Z7359 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4176 u84 84) u117 117),Z7613,(R u1 Z36 1)⟩,⟨Z1032,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨(R u116 Z1863 116),(R Z5799 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2825,Z6727,Z2825,Z2825⟩⟩,⟨⟨Z297,(R (R Z4510 u63 63) u127 127),Z297,Z297⟩,⟨Z1197,(R (R Z5381 u63 63) u127 127),Z1197,Z1197⟩,⟨(R (R Z2077 u103 103) u120 120),Z6010,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 Z3198 126),Z6856,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4951 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u12 Z1406 12),(R (R Z5503 u117 117) u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2249 12),(R Z6324 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3505,Z7204,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R Z5100 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1739,(R (R Z5652 u63 63) u127 127),Z1739,Z1739⟩,⟨(R Z2501 u128 128),Z6520,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3737,(R (R Z7448 u80 80) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,Z4292,(R Z7690 u92 92),Z88⟩,⟨Z1082,(R Z5222 u93 93),Z1082,Z1082⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u64 Z2886 64),(R Z6779 u80 80),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4619 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R Z5419 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z6064 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R Z6902 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4994 u109 109),Z599,Z599⟩,⟨Z1574,(R (R Z5538 u93 93) u117 117),Z1574,Z1574⟩,⟨Z2273,Z6376,Z2273,Z2273⟩,⟨Z3548,Z7244,Z3548,Z3548⟩⟩,⟨⟨Z877,(R Z5125 u84 84),Z877,Z877⟩,⟨Z1762,(R Z5690 u120 120),Z1762,Z1762⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6568 u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7485 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4366 u63 63) u127 127),(R Z7742 u92 92),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R Z5274 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1969,(R Z5853 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6801,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4688,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5447,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2193,(R Z6194 u92 92),Z2193,Z2193⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z5052 u117 117),Z654,Z654⟩,⟨(R u64 Z1616 64),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6424,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,Z7269,Z3611,Z3611⟩⟩,⟨⟨(R Z914 u84 84),(R Z5143 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5735 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2635 u52 52),Z6632,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3864,(R Z7527 u92 92),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u84 84),(R Z7590 u92 92),(R u65 Z24 65)⟩,⟨Z972,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z972,Z972⟩,⟨Z1849,(R (R Z5773 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6708,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z268,Z4472,Z7800,Z268⟩,⟨(R u71 Z1169 71),(R Z5344 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z5984,Z2042,Z2042⟩,⟨(R u121 Z3046 121),Z6833,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4732 u63 63) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1393,(R (R Z5484 u109 109) u117 117),Z1393,Z1393⟩,⟨Z2237,Z6276,Z2237,Z2237⟩,⟨Z3471,Z7184,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R Z5083 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5635 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6492,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3691,(R (R Z7401 u80 80) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7633 u92 92),(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5190 u84 84) u120 120),Z1044,Z1044⟩,⟨Z1876,(R (R Z5806 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2832,Z6751,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z305 7),Z4532,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,Z5397,Z1203,Z1203⟩,⟨(R (R Z2081 u103 103) u120 120),Z6020,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6860,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z545,(R Z4962 u117 117),Z545,Z545⟩,⟨(R u12 Z1411 12),(R Z5509 u93 93),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2253,(R Z6340 u80 80),Z2253,Z2253⟩,⟨Z3519,Z7211,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z5663,Z1744,Z1744⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6536 u92 92),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3754,(R Z7456 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4311 u63 63) u127 127),(R Z7696 u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,(R (R (R (R Z5836 u63 63) u109 109) u120 120) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z6785 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4636 u109 109) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5426 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6080,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3328,(R Z6907 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z5004 u109 109),Z609,Z609⟩,⟨Z1584,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1584,Z1584⟩,⟨Z2280,Z6392,Z2280,Z2280⟩,⟨Z3566,(R Z7251 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z887,(R Z5129 u84 84),Z887,Z887⟩,⟨Z1771,(R (R Z5697 u63 63) u127 127),Z1771,Z1771⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6584,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3809,Z7495,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4375 u93 93),(R Z7747 u92 92),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,Z5298,Z1129,Z1129⟩,⟨Z1974,(R (R (R Z5861 u63 63) u120 120) u127 127),Z1974,Z1974⟩,⟨(R u121 Z2959 121),Z6806,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,Z4704,Z387,Z387⟩,⟨Z1349,Z5454,Z1349,Z1349⟩,⟨Z2200,Z6208,Z2200,Z2200⟩,⟨Z3388,Z6991,Z3388,Z3388⟩⟩,⟨⟨(R u74 Z696 74),(R Z5060 u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5592,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z6432,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,Z7278,Z3633,Z3633⟩⟩,⟨⟨Z922,(R (R (R Z5147 u63 63) u84 84) u127 127),Z922,Z922⟩,⟨Z1818,(R Z5744 u120 120),Z1818,Z1818⟩,⟨(R u116 Z2644 116),Z6640,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3881,Z7547,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37738 ok37738)
