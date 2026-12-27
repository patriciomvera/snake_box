import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s12864 : Store4 := (node (node (node (node (node (lf 548869) (lf 12819292335) (lf 1957999) (lf 7674593206973476683784)) (node (lf 7748434236364146507923) (lf 1679437) (lf 3195139) (lf 909809593067536406)) (node (lf 10805829787) (lf 8043744303020015894674) (lf 3457383) (lf 14899675230)) (node (lf 11879620749) (lf 15369789635) (lf 119861129461846) (lf 11879620749))) (node (node (lf 13422952585) (lf 12027736546106405347394) (lf 62129856913457) (lf 7674755336560062316552)) (node (lf 819742003801809042) (lf 6376005711) (lf 3277079) (lf 7305766425083811184672)) (node (lf 15100813465) (lf 118211661586583) (lf 3187075) (lf 114362497499206)) (node (lf 12819243183) (lf 1892455) (lf 131956697071716) (lf 12819243183))) (node (node (lf 1695919) (lf 57729259987013) (lf 811059) (lf 7674638245168773726220)) (node (lf 101715631349909) (lf 62127843434569) (lf 3408183) (lf 11140628518)) (node (lf 6912532515) (lf 122060489244826) (lf 8855355973274968883224) (lf 6912532515)) (node (lf 12282388643) (lf 9076870068535266164902) (lf 131954818023496) (lf 12282388643))) (node (node (lf 10805715081) (lf 127556839325832) (lf 16712130743) (lf 96766955749396)) (node (lf 14698111123) (lf 8855446076609906966672) (lf 3391829) (lf 114361021104176)) (node (lf 7046750217) (lf 53332689952801) (lf 1638472) (lf 7046750217)) (node (lf 9076653869361651925158) (lf 132506789404901) (lf 136354877866086) (lf 9076653869361651925158)))) (node (node (node (lf 1597603) (lf 4765294659) (lf 13503521126143398363182) (lf 96766150443016)) (node (lf 5704425477) (lf 44535388872717) (lf 3514795) (lf 7674755344256643710998)) (node (lf 10671579287) (lf 186922681647124) (lf 3309935) (lf 108864402407486)) (node (lf 11409850508) (lf 15504007331) (lf 131955757547606) (lf 11409850508))) (node (node (lf 147335631970308) (lf 127007083520195) (lf 1657386792259289136) (lf 8560226073697495678984)) (node (lf 963870386419851410) (lf 14027448523) (lf 3326235) (lf 8781541979780278698016)) (node (lf 11208532131) (lf 999917328870719638) (lf 109961363914776) (lf 8781650087062056714310)) (node (lf 16040452267) (lf 61029808136231) (lf 1884262) (lf 16040452267))) (node (node (lf 2214731789) (lf 57729259986953) (lf 2023635) (lf 936849886958714892)) (node (lf 828750302635278484) (lf 62128917192777) (lf 3162439) (lf 8560289140584953397286)) (node (lf 127005875298467) (lf 53332690034775) (lf 117659958689846) (lf 127005875298467)) (node (lf 303125) (lf 7584161895) (lf 131955086458956) (lf 303125))) (node (node (lf 14027071633) (lf 58829979623499) (lf 2039929) (lf 936830091722784788)) (node (lf 10805747853) (lf 5839167571) (lf 3359067) (lf 12752191550)) (node (lf 1333122667527847972) (lf 123710025113761) (lf 123158993305676) (lf 1333122667527847972)) (node (lf 136901614297241) (lf 136905372803301) (lf 7453115184498247565320) (lf 136901614297241)))) (node (node (node (lf 1409392645) (lf 14161633475) (lf 131407411994799) (lf 12349145096)) (node (lf 116558434312338) (lf 1495239061920055308) (lf 3195149) (lf 96767358402586)) (node (lf 14966579351) (lf 14295908500) (lf 3391859) (lf 936859778536783940)) (node (lf 3288719399) (lf 1603338648727339076) (lf 126458467762266) (lf 3288719399))) (node (node (lf 13758505101) (lf 127008023044291) (lf 16175194289) (lf 7453151215494289850380)) (node (lf 18143619768329) (lf 13893198023) (lf 3162411) (lf 828759099465662500)) (node (lf 11476983971) (lf 9076798001593970114710) (lf 7527172385566955733016) (lf 127557308317776)) (node (lf 1450033) (lf 128108608413863) (lf 2031736) (lf 1450033))) (node (node (lf 3288473609) (lf 57729796874249) (lf 1728691) (lf 1071933684510654476)) (node (lf 1270064574955216914) (lf 123709085556937) (lf 3293511) (lf 130853293113386)) (node (lf 126456052375714) (lf 122610245099727) (lf 112163608428616) (lf 126456052375714)) (node (lf 11437512780695877238806) (lf 66528037642341) (lf 128657222615126) (lf 11437512780695877238806))) (node (node (lf 1812111379) (lf 129206375243971) (lf 25233924200) (lf 8781541973183208931348)) (node (lf 10738630796) (lf 14698586323) (lf 3408225) (lf 1507396)) (node (lf 1433771) (lf 1859683) (lf 1671244) (lf 1433771)) (node (lf 16644513944) (lf 1117024664621449416) (lf 8559964864919107715080) (lf 16644513944)))) (node (node (node (lf 9740205143287027277828) (lf 55531042054213) (lf 1080995317645164718) (lf 936823494653018120)) (node (lf 118207768879251) (lf 13758972044) (lf 3162383) (lf 8560226083593100328986)) (node (lf 1297089471455674384) (lf 1761367) (lf 3424633) (lf 1044949469739221060)) (node (lf 7449468967) (lf 15571132642) (lf 126458870415456) (lf 7449468967))) (node (node (lf 1433745) (lf 1035945575865450695) (lf 16174948529) (lf 7453160222693544607756)) (node (lf 101715094462613) (lf 16040714439) (lf 3424565) (lf 96768163708966)) (node (lf 1351717) (lf 1558297154224209946) (lf 8855337958876459368472) (lf 130857453863016)) (node (lf 131953275027600) (lf 9076870068535266394310) (lf 9150566955237920948296) (lf 131953275027600))) (node (node (lf 9731940489) (lf 128107132035209) (lf 8121147447) (lf 122055186694156)) (node (lf 14698111123) (lf 132505178546321) (lf 3440973) (lf 104465416306736)) (node (lf 2617548809) (lf 1008928926708908190) (lf 123158724870216) (lf 2617548809)) (node (lf 101717107859607) (lf 66528037642313) (lf 136354072559706) (lf 101717107859607))) (node (node (lf 12013707411) (lf 1053955576194228418) (lf 2040049) (lf 8560009908611962896406)) (node (lf 2080595991) (lf 14430134467) (lf 3391845) (lf 1071965575314260038)) (node (lf 1925291) (lf 7181459523) (lf 125358553464916) (lf 1925291)) (node (lf 12752142490) (lf 1630361895557480490) (lf 8560009900915381501960) (lf 12752142490))))) (node (node (node (node (lf 1161964990027153412) (lf 12819292319) (lf 62129856929895) (lf 91268592222216)) (node (lf 1220629) (lf 44535388921925) (lf 3318163) (lf 936831191234412566)) (node (lf 10805829783) (lf 1744981) (lf 3391851) (lf 15570763880)) (node (lf 96768433094796) (lf 15369789603) (lf 123159664394326) (lf 96768433094796))) (node (node (lf 13423018121) (lf 12027736550504854511682) (lf 62129856716849) (lf 8560199052099731406856)) (node (lf 963857191877664914) (lf 7449747535) (lf 3326231) (lf 10737975328)) (node (lf 15100813457) (lf 135804653068487) (lf 3219847) (lf 127556637229126)) (node (lf 16040468655) (lf 61029942616135) (lf 1867876) (lf 16040468655))) (node (node (lf 113261375897744) (lf 40136939708425) (lf 679987) (lf 96766418878476)) (node (lf 101715094446217) (lf 53331750395977) (lf 3350935) (lf 8191246172719034187814)) (node (lf 6912663591) (lf 122060489179290) (lf 8412670144302153367576) (lf 6912663591)) (node (lf 12282388627) (lf 9076870067985174806694) (lf 136352864600136) (lf 12282388627))) (node (node (lf 11879456905) (lf 1044949476249747592) (lf 16577781975) (lf 12349243412)) (node (lf 10805797013) (lf 8855446076609906933904) (lf 3473749) (lf 122057602613296)) (node (lf 3288637449) (lf 193520556818512) (lf 116561923440716) (lf 3288637449)) (node (lf 9076653869361651925142) (lf 136904835916005) (lf 136355146301546) (lf 9076653869361651925142)))) (node (node (node (lf 13020446866) (lf 13624729795) (lf 132507192058063) (lf 101164197117960)) (node (lf 10268876947) (lf 1495239061920104516) (lf 3211529) (lf 114359276273686)) (node (lf 12819095707) (lf 1531270608053633044) (lf 3457393) (lf 130854635290686)) (node (lf 11812503692) (lf 15772442819) (lf 1753174) (lf 11812503692))) (node (node (lf 1207006482650996740) (lf 118211393167559) (lf 16175194345) (lf 127552476479496)) (node (lf 1253401) (lf 14027448519) (lf 3178785) (lf 114359947362336)) (node (lf 11476967587) (lf 1108007568553951382) (lf 125354526933016) (lf 8560226109981379395658)) (node (lf 12819226791) (lf 108203214782563847118798886) (lf 1917034) (lf 12819226791))) (node (node (lf 3288473613) (lf 57729796874309) (lf 2023603) (lf 12349177868)) (node (lf 828750302635278472) (lf 123709085573325) (lf 3211591) (lf 8781650069469870669862)) (node (lf 127005875364007) (lf 53332690001951) (lf 136351656640566) (lf 127005875364007)) (node (lf 169328146415636) (lf 66527500755017) (lf 125358553464916) (lf 169328146415636))) (node (node (lf 14027202705) (lf 12175256455500821782594) (lf 206716307161192) (lf 9932668948)) (node (lf 10738679956) (lf 6107603027) (lf 3391835) (lf 108863999754308)) (node (lf 1400875) (lf 15101321377) (lf 125358016593996) (lf 1400875)) (node (lf 12416630936) (lf 132506789388489) (lf 7674476113383164837896) (lf 12416630936)))) (node (node (node (lf 4630618117) (lf 15235375299) (lf 1080995317913796814) (lf 1044936277747367944)) (node (lf 47832447000599) (lf 13960323274) (lf 3244301) (lf 12349292570)) (node (lf 14966841503) (lf 14295908500) (lf 3252619) (lf 1044946171204288580)) (node (lf 4228259887) (lf 1603338648727339044) (lf 131956025983066) (lf 4228259887))) (node (node (lf 1679501) (lf 963883583378350274) (lf 16175145169) (lf 7674512144379207122956)) (node (lf 18143619751945) (lf 14966972619) (lf 3309867) (lf 12349374500)) (node (lf 12013854883) (lf 52232909840411) (lf 7822320290746845429784) (lf 130855843250256)) (node (lf 1369155862660497424) (lf 131407143526567) (lf 9150503904843137646664) (lf 1369155862660497424))) (node (node (lf 5435957257) (lf 128107132035271) (lf 135255098540210) (lf 108861046964236)) (node (lf 1302683) (lf 132505178579145) (lf 3342663) (lf 12349472816)) (node (lf 126456052433063) (lf 122610245099679) (lf 116561655005256) (lf 126456052433063)) (node (lf 101717107957927) (lf 7584161893) (lf 131955757547606) (lf 101717107957927))) (node (node (lf 1812127763) (lf 129207314784459) (lf 16712130793) (lf 7674755343157132083220)) (node (lf 2214846487) (lf 14295916739) (lf 3440993) (lf 936857586492899398)) (node (lf 15772016811) (lf 6913040483) (lf 117661971955796) (lf 15772016811)) (node (lf 12819194011) (lf 1925227) (lf 693629113969360904) (lf 12819194011)))) (node (node (node (lf 110511187435657) (lf 55531042086981) (lf 1076488969238724782) (lf 9127362568)) (node (lf 118208171548823) (lf 13960323212) (lf 3244303) (lf 122056126218266)) (node (lf 10805829785) (lf 52232641372183) (lf 3449251) (lf 14898937924)) (node (lf 7449600047) (lf 127558718603428) (lf 131956428636256) (lf 7449600047))) (node (node (lf 1695889) (lf 1035945575865442498) (lf 1085498367650955440) (lf 7674521151578461880332)) (node (lf 101715631349911) (lf 16040845519) (lf 3473717) (lf 12349390886)) (node (lf 827429) (lf 1558295504352788506) (lf 7822338305145354944536) (lf 8781695136252470034526)) (node (lf 1466419) (lf 9076870068535266394278) (lf 119860189937736) (lf 1466419))) (node (node (lf 10805715085) (lf 127557309112518) (lf 7986798647) (lf 8559964871516177481748)) (node (lf 1794203) (lf 8855446076609906966728) (lf 3457357) (lf 11811717168)) (node (lf 7046750245) (lf 1008928926440472734) (lf 126457259802696) (lf 7046750245)) (node (lf 105015642841255) (lf 8121098345) (lf 136354475212896) (lf 105015642841255))) (node (node (lf 14161191059) (lf 1053962173398221003) (lf 2040033) (lf 96767089967126)) (node (lf 6375596059) (lf 14430134419) (lf 3457381) (lf 936859785516154954)) (node (lf 11879669925) (lf 7181459491) (lf 126458065109076) (lf 11879669925)) (node (lf 12752076954) (lf 130857656139978) (lf 828752500516749320) (lf 12752076954))))) (node (node (node (node (lf 1335443) (lf 105015575691422) (lf 62129856929871) (lf 828759097586614280)) (node (lf 5704425491) (lf 44535388921869) (lf 3326211) (lf 10066886678)) (node (lf 12819112095) (lf 46734814781461) (lf 3457387) (lf 15973417070)) (node (lf 11812552868) (lf 15772475619) (lf 125358687682646) (lf 11812552868))) (node (node (lf 109961364504713) (lf 113812943986883) (lf 62129454063665) (lf 114358336749576)) (node (lf 963870386017198226) (lf 7449731143) (lf 3490073) (lf 108862389141536)) (node (lf 1008894837821472912) (lf 122609976533143) (lf 3416479) (lf 130855172161606)) (node (lf 11745452199) (lf 61029942616103) (lf 131956831289446) (lf 11745452199))) (node (node (lf 1187857) (lf 57729796874311) (lf 1666396739890462770) (lf 101164465553420)) (node (lf 101715631349897) (lf 62127843418185) (lf 3178821) (lf 114360350015526)) (node (lf 100617059360931) (lf 120410617757850) (lf 8855446045267516456984) (lf 100617059360931)) (node (lf 1466531) (lf 1908841) (lf 8043744298613848326220) (lf 1466531))) (node (node (lf 14026940553) (lf 127557309112456) (lf 16577781943) (lf 891794094777991188)) (node (lf 10805797005) (lf 8855446076609772716176) (lf 3490133) (lf 127555160834096)) (node (lf 7046832165) (lf 193520556818464) (lf 117661435084876) (lf 7046832165)) (node (lf 9076626847213796245654) (lf 128108608659657) (lf 136355548954736) (lf 9076626847213796245654)))) (node (node (node (lf 872488965) (lf 14161600707) (lf 132507192058031) (lf 891813890416492552)) (node (lf 14295408787) (lf 1495239061920104460) (lf 3227913) (lf 127553416003606)) (node (lf 14966579355) (lf 186922681532436) (lf 3482023) (lf 13288128580)) (node (lf 1433647) (lf 15772442787) (lf 123159932829786) (lf 1433647))) (node (node (lf 1207006482650996740) (lf 127007486189767) (lf 132507192074417) (lf 8560289124092278980616)) (node (lf 18143619768341) (lf 14966989007) (lf 3211553) (lf 130852622024736)) (node (lf 12013838499) (lf 1108003719927611542) (lf 131951596797976) (lf 122059347443786)) (node (lf 16040452263) (lf 128108608643239) (lf 136355548954736) (lf 16040452263))) (node (node (lf 5435957261) (lf 44535120437257) (lf 1859795) (lf 1071957875780075532)) (node (lf 828750302635262088) (lf 132505178595533) (lf 3227975) (lf 96768432144426)) (node (lf 100067236438178) (lf 123710025195735) (lf 1490998) (lf 100067236438178)) (node (lf 1499191) (lf 8121032807) (lf 131955623329876) (lf 1499191))) (node (node (lf 1204243) (lf 120410416455883) (lf 206716307161192) (lf 1071938082557165588)) (node (lf 10738679948) (lf 6107619411) (lf 3440987) (lf 111063023042628)) (node (lf 1342130966160039970) (lf 15101206689) (lf 126457528238156) (lf 1342130966160039970)) (node (lf 16644513974) (lf 136904835899593) (lf 8559955857719852957704) (lf 16644513974)))) (node (node (node (lf 1122313) (lf 46734412161093) (lf 1080995317913796782) (lf 1071957875511640072)) (node (lf 10256632915856673923090) (lf 114362968260748) (lf 3260685) (lf 936833390257668122)) (node (lf 1318945) (lf 14295908500) (lf 3375481) (lf 13959299140)) (node (lf 7449485359) (lf 1603336999258325028) (lf 1785946) (lf 7449485359))) (node (node (lf 1216014783430770704) (lf 1035941177416278210) (lf 16175145137) (lf 81373255860236)) (node (lf 1261021641035644936) (lf 16040714443) (lf 3309873) (lf 127554355527716)) (node (lf 15235080355) (lf 1558297154224275530) (lf 8265042148516679974936) (lf 8560289163674697580624)) (node (lf 16174686383) (lf 127008828350631) (lf 112163608428616) (lf 16174686383))) (node (node (lf 3288604689) (lf 114912455614601) (lf 8121147495) (lf 8781541968785162420236)) (node (lf 14698143899) (lf 123709085556881) (lf 3342667) (lf 1044936280431722544)) (node (lf 1035927981531652258) (lf 1008928926708973774) (lf 117661166649416) (lf 1035927981531652258)) (node (lf 105015777091751) (lf 8121032805) (lf 136353804124246) (lf 105015777091751))) (node (node (lf 10134659219) (lf 129207314800843) (lf 16712016057) (lf 114359142055956)) (node (lf 4228128799) (lf 14295916691) (lf 3490145) (lf 13289062470)) (node (lf 1400995) (lf 7181475939) (lf 119860995244116) (lf 1400995)) (node (lf 12013887643) (lf 1630363545429098570) (lf 7674539163777948139528) (lf 12013887643)))) (node (node (node (lf 10201727113) (lf 97926681079912863791333380) (lf 1974385) (lf 999873890375729160)) (node (lf 118209782161559) (lf 1695823) (lf 3260687) (lf 96767761055776)) (node (lf 15100813471) (lf 12618104422856248672326) (lf 3473785) (lf 15570108484)) (node (lf 11879702699) (lf 15369781412) (lf 1835104) (lf 11879702699))) (node (node (lf 1433759) (lf 1646665) (lf 974899) (lf 828750301761896460)) (node (lf 101715094462601) (lf 8781650092566125297862) (lf 3506485) (lf 1044936279760633894)) (node (lf 15369281699) (lf 122610245001371) (lf 8265060162915189489688) (lf 15369281699)) (node (lf 450611) (lf 8781695141208057757862) (lf 123158724870216) (lf 450611))) (node (node (lf 11879456909) (lf 114362699792520) (lf 16712130791) (lf 7305631310497920057364)) (node (lf 10671579283) (lf 8265082710607389065360) (lf 3490125) (lf 108863462883376)) (node (lf 3288653833) (lf 1004422578034032798) (lf 128656283091016) (lf 3288653833)) (node (lf 100617327796375) (lf 7584161865) (lf 131956697071716) (lf 100617327796375))) (node (node (lf 10403111059) (lf 1053962173263995074) (lf 1974497) (lf 8781442895090918227990)) (node (lf 4228112407) (lf 14698569923) (lf 3506533) (lf 13557497930)) (node (lf 11879669901) (lf 15504023779) (lf 131955623329876) (lf 11879669901)) (node (lf 11946770586) (lf 130857656139946) (lf 7674584199774221926408) (lf 11946770586))))) (node (node (node (node (lf 1597587) (lf 1597507) (lf 62129856929839) (lf 7674638242969750470664)) (node (lf 5704458261) (lf 42336231399437) (lf 3482023) (lf 108861718052886)) (node (lf 14966595743) (lf 186922681647172) (lf 3285391) (lf 1071984267011932264)) (node (lf 11812552844) (lf 15504007363) (lf 126458199326806) (lf 11812552844))) (node (node (lf 1155085) (lf 118210990497987) (lf 1657386792662138960) (lf 8191291192222633558024)) (node (lf 963870386419859607) (lf 7449862223) (lf 3277083) (lf 8191246169420499304480)) (node (lf 2886000675) (lf 1108007568553951430) (lf 3383707) (lf 8560289158177139441734)) (node (lf 12819226795) (lf 57731273252903) (lf 136354877866086) (lf 12819226795))) (node (node (lf 1140957193) (lf 44535120453641) (lf 2023651) (lf 909828289194442764)) (node (lf 720660063086346376) (lf 62128917192781) (lf 3195205) (lf 127554489745446)) (node (lf 127005338427555) (lf 1826911) (lf 8855464059666025971736) (lf 127005338427555)) (node (lf 1466515) (lf 62129454243941) (lf 8855464088253328293964) (lf 1466515))) (node (node (lf 11879587985) (lf 1663051) (lf 16577650871) (lf 909808493555908628)) (node (lf 10403094669) (lf 1728595) (lf 3490135) (lf 130853695766576)) (node (lf 7046832137) (lf 193520556703776) (lf 119860458373196) (lf 7046832137)) (node (lf 9076653868811560468630) (lf 136904835915977) (lf 630578719186059272) (lf 9076653868811560468630)))) (node (node (node (lf 4630585349) (lf 15235342531) (lf 131407411994831) (lf 936849886690279432)) (node (lf 14295441557) (lf 1495237412451287052) (lf 3178765) (lf 130851950936086)) (node (lf 12819095703) (lf 1745106) (lf 3359091) (lf 1071965570347876420)) (node (lf 3288719403) (lf 1876069) (lf 125358956118106) (lf 3288719403))) (node (node (lf 1187981) (lf 127008023060679) (lf 16175194321) (lf 666609715228344332)) (node (lf 13745439023113) (lf 16040730831) (lf 3408169) (lf 828753601907441700)) (node (lf 15235063971) (lf 1108007568553853078) (lf 1245208) (lf 122059750096976)) (node (lf 16040583343) (lf 131407277777063) (lf 1966192) (lf 16040583343))) (node (node (lf 2214731785) (lf 57729259970569) (lf 1859763) (lf 9395798028)) (node (lf 1269787) (lf 132505178595529) (lf 3260743) (lf 12349423658)) (node (lf 126455515504802) (lf 123710025162959) (lf 9150503894947532996662) (lf 126455515504802)) (node (lf 11437512784544503578662) (lf 7047274569) (lf 125358687682646) (lf 11437512784544503578662))) (node (node (lf 1543675923) (lf 120410282221763) (lf 25233924214) (lf 108861583835156)) (node (lf 10335977612) (lf 14430150867) (lf 3318163) (lf 114361557975108)) (node (lf 163834346455083) (lf 123709957996704) (lf 131955086458956) (lf 163834346455083)) (node (lf 136351858475160) (lf 1117024664621465800) (lf 82472499068936) (lf 136351858475160)))) (node (node (node (lf 4899151881) (lf 55530505183301) (lf 1080995317913600174) (lf 909801896486141960)) (node (lf 100615582834835) (lf 114362968260748) (lf 3293453) (lf 1044919782925172762)) (node (lf 1297054836638023696) (lf 1745044) (lf 3408249) (lf 999913472794427460)) (node (lf 7449468971) (lf 1603338648727093284) (lf 125359358771296) (lf 7449468971))) (node (node (lf 1302673) (lf 1035945575462789314) (lf 132506789224625) (lf 675616914483101708)) (node (lf 84122774184073) (lf 14966972615) (lf 3391797) (lf 828759099599880230)) (node (lf 8338730055520019054755) (lf 1558297154224275482) (lf 8412616101106624823320) (lf 127558247841886)) (node (lf 16174686353) (lf 135805189808295) (lf 117661166649416) (lf 16174686353))) (node (node (lf 5436219409) (lf 128106595147913) (lf 8121147479) (lf 114358605185036)) (node (lf 1269907) (lf 132505178579089) (lf 3391821) (lf 1071957878195994672)) (node (lf 3288653861) (lf 1008928926708973726) (lf 119860189937736) (lf 3288653861)) (node (lf 105015777091735) (lf 7047258185) (lf 131956025983066) (lf 105015777091735))) (node (node (lf 10403094675) (lf 981897982156300482) (lf 136905708339384) (lf 127553281785876)) (node (lf 6375612447) (lf 14698602707) (lf 3514795) (lf 1044943977549987910)) (node (lf 15771984035) (lf 7181492323) (lf 123159530176596) (lf 15771984035)) (node (lf 12752142506) (lf 1630363545429098538) (lf 8559982879317617229832) (lf 12752142506)))) (node (node (node (lf 109961364504713) (lf 56630687899719) (lf 62129856913489) (lf 108860778528776)) (node (lf 118209782145171) (lf 5436465223) (lf 3162391) (lf 12349341728)) (node (lf 10805780625) (lf 122609976631495) (lf 3506553) (lf 1044957166320730180)) (node (lf 11879702695) (lf 15571132580) (lf 126459138850916) (lf 11879702695))) (node (node (lf 1695903) (lf 44535120453701) (lf 811091) (lf 8781370831999322030092)) (node (lf 88520954912905) (lf 1712209) (lf 3359031) (lf 1071957877524906022)) (node (lf 15302172834) (lf 122060489244874) (lf 8412634115505134338072) (lf 15302172834)) (node (lf 1499315) (lf 9076843046387410583718) (lf 9150639012831959007304) (lf 1499315))) (node (node (lf 14026940557) (lf 1044949476249747592) (lf 16712130775) (lf 8560009907512451268628)) (node (lf 14698143899) (lf 8855378520966094717072) (lf 3375445) (lf 111062486171696)) (node (lf 7046832167) (lf 1843297) (lf 131954818023496) (lf 7046832167)) (node (lf 105015642742935) (lf 8121032777) (lf 131956831289446) (lf 105015642742935))) (node (node (lf 14161240211) (lf 1053962173398212802) (lf 16644964576) (lf 12349259798)) (node (lf 6375596055) (lf 14698569875) (lf 3408231) (lf 13960151120)) (node (lf 11476967565) (lf 15772459235) (lf 1736788) (lf 11476967565)) (node (lf 1564735) (lf 129207784521898) (lf 828753600028393480) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p12864 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c0e387f785f6114a39dc73b0fed1e261ea878890370e6440cc43305351f363e686108edf1dbc1864817807a0492401c19d03711fe628b846a8fa706a420b47d1855a1f4a124c2490ff1149e0268526892706843e8400d801a124a3cfc10d0f3d0f1e008880286e70f1c1b9481581b60d0a409c0db0fdb0d0422881fc8e8f0b1c1b144898fda12243a34811837e07823b8c13b0ee1203e0cf8152901b04a40a8480b889e0efa404c11306b11f2610d87c8900f01ac033836e8ec311941be83b88e771cec3b0480582f607f23fbc62b0e771fdc39d47fd8712002a3cfc2b3067a0d6220ac10f0409104e2098041082901260bc81848053012401444e785d61ff218ec457063a139c3cf4803809200aa400c46703cd1ffe1be83988ffb122418347fb848e1c523fcc70d049e1c8a124c24304921c723fbc24704921cc23fac621050e17aa39dc72104a21c8a222c46b088a1452394c44d088e0cb2393c3f107de0f061be839c877b0f0422383bc8dd7090c37746cb80660a6a245c6c90c1912160078019043a121424546c9848e093437546c38e4e1b2436183a30d951c9e39d8727074a1ca239dc3a707521cea3f9c0db01d51fc60ae81590d611fbe1be83be8fdb021c3db47eb837e07e2189c0090e820c4a3f4c77302991f9e10984528f3709b43cd44b380b20082130c261096609923f2c44103950e461ba83908fc7119c19547e18276072c25d84bd09de13941c9843f06111f7e10c87ac8d070df434144dd89ba13f21fac40306ee0fd23eec033030d1a0e1f283988c770b1421346378d0618ec14186368d070a1414386828e7b09a439e47db89de12ea3ecc37507251dc61e98392866b09a419a448d801a006424687708faf0694098814e8fab067c27947d386b600dc17043618e360d8435147d180ce1f3e08280428f9b1bc412686fe8e9b0dd43a647cb85ee1e823e4c375072918be14282830c5d1f1e12686848f8b069c02147c387fa1d8a3e0c1ab02991206240848a8f7f0e1c3dec46508a51eee01d80208153042403e80a88f5f0ac43d747b9806603c21b9c37307251ede17483088f6b1e9418747b3834e08123d8c2f1061d1ebe10582348f5b133427c8391087e0c1a3d5c3eb07310afe01982be8f5300cc06d80ee8f4f119c0f147a5889a0e623d1c2ef06211e8606d83408f3f147c237479d8a2e11ba3c0c3830702002a320c30901060afe078829b022a0afc1b34123836a1e0208ec123023a010a270c37f0735132e0bc81f6895b1384237411786ea0fe2014c117095a00a2248c49109950146029804700a2190224fc011009200a4247c095093e123a3cdc35105ee0cfa26ac04d0026149a107c38d09a90836107820d08a51e6615582348f2f04b409f443780d610da1b4c3690249044608880a08f2b018c284479386fe0e623c8c205037e07f23acc1130eb11e3e20c8417070a0ffa3c6c2ef061d12b624884ac8eb306bc3ac416d801a011c0b64527851200aa292c0c303d5148e004813e8a1f04bc09f450d835e1062284c0c300390886104822089670aac11d416d805212cc0b64505835e081205fc061017e007227bc2eb042a0c1a04ac0f30129135e29284d689eb13dc27a44e789ee139a272c4f709c9137627b84dc8a03143428244fb8a1a140226dc50d09b513be28684fa888b149c22244c789de1422240c5230901121629184c6888b143c2224003890a000a240c48100051e2e02c801c8eb7082c3ad475380ca1d4a26ac38b0015130e26184d4812b01bc05680948f1304ec3a64787825204fa3c2c09701011e0e04d832c8b8b06a420d431b856e0f0a01ac31b0b8900b601a802c8f0306dc021477f833e010a3bec03b03711dc6006802c8a2314942888444886f10dc0dc44d3827e04ae09581868933130c2694035893200d2290c0c103e1124e0238029003212362468492866f0bb41a483368a370bac18344b3896613bc24b4519806e0072289c2eb0ee1122624484e48a0f067c28544eb8a4a13aa270c51b0a31133629284e0896b0abc02144b18a4212c2246c51309191246291849089331264290848e893700d4110849b0a261332039c073090512761548042890700d424e84a1012906ce0d984830969127e290849e894f141c253477b87ca04fa264c52109911de602a8777822e00d43bb84aa8a07149428147778a4212623bac1ab0a1704a40a644f38252053a243c4870a150f6616483d909e51dce099813508a51dc6184876f89ca11bc244c4890a3d0f2e22a83cb08d512de29284b68edb04bc00544bf8a4e12fa3b5c2ef0ed3023c188476785d60c220e7c1bd0286073a252c489094913a629384e88973146c25c44f388d60b961b185190a3613ca16dc2db00760b923b2c2e9060d04b6096812b03f91d8e158820b04fd1d8631282450c3d1d7e002813e8ebb00dc01d8358803f018405f801e8943141c250412f825a04bc229475b856208ca3acc2bb00850c0603d83008eaf111c226832a8eab117423b40c580c2031400e475384b200823a8c06300410d5e03381b8865f068c20c4329865e1124194435586ae00fc1aa474f820e0da415683588e9b11b41c9851709f3149427c474b84d20cea3a4c07b00fe03aa3a3c45708dd1d162268449077e0ee43a1c1ad02991d0617982f500151cfe09881a502a91cf61a482ed0669) (q (ReplayFast.packedGroup 6 0x33606c808b01dd007e0d9800f023206dc09e8117030e1f5c00f84b10199007e07780ed024e007c420411788fa10e43f88117095506de007811908fa06240c587d7036e10e401084ab0a0a045e08b879f024d06ce00787ed0796192c3f881870da61f5c35d81910366057c38141b38096107421986ff0de2004c29381b3092d1fc621a87510faa1c0c30881610d750f2e007812701b60f2a3f6c18b086a0e7a3c2c0d710091dd600580d7105914a6233885c8a43022c3c244b18702206a240c565042a1552215c4630fed0c5608981f8833b0ab41ad412781da1484077410984f203a61c0839881cf10e414b40c7833a068c1fe40a18212028a038c10900fa0282029c21104ed0066226838107060c52007c0e7018e039c21a843301ca03a423e84b308561bc430886ff0f9a1b4c00780530032058c359401981d2198c072869300e204f40bf81fd03f6212436781c7037e016c3ba80ab0d76002c00c8127040e1202215c1f103da21ac0df81fd02fe05d41ce844d0702020400540e787320e7c2278381070605fc0fe80cd81ae002a063c43310aa031c1ce844f07020e0c259800b01ae07f40be87d7085607c404584b0818f21540bf84b301ce031c308869f0f9a033433180b30a51039e0c0817f0966039c0fe81bf03da203442040c783e207b406381bf03ae07da16ac03705a91efe0d5814e8f2321641a24759835e106a309c2b7046912c630981f0879712c41e546e98482187a36ac00b0bf70bfc06c85fb0e860d122fdc34101b2002a06ac35301aa0d02215c42b0bf61fc435746bd88ce1fda302c1c10c09184e0f68097018d13b601c803b083510ae276842a8c0b070c00542dd855a0b722e0c1ad029d143616183668a0b1aec35981590c2113b60b181570bfd139e30986d502ba1af225cc741062912c62b08571042a15fa255c033052d10b622881e0879716c42d485610afe165427383ca88571adc3f8860487e7048423f435f8b820b0c2e4433980f201ec2294327807600fc09242df87ca1c0a08ec11d0d6e058430241bb879216a208ec15f02ce17fa08cc37f02f20ff408c80db0fda07ec0d781130f2104661bf817907fa0e64215811906fe05e41fe83ff056a047413b8211073210b41ce847f0ffe0fb423a880d08320cbc0c6c0390042210208cc11d023211ec2d8411d86fe05e41ff83fd00661f741388189034610c409e81b900ce002c06b80ec82330dfc0bc83fd07fe0ad4133827704220e741cc8139085a0c9c23e818d037604640c081a30372047407880ed0106033c40383470b2a0ce427684b9039504660bc837f07fa0ffc15a827704220e64216832708d207b40c3802f023106360fe81f702df034c282411988fa0d7c1f982df03f6034c021818d0da61b3c08c816f096212aa16fc1af0eb2143408e836f07ca0b7a08cc1fb0dd2039434f805501ea0462216c179037e211c3df81f704021434021842d005e061a193c37f02f20ff41cc842b107104461968111064d21de1f8870290e305ac438487581b60d12439c449061d21c613383f890df00e401b82048cff024c33f486d88ca0eea3fec2eb05d216021a6c34d0f950b5601d835c85970b5416580428fc3118c2298387870e1ff2280c4590a010eae1e987e086ef0ddc22d840302860eaa435c0b9017603aa434c0050121219e106823a90cb086c28d84fd072d0cae195832d056e0d62431c1ad0fd1218601d835a90bf01a4092803f05c1217617c8452909f0b1c161855e8f6709a41fa476583fa1ecc0fc4743856609e226dc2150ec90c1e3a1884e85170bac10a82c304d20c1c14584db09c50b96172846e90030274400474b85d61d2a3dec37d0f79216e0e281f690b30acc1ad484d8a9207da420c6bb0c22057436943f786ee100c1fb483f820a03aa416c1f90a9307140e3800a80b3047c0788059018d115e22c84570a91016e07580ef00b6049240cc83f05311f2602f82e28f3b0f8c23b431590820c5219dc0cf0675009e01380ee811f023c18b4511827a002a13dc11704f6144413e8211061d144613d8511001209fc16686ca8a2320ec08b44d985860d8a256c44f03ed11560df820103ed09ee3d88117822e15fa109c0870611045e2d5847908fa045c2d8859d0a2221343b1826704f609f415482b50012001c1f082130ae216a42b08455042a0b0c25684d90515144642688188a0306f4288879c851f086c3d64117909a045c2d8884d006616742d1859505d620b208bc2670b4616542b882eb04360c1c27184ef09b614043e4828f022e04e4013816b03111f9e10887e687c30f8442b83bd08761d84283421387d60e64109800a90af0df41f0839a90ab0df41f0839890a70bfc070834090a30aa413c484f88c60ee2426c0db06821fb417f8211109705d40054849820204140fd4847837e080c0fb4845827e0612421c2a9061e0bcc178827e90830234005483f84fe0aa414d483d807e081241dc741061d1c9e393839e907311a423f483780ca008241ac1211067001c048483185d600cc320c64108e120be0de81ca8a27021c289482d8c820f54238481980661b2c40c82a91059190628b851f099a13d4320444586ee115422244fd89ca13f2416c27f1057084c1cc4829878a0e62413c139073920962218308904701a417148218a2e11c23ffc3e30ffd207e03581b8903b) (ReplayFast.packedGroup 6 0x63e079806f078e120c1518654816f025424d802100ca1c8204ac0a1093612cc09486730046008401c84f30ec207340328061012a02dc3558657093e19d207ac1db110e107416a40b7802a030c3d44095814200d424d8021007213cc01181290ce60e84022875100c212cc05b80f5031e088426784d10942131c04a80c30c9502561d081cd0c6a0254204863e831f03d424d84b30c9d03d6094849b0ce6008c0308021008a00e427983a1006a02840c7829f0156073435180f3090601bc33580c30de102de373869d0db603cc11f82a48143126c010803909e604a433987610ea202dc05080f50cf5064e1448013047e082411084c5043903d624d8021007213cc09486730ec202dc050849b004200e427980650d1e1a2c2118129027e2154342823f0abd028624d8021007213cc1d681290ce611940118065007600dc3a88061002a02840ee809d027e221c42a835d0da61c141b787a90846157c2cd823f06c102de343849b004602ac03084b303be02dc33786530e1203d4352403589361d4401a86dd032a1c9201ac49b00c2064c01a86ad093612cc011802100ca04a43398733007213cc1d0819701861c120cbc1cd032e127c04a86510bc6128a0cbc6350cda063e2488220806b06540c9849b004200e427981290ce61d840c783ad08ca0734032803b006e1d4403084b3032e076c443841d0c86084414a81f306ba00d20cbc19503361b620c9c49b0ea2064c0cd8195032e077c36c419789361d4433d419389361d440c9867d01421b5a0c9c1930d1e077c385418f89361d440c78197032a1b320c7c6e7031e1b4224dc12909360ce640687d70f7e1982108c45304220ce232ac70f05121952330c1bf03ed00d636e86db0dc61b7c3708691050600d2204c2a3032a108c20442a584120a9220ec5290839190e321869d093e198224dc1290ef61a02152c2a50935142e394850a910f114c17ec2ff05fa002a344c70508461b4a340c1290cf304fc1be850a8c73113433c46378c6e1a04344863887670ebc1d9850a8d130a24344476182521d8409f4425884a107c37345ad8b420f542d641d9816e01d428c80a2814302f40ec80a090fb207c020887c910b0fb43c9488382f2061a26ac0e105fe020211ac257046a0ec400480210072053a248c49109a916de1a485b68c27184c3ab46738ce60082210c73308421b82440c5490ec921fe3de814e90fb01ac171487b87d6216243cc44b089e0eea40cc033103121ae11983c2818f031c40f406180c200820abc6b30da6055c35d42b583da032213bc2b504ed21760a787d7033e060a42cc7810731212604f80808c27184c394484784a60e6234dc0ff0d3519e604083868cbf197c05686789087113c0d54369820e0da22fdc0050bf5158e167840b045a0f8224ac563092a1c32245c48b0de508de223844f046d023604683868ff7096436547a98c221d4c37f46af84361aba39fc4d30315179604187a88bc7126411045e18fae07da09bc149026d125624a8720896b0f9c3aa415582aa1cfc0fb43fb8bc2179420185e2865b09bc14c41a987fe0fec0d48418824b019c0924111865a01d4088437787920dda0d5c1e303ca06ac25a4155835605523f2c20f07fd1f3e22783988c33186414286168d0318dc3404233841a08ca3ddc3eb07350d3e1a7836f05560ca23b9c5c50eb207da11bc20d046d187e0bc818889870b1c213439389f212dc3f28392895308bc3f744a785a20a6a24ac563049a187a150c00f08fd09ae089835a81a305e41ff404d889e111c0f0402b835e1f3a000c2a1009a0a1419980d10952129c261849504d600040154035866600d23b1c41308320ad41ff46738072053225ac773029d088614f823f04410dfe1bf839c876f01ac25a43b5876a0edc22944b5834612d2334c2b9047508d612b83b10f7608d2319c33d0ec5158e2b187fb0c35158e11f82430c490cd62ba8563066a15ca317c62f0cd118c63188673050e18ca318c289050618c2246c04709191e9e0f887a689cf07f408581f6823b0474273481b84961c8240bc2c706cd0b8617082649017112c22783b8900f112c40547f982fa06840fe810b00851f0600580e110591eb63658843096116063f985808d6f08ac19644dd8efe0eea264c29109ba0e5a262c4c909891ac623281e686730ce400546af8f5a1fe2224c24d0db5107620e800a862b043418a405385ee014a19ac2ed066910b6224842c83bf04a40ef87c082b71abc0b2815b0d6d1abe358815f0d5d142e1cc813e87c7019412c82e309660b6c1548298834b0df41f1839a826304c40d2814c8143142c01c801c80c7018c0cf81b880fb01f4050480580c20492012c0a7006e00921b1c2b1041608ea197c1a30efa0cba153c2a705460d8a3fbc27306891fc603a80a48fdb06b40a9479f88be11da37bc2fb06591ba6416807d001512761d483a50ded123e080806909390f1e24783c68c1b0dfc1fe45f98dea0e9c35d40ad815e02b42fc45ff8bfe0ea430646bd82d60612293c431031512c60198298895700e401d84168493092430d86e90c55125e04f81e4883b181435e43cb812e079207ac01101ea00a200fc465077d003e00f800f0f6906de1c1813d0735003e007801f086a061c0ba883a836707cc076401f90aa007a093c4390d95045e01c881681b303c407680770121))) (q (ReplayFast.packedGroup 6 0xa160118610845b08b4234801903de003c1f587028207040c2c2422f86ea11643c4422d8032168c10bc45908d6145c27c821382761f62102c4130e09052e29685130b25016e00c845908d6145c28184cd096e14ac18181bd010e072c3b381390b1e084c3e582f701aa0d3406d8875087e052c3a1883300b5069e3a68375014f04e40a54025814e009433f4103891215e204dc09b0af9029e33f80a70fe2040c207418f86fa10420b7c2030509056e1f283ac81ff0e2407f406980d20da20a6c0070bf5052e0ee88710961051e10c82170a75042e057868c8033042c00c814b0d06069a099c4250841010e021867e821f1fcc08a8365068e063a085c019053d04162c287b70af1029615a80a901d5026e2448588808702943f882f5062100fe11781b706fa0c1c1d64019829600fc021801907a1010e04d814b0d06010c0008431027e04140b7812c820b134c09f817f10b5026e04d8001020a052a021c03f013600040a583c5020a102c20684310a4e06140178175008612e43a082290ed20eca082c3c5087606d406e810505820ef40878122820b04cc098814d040a216a06ec45108961fa443c409b829600fc00083c5011a1a0c21c842f013608b409881471089026e43983ba80e30b4c365403f829600041e280dd10f606dc0038071008200fc102877480e3000404d807101ba052c43d800701ae071c41681fd02e20f1420d876510de10ec08287f901d903761e8807180e2215c0a5887b078a06dc2b18001000e1dd443780dc80e301c4218815a80e3056c206840b029601c4021802f0e7d01c600083c500e2034c22b846f0a2e133408581f9014208a42a4410b8216020c1d487b7067508b6098814d02fb04a40c2415b80020f1404d814b087606d40ad803f045a0b0410280a1026207da0adc3c50876052c000812302b621e41de810f8452139c069817d021e124c076415b878a10ec09181b5000204ce098814d0266139a04dc09b0002052c43d82cf05b2126c06ec00701ba035c0e3888103fa04140bf80ec81370f4421c814b05b20b3c194840d0086026c0698796813711a400081ed030a04c40ad4071845e026c0384329800211a40f68331078a0d0c194433180020f140c2813106620ef21a1c25500260ef206fc0df07be0d0c228831487bf037c1a243db824605ec27340dd800e2134416817101ba010a198c25506531b4c0b38610821f0f14087887903f1043e098884c80e30284231831509ce05d43a28331021e01c40fc409b845e0f6c228809b062a0ca200cc0190f550bbe0e384d48223118c11782ef02221e8a1edc463045e1e0a1e6c21b0ae10eb623184a88297123c0a541e38fae078a02fc05f030d0d7600587810a51052e1ef814a8147022c26a40018002069c1ae837d105101d62378517099a12dc41281ca809b111c227844d035601d4051803d021e013205ec0070179078e1d6814e834f0f6c1e685a482970f6c2af40fb8296105a000c47d000102f61e2885880030d7425084a3093e11a41ae848f017a0f143e781e303e221ec0db800700da17ec06b877509220d540fe8693034e080c37e870102fe03ec0f0864b00021bfa0f1c46906ba123c20484a3078a1f3c23381f103c6027c43d44a3893e0d7424783c50f9e21ec04580d703fa05fc07744a1878a1e4a026c383029e013224fc35d09370f141cf43ad833e061205ec0bd078a0b4c1d68264817b1eac22383c50f260b4c1cf86830f9e099412d8013017a0a6c0c0843b05721d62248c74304f5123e234800f06b9103e308866301661a7a0f1c1e5081e078a208c3810c250b5e16b82cd0085103e03087be881321541ae4405837e178440043d187aa0f342cf43cb8fae13cc0c240d585ee03521e3c83701950ed601b88608767146412f43ad8f160a6a0f0c2cf05b2010a05ec1e1017a079a1d4c3d50b950dbe091843a86c30804101804286bb0f542d1433b87aa173a17ec35506b604341a2408d889a023418842f985e60c3a16ac09f00150b06205822d07790a7e14f83d108d216b2158c1c307950a960df81f900fa079a151c149003d0a7e1ed85a0852b0be43f0428f8d121bfa144c03301d90a1e207841100850a160df810d03f109061208287050a0a0c32242878dda0a2432340fd81fa1fd414182890bd1090632486fb050e1bba11ac1850312088602e81b8843b1134228886a8217042c41f4211843614c2104c0330f721b2c258848f01dd077e01984b101de099c19d41dd806606220edc28f1041074e38f871306661a5a0cdc7f701c209cc0f987e4832f05e425680d0832b114443a418f90261e840ba82fc80cf019c40140ff829221b2035c06b0efd03f630c85e681eb1bd435d83a90e090046008802881e70d243a340b78066062a050c44f089611441df8863101502561f687b480df1014160842680c30e0c094839a80a70ac4029875a808b074c1da40138252126c010803909e6004c11a8678806b090440d402d8e3a1c8c11f8730802704a424d8021007213cc1d9849b0046025400980c30de9004e04a849b0966194c05b8095014200d424d8021007213cc01181290ce61d841d6846501560734022806100261974354806f0546120c07e80ff0d4203d43534013816e0254050849b096604a43398023004200d405581cd008a03cc0c786710cca0a8c14480130059) (q (ReplayFast.packedGroup 6 0x6fc06b808b012e1d2404041b3840a11a423381b3073a0e0c1c082d5041906ce090809d069e10141b0802f03660622108c1f10e0508360f8844d108504de0e081368417175c28d85cc82c71acc30881630da508161bf800283cb118c40e41df8fae051411a41d18ee60dba0e4c1a1037106a61f980f0834f0f14270801882c3058435c41038f02221a07ec44f0c7103ae16b843a81ab035407540b18b7e16cc13485b8815f040c07e80af0c6d02b605880ad0bd9056629982110a6d052e020883c806b00e401d8418805b00b401a8715048a1c32099c20b044a06a208fc1af0ec5045613883fe82231e441a0410f8bb617641a485d4814308c405040a7814e1822085c677021618aa059c3330c4502c632f80b30162196a082c42b052a002a081c6310c5e199a07bc68b0f8e17ba026c37d009902d605a80f70496093431540f78c4a093c39840ad815a17c2075c5390a620b1c29a40d581aa1514162853c81ab0b0c1648540816b1c7438a82510c35029e22486e0809f029c3014047808e013c31e40a78d82093436240a580321c0a04dc20d001502262dd85b70b7901be245806f0dd6183a042c1330e721b942118730807f00fc378406f8d9208fc30540558df21afc1d3870680870fec102403f8c22090c37a40298f7e079200bc2d10d95000e001854c802310fc18540038b56005c021800300320044019812101e2020c3c6857f069a11642368517099a1d9c2ca401188d211fc008800308d2016a008c019002e010c00184590ed611f4008846d0a2e00a42cb858f106215e2014c503034d004606a879b024602dc09c845908da145c27c84b7099a140c3ec85790bca026a001c00300aa010c22c8019014a00442368517099a0d342b8857f0b2a13dc2b0401188b200fc236857108fa145c281834d0b2a16bc3d985a8800711a402180a501d6116400c846b002e145c0538103099a000c2b4858d05d6146c10a814b0ab1000e22c846b0a2e147428f84f5014e121c2668319015611a40088567037a0bac3b38501088a0224042837106f20dec2b6839d0006118c42a803f027a126416d80b50ade07b440e806f059208c411186f280231164235851f09ea14742438517099a135c05584690052003c05a884f002100a622c846b0a3e13d428b84d7015611a401f81ed0e06198c1f581bd01121bc418284450b4a164440b82c70e8e09a407b8029051903ae0a680ea8207005c234808b01d711fc054c87b001d029e3b5857e814b08bc2d1409b905e0c243b3813905ce10fc2c780d50f9621d41a8826702461af41fc40118a1a136410a829101ee00441864055802e1dac021c043002e116400c846d0a2e12dc02a812108d20294041808b0f02209c41740558086005c0908019011e015404d80eb015211a415a409b88b211b428b8503099a13e404181050f6e0dd41c887d90436029c2b240558032005c04782170af1010e0888459002e00642358517099a13ac081810f008615dc2c1855909b615a41748469001e1edc04187b903be1b2c258811f0b1a09b41714043821e040c00c8459022211ac28f84f50a3a121c00b80ab08d2026c08a800f0066190417485550b1201bc16484270852101c1b380550085045622c8111003211ac28b84cd021e005c055851d090e147c27a81030136056404181c90aaa1594286828b022a16020e4c45908d6145c26680ab05d2072426d857083931164235851f09ea147424380b510aa06f4222855a82b31edc240876e813711a42b98553001e026c2be410f8206044408785770b060ba40a5c019037a11143418598821f040c087801908b20444235851f09ea005c0a582be821f040c08880170296006422c846b0a3e13d40ac81c9037a043c3fe84450d06161a0e4c2e90d0606f40e484450ad90726341845908d6147c27a81bd0a0211141b887ab021e1694079859082b3147c27a851709d615cc087857506920cd20a5c01908b211ac28e84fb0106022c0a58781104e01d20a5c78110f60e642be83e506ee15ea081c1110206006422c846b0a2e140c27c85770b2e1abc1ba87d9014e15a2081c4590222040c00c846b0a2e140c0d380330af21614174864082070564088801908b211ac28f84f50a2e13ac0a585850ad6043c081414b88b211ac28f84f50a2e13e41ba87d9039214040a5857305da043c2ba41598106006422c811108d6145c26684f9042604120a5c46b0a2e133435787b70ac90446047801682071cf42c7409b80de0b241ec842708520d9c1a5809a816b157c2a8884f102e130c3a3842901ee0a9c04dc4070ef1005e00b85aa80b701c400740178a9a005c297404386ce0b9407b8776804b00240a8401788d208b402180b500b6006422c846b0a3a13ec28b84b703de026c1bb80250206044400b8552822311a4043882f02721c9a081c03f0b51009608180250b15040e22c846b0a3a13ec1bb82df0af612242c3409b88b215f404d834d0295024e05b806703b900fe1f2803e802f005c142405b808611a40f7801908b211ac28a851f094a12fc28b84b70f1a016c417808306261acc09e84b880b706f422c81c900b6024c2c540b5845a20e202dc0b502b20742021c22d00321164235851d09f60b042d083770b3e010c295805b0205010e295846903de044402185848223044443b42c18032085a02dc05b0af1) (ReplayFast.packedGroup 6 0x5d402f82db0f9a013c053849503e2075c0c8804b013602ac07b806d00e61a6c241405f81de03b441a8300805f11941be81bf0232013409e888704221a0c22987a501a214742438517099a00040fe81f700fe026c017803b0042158401f81d500be172410582150b99017e1e184010c7615c2017c455037e07dc232878f06c20f0c017805f0026075403782410b69007e232801f01f60ee2008c21b027600442208443072a13f40ef40d9901a0362078c5a3079a15fa05cc0b9017603c2087c1970ee90436086815d02ce1b1a086c1610dc9042e23187ee820b035c0cd40b1821e1b0c2d3401981120d5439b872d003202c2062c3af0b81015e02b80c50215040e07c8003061e002617a82f105e6002400540298256062a004c009071a05dc1fe827707fd001604f81c3000a119c01487a680bf10dc02f40d98262203c0c240ad8f1602fc06c40118276086c0e584bb097a13bc00840818ebe024202bc0f10f1602b2028c0db0101012e0288057009617aa033c06701e1039e15981a6817b02f429140df87120a8a02ec38b00b902861be81b703ca04140df80a081bb071442240d1800211c2066c387008d03261e9813b072e1f6c0e5402983e200a2051c3ed0145026623c800e80d30fa4034403186c2000a00dc01b0066026200dc26d01920cf41398479006210c40da8123086a044c18a83530fd607ec06e81ed0262000c1b1801b0d7500c6018826f01920cf4066812d00150336425818480630324137826d067a00140e387c1062a07f43e2817100620872064c0d104f6205204cc0df052e039c14282d6810306540fe401b8036169a030c061042e2162030c683073201840d58150800f001c1cf405585720abc12d4007800e2162021c6bb0037127402a400785f61e4c00d80cd0132010c3d5844f088e1ca43ab86b7000e022c064400784aa0bec0038005017e041c040836b0c660a4c36a83588087028c009815b0036085c3c9800300850336009801b042e1e4c003815b01461e2c00e803b00ca0a6c13c878b0006169c35d82410286153a00dc0070026028c066822b0206119c04f860503ce07c400d83608207028c0f640cd800a096c032801d0132142a051c79f08be028c42c86f7013e0332069c603045e18aa066c09903d5028e05182270f3e034c066809f0a220622069c79f03d6028c113879f03120e643ab80990a2103363ab83988147089c115847b01460d64404810d1059028e18f845f0f3e03340f4839f064a089c051852505de1db2051c45f019a0e7c11b832504ca211c22780a30205033623c879f0f2608ac04a847b019a0244006814d0eba142417040cd873e117c113831f0732113c11b832508f6033419584d500b50336086827d0015024e01c81a309b901de15d875880d30fac007405b827a040a023c3bb077e0ae43e9400d80b61ee4144807700d200cc140838f050e024c06681dd0fba14443c086cb037208c410380e9065a207c03583b70ea612c43e183c3026e115404880030156034c43e823d07da07b42d3827f0bfe011c242800d0c89034e14380cd0fba0774118805b051206e43dc80770d9601ac04987810a2212c4019832d076e1f0c1e180e9002e11ec1f740cd8126016c3dc828900ee033428884b103ea1f9a066c05b0f720a2403b82128127111c1ce805b0f720a2403b851101d211cc143809301a609c423f409388961f7436581a1103d01a610685110296002a02dc1190d9601a4090805b019a0a2c1f48092819b04841128069024200cc066405b80d2016c0908093051700cc28880cd819a2062090c069024203a425882a908660a3423f427f8c2a0034326406980d20db43654069850e11fc143832709620a34074828705160c9c034827e851b0fb441186ca85171444049406990a601a4365428788f2016a142c171030d00461ca84e5002109f6226844f01010286050810484eb11743ce427182e20b2c365426988821dc20e4c86f039109160f5846103e1090e4158850847f02d43cc8248846f0c8c18f812e837300f401b81b8846301043be4125824a00f41ab422f82be18220d0c1a103ed08b61938822831311d41cf410181e203bc080880482eb0aec18d411582ea0452033c18900ce062a114c7d70f7e07da0d5c44d070206aa112c1b7001506ae23386050356002a10bc467042d066e0e1819a844708dc1cc421d85ae0a6a0e0c1c11075085e0e1849684231f9c13e420d84e212c2102c75b053107be14383ba8293052441d419b85f621220cbc17510b503e607c838f0d9610e40b9c03309a602da07cc83908d200cc07c81ef094e05ca07cc469071e02ac0f680f9053e1c0a0b9c469071e0fc41ea8702829705dc0ee41338066077405b8173103e0a6a07cc03305020fc411e87fb0c961234308405d845204ca024c1790092187c07c8549109a052c02e40d184e603440cb844d0335077e10d830a82b314fc2a182150a6d051e0a38158826f04643d64115871204da07cc38b022901ce07c807280bb01743fc41b3862a0d6a0d3c27504f501361e0804c812f00ec255821c809b11a4026847f012e08140d384690f76113c226887b07d6035c29082108357027c0d5409788d20134150407d83be078a026c20508d206cc04b839d088e0e0c0f881e3041a013403e80ef0f16141204bc121012e084e3c0839c812f)))) (q (q (ReplayFast.packedGroup 6 0x5600a86ff00e6010c33a4015802a189433a801500f21bfc06187950f16134c05c86ff0cea030c12281eb00fa1e340ec81c103ce1e2c05f879501da07cc0c1407d8cea1bfc04c807c817319d437f807d018602e40f5883310d207543ba40b98dfe19d403e80c30f161e5400a80790f0e02e40a487d7030502e633a807d0a4a1bfa000c8850001028e0518000816f09d40004095812a000205ac4b5000102ce3cf800081631d5400040a983d20002053c4730001025e230800081271174000409187ce000203fc3ed000101ee23b800080f300041f680950146024c03c8129002618a405e807e80f3000423c80790c5217f40b28607033e08840db81a510b901e637f85090072030c04881eb10d201ec03c887e8127000437f809507da024c04b8099818602b204bc6290c02057c30340938dfe1e54132407f8d0601fc12f4015802a01f603e826480ff08ec020814e80fb000423a86fe80e711d4000406180fa036202fc06100be0acc135407180de0d7a02dc0cf066e016a001c003061d009e10d8865058e016c01384c880cb019403a85468077024c04c803b00e601c404b85f480e71c441998694807701fc039803a8133026403f80730c39026631380710e2d024e04981d3010e0262052c269075502863ff800080bb104c02e86688097000404a804a8087010c018409f88f6000204ec17d1089026e3ad82930033006416d40998d321cd4199872a812f18841998626806f0c7c01b405188f2000201fc03f02b1013e0278050812718b405985f68113091c2b04087849a158203fc2510ac101de1e7856080eb0f5c2b0407384961582038c24f0ac101be164856080d3087c2b0406587ba1582030c3410b29017e1a2859480b7036c2ca404f85ee165201ec03d0125013622d81ce807f0e3c0a3402d84b600b42b04031816a1582017c261005d005e01f8560800f1e342c54001800216c2001c2f10b290006001811900010016259875109a5000e00180070001000e41c8003001a0002001c0010006005c002800308fa034428b85030b5616bc2d483f507ee099c01840058006000423e800500be15c42ca80d10a2e140c2d785a90f6616aa002c001009a04f40008469037e005c1ae800501160412017c23f0ac1005e027802e8003168c09d801700b6034428b80010726020c18b405b8206005e02d80170ae1016e2bf83d503b5005e02d80f9002e1584068851700021f7c2bf405b8f5a03e406885170002016c09c8393010605e422a820880b704cc09380b6802f11a4038801708fd0156043857e80a30cfc2ca404f837e013c3de404b88f20b6a021c0c3004500ee2f983330c2d00de24a825d0ac100c60b5805080371b2c3d882d3061e113417c80331076206406380288033081415587c8801f08642b0400780d21f3c00c83150062001c23e8069036e0284114800f055a0d64091801b05ee090c1a2847901c207c443d80230239003e03481b7003200c40508229062a001c0e882b7057611e40f88043001e169c03080028063001c23e8069003200dc01d8055006206cc15d847903e2010c05285a6806f016c00c40078032001c01b804b00b7016c018c44f0061016e03481b708fa0c540d9819d056e0aec1f08228809701a40db804b089e0df4114404b836e0e6c0508338800f11e4003806f0e9d001e034804b08f2041c23e806f06b20adc007800704c5012e23e835508f201ba01bc01908fa00dc1aa804b10f6071c17f80e1062a044202ac807077a0aec0d9404b803211f401b835500360ed416e80690f4a00ec02580e7057611e421d83450ea2038402a844f088e016c026873b0b8501560708069073603a4288404b88fa1e9408482fc807701a423e82b70f9e06ca01bc01900d211e401d800709661d4401b804b030e07b415b8325014217141e3843a809701a4085801908f2001c01b800303da00842d384ed008500ee0348479003206dc01b81ed023a032c0da80e9007500de03481b7037e119c0b78801083a028403b8201013a1134034818f0d6e0e7c0f083db0875006603481b7003200dc0df841d089a0e040258511013e1f8a025c069073d00de00c8069036e00dc050815080771054374403780d20064050847900e500660348019073100c603483988033113c00c804b03f1006601884790032003c0348054803309ec23c8031089e0df4034801904460aac43d843b0f0a01342d84019889a0cfc23c803b057a0b3c166806908fa008400c4031889e0df4223844d04f601a40db847d0ee6219c23c833f0062048c21d803704020d8407581e100ca00661248018806f000c03a40318ee600dc101803100eb0554058407383da000c35d85a70286152a037c287029a02a2025c0d710f60262017c04b06fa06fc20e802e80db0434069405f86fa11940df8453005e013e0258740805f2154006802e809704f408a402f88ca0df40df811908a60b9c341838f0742013409e8887005e05fc025804f05b6155404483550e361cbc32c81930639013e068851709d6017c06785510aae15743a58552809701340bf846506fa06fc09c84530f4a034428b84b708d2012c1d88013007e07c423481a90106072c21e80750afd012e026817f02f611941be81bf027a1a0c08c845308d2025c010804b10220a9405c86b0809711940df888708a607340f98361053a) (q (ReplayFast.packedGroup 5 0x141188357007a0e241be80fd01ca04fc033400580a2001400c80a10025006600080090182024c05d801d01ca03f408d805900320eec1df82b90056024c02880fd008e07ea00ec0010012046c04980bb018201640288005030e04c400c804706fa1cfa00cc093070a07ba004c00103d60016000809f00a202a4092801d0002006404f80a900120014028885f04c9006605080010012024c04f8051015208b4092801d003e00b40028327022e0064228803700a608cc02783210076038c0728883082e015c057808500ea171a00fc03f01aa019438c40198002027c0548051045a0024092802d000a011403640098002027c054832700a2049400c8009003b00340b9400980a20234187878d012611440048233003d0066000809300a2027c054808d064e045c00d81c108a61d04004841701fd005e0f58000802704c404e819f0a0e08d2002c78b015a0402000c0170002001402881b90462004c37f806b016a0cbc059825301ea16a2009c00500a2000405a832f0e0a003c20f870300fe018435d81990b52100c07a814104ae1414308817b03021b3c0b6864a801f01442d740058002005c3c68051013e21f42ce86ff00de173400280b70bba003c3784005813e1674028800110fa1bfc038806f065e01e42ef808900c603d2000c0010162024405b8005004900062d48013013e02cc00040138032004c35d8143003a01fc010815701ea153409f81af012e10b40974021803a004c12b8840803b004c0c680188027014400c8013101a1f5c0c240138fae010401c809f028a007417186ff00f2004c0f1401d80fe027200cc3cb0d76050c00c807b012e153200cc84100a2006412c86ff013e16742d782c70ff615c200cc4b300a21d4c37f809f0536010a00bc09f0003000402880b10122007401086ff07c6006400b402590821e1c0b140218162024405b8005010e21041d886f4800b12cc002818a803b0004058809100a221f437f875100f1000602885a9004a1c0c02e80690d76029c2098069006a0cbc420815702860074010854d05620004107813f0a1e05dc08f842c80d31f5c06281ad026a1d8a02ec05d0dea03d43eb8705004a1c0c030860d00fe01a403e85d280c31f5c03087d501390176012870306c601dc11c823b00ba01fc291806080ef1bc437e823105560a3c37f82930506172202ec239047601fc12b85230a0900961e2807b012e026402e870507460e9437a86bb004a08ea02ec3c500f6025c03b87ed00ba17e204cc3c500f6025c020823102a61b4c0af86ba81131ebc14940878112184203ec4030ba101e630880870de1010e038859c806f0adc22880370465) (ReplayFast.packedGroup 3 0x16a40a186c68017001c000854c800f14bc00180550006001c04f80ab0afe16bc2ce800b0ae2004416385a3002a028c16d400b800600342d1813b07a60072003c003003215fc2a685af0b16027c2ce87b709c6137c26681bf09de13a427880a50b46003402d857103f203cc3d2805e8007000c047801680070c3c028809f0006006c17c8001004600243c682f5005e026c06f800a8007003c003801f0012027c028878d07a616742b882c70e621f4400183490e6d007e2d180010012027c04a8023009600c200ec6b5010219da00cc1cd0156005a000c0a9000100260398000800b000403980010126014400480c10176))) (q (ReplayFast.packedGroup 2 0x4400581bd002e006607885710192020c0134017800e148c0008033027e043c0e48028802b00342d14011801a0042007c00d0016003c008c13b0b45003e0a183c9001e12bc26084ff02d201341bb81b103fe16ac0bc80dd0995003e27c83730b450036050800d037616ba006c1b7000e000405081510016) (q (ReplayFast.packedGroup 1 0x27c006800b037a001c000800f0b52024c0028011002a167400b80190f7201240ee80130116033200cc00307a6006200bc003013e00542ce800d07a6) (ReplayFast.packedGroup 0 0xa20024001857f0b5e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12864 : (runProg 6 (evenMask 217) (s12864,get4 s12864 0) p12864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h63 h64 h66 h69 h84 h90 h96 h98 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u67 := (R (R (R (R Z4466 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have u20 := (R (R (R (R (R Z5126 u32 32) u63 63) u84 84) u96 96) u127 127)
  have u26 := (R (R (R (R (R Z5351 u32 32) u63 63) u90 90) u96 96) u127 127)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u78 := (R (R (R (R (R Z4990 u14 14) u32 32) u63 63) u96 96) u127 127)
  have u86 := (R (R (R (R (R Z5246 u22 22) u32 32) u63 63) u96 96) u127 127)
  have u93 := (R (R (R (R (R Z5520 u29 29) u32 32) u63 63) u96 96) u127 127)
  have good : Claims4 f s12864 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u93 Z1590 93),Z2825,Z6813⟩,⟨Z436,Z1924,Z3319,(R Z7266 u98 98)⟩,⟨(R u71 Z733 71),Z2131,Z3789,(R (R (R Z7763 u28 28) u44 44) u108 108)⟩,⟨(R u86 Z1114 86),(R u121 Z2541 121),(R (R Z5617 u32 32) u96 96),(R u86 Z1114 86)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R Z1788 u3 3),Z2885,Z6869⟩,⟨(R Z540 u67 67),(R u7 Z1986 7),Z3427,Z7454⟩,⟨(R u78 Z797 78),Z2230,Z3866,(R (R Z7823 u44 44) u108 108)⟩,⟨(R u71 Z1163 71),Z2613,(R (R Z5640 u32 32) u96 96),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1821,(R u57 Z2946 57),Z6987⟩,⟨Z584,Z2036,Z3574,(R (R (R Z7608 u44 44) u98 98) u108 108)⟩,⟨(R u20 Z921 20),(R (R Z2344 u110 110) u125 125),Z4856,(R u20 Z921 20)⟩,⟨(R u121 Z1276 121),Z2664,(R (R Z5706 u63 63) u127 127),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1868 u98 98) u108 108),(R u121 Z3048 121),(R (R Z7124 u44 44) u108 108)⟩,⟨(R u93 Z644 93),Z2080,Z3708,(R (R Z7723 u44 44) u108 108)⟩,⟨(R u20 Z980 20),Z2463,(R (R (R (R Z5597 u32 32) u63 63) u96 96) u127 127),(R u20 Z980 20)⟩,⟨Z1389,Z2693,(R (R Z5868 u63 63) u127 127),Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u1 Z1663 1),(R Z2850 u63 63),(R (R Z6835 u44 44) u108 108)⟩,⟨(R u26 Z460 26),Z1937,Z3337,Z7278⟩,⟨(R u71 Z742 71),(R (R (R Z2159 u44 44) u46 46) u58 58),Z3824,(R (R Z7778 u44 44) u108 108)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R u121 Z2548 121),(R (R Z5622 u32 32) u96 96),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),Z1794,(R (R Z2904 u54 54) u64 64),Z6876⟩,⟨(R Z545 u67 67),(R u71 Z2007 71),Z3449,Z7473⟩,⟨(R u65 Z840 65),(R Z2237 u108 108),(R (R Z4826 u32 32) u96 96),Z7831⟩,⟨(R u71 Z1171 71),Z2632,(R (R (R (R Z5646 u32 32) u63 63) u96 96) u127 127),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1828,(R u121 Z2956 121),(R Z6996 u28 28)⟩,⟨(R Z595 u108 108),Z2047,Z3642,Z7630⟩,⟨Z958,Z2402,(R (R Z5434 u32 32) u96 96),Z958⟩,⟨(R u30 (R u26 Z1305 26) 30),(R u20 Z2673 20),(R (R Z5751 u63 63) u127 127),(R u30 (R u26 Z1305 26) 30)⟩⟩,⟨⟨(R u71 Z369 71),Z1879,Z3071,(R Z7147 u98 98)⟩,⟨(R u78 Z689 78),(R u57 Z2086 57),Z3733,(R (R (R Z7737 u28 28) u44 44) u108 108)⟩,⟨(R (R u20 Z992 20) u28 28),Z2489,(R (R Z5601 u32 32) u96 96),(R (R u20 Z992 20) u28 28)⟩,⟨Z1430,Z2703,Z6725,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u65 Z1703 65),Z2864,(R (R (R Z6844 u28 28) u44 44) u108 108)⟩,⟨(R (R Z490 u66 66) u90 90),(R (R Z1950 u46 46) u54 54),Z3373,(R (R Z7349 u44 44) u108 108)⟩,⟨(R u71 Z749 71),(R (R (R Z2185 u108 108) u110 110) u122 122),Z3835,(R Z7803 u98 98)⟩,⟨(R u7 Z1135 7),(R (R Z2581 u54 54) u58 58),(R (R Z5627 u32 32) u96 96),(R u7 Z1135 7)⟩⟩,⟨⟨(R u86 Z289 86),Z1805,(R u128 Z2913 128),Z6895⟩,⟨Z551,(R u71 Z2016 71),Z3517,(R Z7512 u28 28)⟩,⟨(R u65 Z849 65),Z2241,Z4838,(R (R Z7844 u44 44) u108 108)⟩,⟨Z1182,Z2649,(R (R (R (R Z5652 u32 32) u63 63) u96 96) u127 127),Z1182⟩⟩,⟨⟨(R u7 Z340 7),Z1837,(R u121 Z2963 121),(R Z7015 u98 98)⟩,⟨(R (R Z621 u5 5) u14 14),Z2067,Z3649,(R (R Z7684 u44 44) u108 108)⟩,⟨(R (R Z967 u67 67) u84 84),Z2438,(R (R Z5587 u32 32) u96 96),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1365 u28 28),Z2677,(R (R Z5813 u63 63) u127 127),(R Z1365 u28 28)⟩⟩,⟨⟨(R u1 Z392 1),Z1903,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7157⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R u121 Z2115 121),Z3759,(R (R (R (R Z7744 u28 28) u44 44) u98 98) u108 108)⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2507,(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z2718 u84 84),Z6762,(R (R (R Z1446 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z1726,(R Z2876 u127 127),(R Z6858 u98 98)⟩,⟨Z523,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3382,Z7390⟩,⟨(R (R Z782 u14 14) u32 32),Z2189,Z3860,(R Z7810 u98 98)⟩,⟨(R u7 Z1148 7),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z5633 u32 32) u96 96),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1816 u67 67),(R u128 Z2924 128),Z6911⟩,⟨Z575,(R u71 Z2022 71),Z3566,(R (R Z7584 u44 44) u108 108)⟩,⟨Z864,(R (R Z2319 u46 46) u61 61),Z4846,(R (R Z7851 u44 44) u108 108)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2660,Z5685,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨(R u71 Z361 71),Z1863,(R u57 Z3022 57),(R (R Z7031 u44 44) u108 108)⟩,⟨(R u78 Z632 78),Z2075,Z3674,(R (R Z7701 u44 44) u108 108)⟩,⟨(R u20 Z973 20),(R Z2451 u127 127),(R (R Z5591 u32 32) u96 96),(R u20 Z973 20)⟩,⟨Z1375,Z2683,(R (R Z5837 u63 63) u127 127),Z1375⟩⟩,⟨⟨(R u65 Z421 65),(R Z1920 u69 69),(R u128 (R u126 Z3301 126) 128),Z7200⟩,⟨(R u7 Z716 7),(R u121 Z2123 121),Z3776,(R Z7753 u28 28)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R u57 Z2524 57),(R (R Z5611 u32 32) u96 96),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z2744 u54 54) u61 61),Z6791,(R (R (R u93 Z1496 93) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u93 Z1591 93),Z2826,(R (R Z6814 u44 44) u108 108)⟩,⟨Z440,Z1925,Z3326,(R Z7267 u98 98)⟩,⟨(R u71 Z736 71),Z2136,Z3803,(R (R (R Z7764 u28 28) u44 44) u108 108)⟩,⟨(R (R u86 Z1123 86) u94 94),(R u121 Z2542 121),(R (R Z5618 u32 32) u96 96),(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R Z1791 u3 3),Z2888,Z6872⟩,⟨(R Z541 u67 67),(R u7 Z1987 7),Z3430,(R (R (R Z7464 u44 44) u98 98) u108 108)⟩,⟨(R u78 Z799 78),Z2232,Z3868,(R (R Z7828 u44 44) u108 108)⟩,⟨(R u71 Z1165 71),Z2619,(R (R (R (R Z5642 u32 32) u63 63) u96 96) u127 127),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1822,(R u57 Z2947 57),(R (R Z6988 u44 44) u108 108)⟩,⟨Z586,Z2041,Z3613,Z7615⟩,⟨(R u20 Z926 20),(R (R Z2345 u110 110) u125 125),Z4862,(R u20 Z926 20)⟩,⟨(R u121 Z1277 121),Z2665,(R (R Z5707 u63 63) u127 127),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1869 u108 108),(R u121 Z3058 121),(R (R (R Z7133 u28 28) u44 44) u108 108)⟩,⟨(R u78 Z679 78),Z2081,Z3712,(R (R Z7727 u44 44) u108 108)⟩,⟨(R u20 Z982 20),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5598 u32 32) u96 96),(R u20 Z982 20)⟩,⟨Z1390,Z2694,(R (R Z5871 u63 63) u127 127),Z1390⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u65 Z1698 65),Z2857,(R (R Z6840 u28 28) u98 98)⟩,⟨(R u78 Z467 78),(R (R Z1945 u46 46) u54 54),Z3352,(R (R Z7283 u44 44) u108 108)⟩,⟨(R u71 Z745 71),(R (R Z2161 u46 46) u58 58),Z3829,(R (R Z7793 u44 44) u108 108)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R u121 Z2550 121),(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1796,(R u128 Z2909 128),(R (R Z6879 u44 44) u108 108)⟩,⟨Z546,(R u71 Z2010 71),Z3469,(R (R Z7479 u44 44) u108 108)⟩,⟨(R u65 Z843 65),(R Z2238 u108 108),(R (R Z4832 u32 32) u96 96),Z7835⟩,⟨(R u71 Z1172 71),Z2635,(R (R (R (R Z5649 u32 32) u63 63) u96 96) u127 127),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z337 7),Z1830,(R u121 Z2957 121),(R (R (R Z6997 u28 28) u44 44) u108 108)⟩,⟨(R Z597 u108 108),Z2058,Z3644,Z7631⟩,⟨Z961,Z2408,(R (R Z5441 u32 32) u96 96),Z961⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2674,(R (R Z5778 u63 63) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1893 u5 5),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7148 u44 44) u98 98) u108 108)⟩,⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R u57 Z2089 57),Z3735,(R (R Z7741 u28 28) u98 98)⟩,⟨Z1023,(R u128 Z2490 128),(R (R Z5602 u32 32) u96 96),Z1023⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z2704,Z6726,(R (R (R Z1441 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u65 Z1704 65),(R Z2872 u127 127),(R Z6846 u28 28)⟩,⟨Z503,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3375,(R (R (R Z7358 u28 28) u44 44) u108 108)⟩,⟨(R u71 Z751 71),(R (R (R Z2186 u98 98) u108 108) u122 122),Z3854,(R Z7806 u98 98)⟩,⟨(R u7 Z1137 7),(R (R Z2582 u54 54) u58 58),(R (R Z5629 u32 32) u96 96),(R u7 Z1137 7)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R Z1813 u67 67),(R u128 Z2921 128),Z6896⟩,⟨Z557,(R u71 Z2018 71),Z3524,(R (R (R Z7527 u28 28) u44 44) u108 108)⟩,⟨(R u65 Z851 65),Z2310,Z4839,(R (R Z7845 u44 44) u108 108)⟩,⟨(R (R Z1206 u22 22) u32 32),Z2652,Z5661,(R (R Z1206 u22 22) u32 32)⟩⟩,⟨⟨(R u7 Z341 7),Z1850,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7018 u44 44) u108 108)⟩,⟨(R u93 (R u78 Z628 78) 93),Z2068,Z3651,(R (R (R Z7693 u28 28) u44 44) u108 108)⟩,⟨(R (R Z968 u67 67) u84 84),Z2440,(R (R Z5588 u32 32) u96 96),(R (R Z968 u67 67) u84 84)⟩,⟨Z1369,(R u20 Z2679 20),(R (R Z5815 u63 63) u127 127),Z1369⟩⟩,⟨⟨(R u1 Z398 1),Z1905,(R u128 Z3102 128),Z7158⟩,⟨(R u7 Z710 7),(R u121 Z2117 121),Z3760,(R Z7749 u28 28)⟩,⟨(R u86 Z1053 86),(R u57 Z2509 57),(R (R Z5608 u32 32) u96 96),(R u86 Z1053 86)⟩,⟨(R u93 Z1487 93),Z2719,(R Z6771 u98 98),(R u93 Z1487 93)⟩⟩⟩,⟨⟨⟨Z185,Z1729,(R Z2877 u127 127),(R (R (R Z6859 u44 44) u98 98) u108 108)⟩,⟨Z526,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3385,(R (R Z7392 u44 44) u108 108)⟩,⟨(R u78 Z785 78),Z2207,Z3861,(R (R (R Z7812 u44 44) u98 98) u108 108)⟩,⟨(R u7 Z1149 7),(R (R Z2608 u118 118) u122 122),(R (R Z5635 u32 32) u96 96),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1817 u67 67),(R Z2927 u118 118),Z6912⟩,⟨Z578,(R u71 Z2023 71),Z3568,(R (R (R Z7593 u28 28) u44 44) u108 108)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z2320 u46 46) u61 61),Z4849,Z7852⟩,⟨Z1235,Z2661,(R (R Z5686 u63 63) u127 127),Z1235⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1865 u98 98) u108 108),(R u57 Z3033 57),Z7051⟩,⟨(R u93 (R u78 Z635 78) 93),Z2077,Z3675,(R (R (R Z7708 u44 44) u98 98) u108 108)⟩,⟨(R u20 Z974 20),(R Z2452 u127 127),(R (R Z5593 u32 32) u96 96),(R u20 Z974 20)⟩,⟨Z1378,(R u20 Z2684 20),(R (R Z5852 u63 63) u127 127),Z1378⟩⟩,⟨⟨(R u65 Z422 65),(R Z1921 u69 69),(R u128 (R u126 Z3302 126) 128),(R (R Z7244 u44 44) u108 108)⟩,⟨(R u7 Z720 7),(R u121 Z2125 121),Z3780,(R Z7754 u28 28)⟩,⟨(R u86 Z1103 86),(R u57 Z2525 57),(R (R Z5612 u32 32) u96 96),(R u86 Z1103 86)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z2766 u118 118) u125 125),(R Z6796 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1604 u96 96) u127 127),Z2828,(R Z6829 u28 28)⟩,⟨(R u26 Z450 26),Z1928,Z3327,(R (R (R Z7268 u44 44) u98 98) u108 108)⟩,⟨(R u71 Z739 71),Z2145,Z3806,(R (R (R Z7765 u28 28) u44 44) u108 108)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R u121 Z2544 121),(R (R Z5619 u32 32) u96 96),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩⟩,⟨⟨(R (R Z192 u67 67) u84 84),Z1792,Z2897,(R (R Z6874 u44 44) u108 108)⟩,⟨(R Z543 u67 67),(R u7 Z1996 7),Z3437,(R (R Z7470 u44 44) u108 108)⟩,⟨(R Z809 u96 96),Z2233,Z3875,(R (R Z7829 u44 44) u108 108)⟩,⟨(R u71 Z1167 71),Z2620,(R (R Z5644 u32 32) u96 96),(R u71 Z1167 71)⟩⟩,⟨⟨Z334,Z1824,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6993 u28 28) u98 98)⟩,⟨Z589,Z2042,Z3632,(R (R Z7623 u44 44) u108 108)⟩,⟨Z954,(R (R Z2346 u110 110) u125 125),Z4886,Z954⟩,⟨(R u121 (R u93 Z1279 93) 121),Z2666,Z5717,(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1870 u98 98) u108 108),(R u121 Z3059 121),(R Z7145 u98 98)⟩,⟨(R u78 Z680 78),Z2082,Z3713,(R (R Z7728 u44 44) u108 108)⟩,⟨(R u20 Z983 20),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5599 u32 32) u96 96),(R u20 Z983 20)⟩,⟨Z1391,Z2695,(R (R Z5872 u63 63) u127 127),Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u65 Z1700 65),Z2858,(R Z6841 u28 28)⟩,⟨(R u78 Z473 78),(R (R Z1948 u46 46) u54 54),Z3353,(R (R Z7288 u44 44) u108 108)⟩,⟨(R u71 Z746 71),(R (R (R Z2162 u44 44) u46 46) u58 58),Z3830,(R (R (R Z7799 u44 44) u98 98) u108 108)⟩,⟨Z1129,(R u121 Z2551 121),(R (R Z5625 u32 32) u96 96),Z1129⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1797,Z2911,Z6881⟩,⟨Z547,(R u71 Z2012 71),Z3470,(R (R Z7485 u44 44) u108 108)⟩,⟨(R u65 Z845 65),(R Z2239 u108 108),(R (R Z4835 u32 32) u96 96),(R (R Z7837 u44 44) u108 108)⟩,⟨(R u71 Z1174 71),Z2643,(R (R Z5650 u32 32) u96 96),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z338 7),Z1831,(R u121 Z2961 121),(R Z7000 u28 28)⟩,⟨(R Z598 u108 108),Z2059,Z3645,(R (R Z7639 u44 44) u108 108)⟩,⟨(R (R Z964 u67 67) u84 84),Z2428,(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127),(R (R Z964 u67 67) u84 84)⟩,⟨Z1341,(R u20 Z2675 20),(R (R Z5787 u63 63) u127 127),Z1341⟩⟩,⟨⟨Z387,Z1899,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7151 u98 98)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R u57 Z2095 57),Z3737,(R (R Z7742 u28 28) u98 98)⟩,⟨(R (R Z1046 u5 5) u22 22),(R u128 Z2500 128),(R (R Z5603 u32 32) u96 96),(R (R Z1046 u5 5) u22 22)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z2706,Z6746,(R (R (R Z1442 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z1723,(R Z2873 u127 127),(R Z6847 u28 28)⟩,⟨(R Z514 u3 3),(R (R Z1973 u98 98) u118 118),Z3376,(R Z7372 u98 98)⟩,⟨Z758,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3858,(R (R (R Z7808 u44 44) u98 98) u108 108)⟩,⟨(R u7 Z1139 7),(R (R Z2585 u54 54) u58 58),(R (R (R (R Z5631 u32 32) u63 63) u96 96) u127 127),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1814 u67 67),(R u128 Z2922 128),(R (R Z6897 u44 44) u108 108)⟩,⟨(R (R Z570 u28 28) u44 44),(R u71 Z2019 71),Z3550,(R (R Z7562 u44 44) u108 108)⟩,⟨(R u65 Z853 65),(R (R Z2316 u46 46) u61 61),Z4842,Z7846⟩,⟨(R u86 Z1212 86),Z2655,(R (R Z5662 u63 63) u127 127),(R u86 Z1212 86)⟩⟩,⟨⟨(R u7 Z342 7),Z1851,(R u57 Z3020 57),Z7021⟩,⟨(R u78 Z629 78),Z2071,Z3670,(R Z7695 u28 28)⟩,⟨(R Z969 u67 67),(R Z2448 u127 127),(R (R Z5589 u32 32) u96 96),(R Z969 u67 67)⟩,⟨Z1372,(R u20 Z2681 20),(R (R Z5816 u63 63) u127 127),Z1372⟩⟩,⟨⟨(R u65 Z415 65),Z1911,(R u128 Z3115 128),(R (R Z7163 u44 44) u108 108)⟩,⟨(R u7 Z713 7),(R u121 Z2119 121),Z3762,(R (R (R Z7750 u28 28) u44 44) u108 108)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R u57 Z2512 57),(R (R Z5609 u32 32) u96 96),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u93 Z1490 93),(R (R Z2740 u54 54) u61 61),Z6774,(R u93 Z1490 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z1735,Z2878,(R Z6860 u98 98)⟩,⟨Z529,Z1977,Z3386,(R (R Z7440 u44 44) u108 108)⟩,⟨(R u78 Z788 78),(R Z2210 u44 44),Z3862,(R (R (R Z7813 u44 44) u98 98) u108 108)⟩,⟨(R u71 Z1158 71),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R (R Z5637 u32 32) u63 63) u96 96) u127 127),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1818,(R u57 Z2941 57),(R Z6936 u28 28)⟩,⟨Z580,Z2024,Z3569,(R Z7595 u28 28)⟩,⟨(R u86 Z897 86),Z2336,Z4852,(R u86 Z897 86)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2662,(R (R Z5692 u63 63) u127 127),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1866 u98 98) u108 108),(R u121 Z3046 121),Z7075⟩,⟨(R u93 Z637 93),Z2078,Z3677,(R (R Z7714 u44 44) u108 108)⟩,⟨(R u20 Z976 20),(R Z2453 u127 127),(R (R Z5594 u32 32) u96 96),(R u20 Z976 20)⟩,⟨Z1381,(R u20 Z2685 20),(R (R Z5861 u63 63) u127 127),Z1381⟩⟩,⟨⟨(R u65 Z424 65),(R Z1922 u69 69),(R u128 (R u126 Z3304 126) 128),Z7247⟩,⟨(R u7 Z722 7),(R u121 Z2126 121),Z3782,(R (R (R Z7755 u28 28) u44 44) u108 108)⟩,⟨(R u86 Z1105 86),(R u121 Z2535 121),(R (R Z5614 u32 32) u96 96),(R u86 Z1105 86)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z2767 u118 118) u125 125),Z6801,(R (R (R u93 Z1498 93) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1659,Z2829,Z6834⟩,⟨(R u26 Z456 26),Z1931,Z3335,(R (R Z7274 u44 44) u108 108)⟩,⟨(R u71 Z740 71),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3823,(R Z7768 u28 28)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R u121 Z2547 121),(R (R Z5620 u32 32) u96 96),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩⟩,⟨⟨Z247,Z1793,(R (R Z2899 u54 54) u64 64),Z6875⟩,⟨(R Z544 u67 67),(R u7 Z1997 7),Z3446,Z7471⟩,⟨(R u1 Z823 1),(R Z2236 u108 108),Z3881,Z7830⟩,⟨(R u71 Z1169 71),Z2623,(R (R Z5645 u32 32) u96 96),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z335 7),Z1825,(R u121 Z2955 121),(R Z6995 u28 28)⟩,⟨(R Z594 u108 108),Z2044,Z3633,(R (R Z7628 u44 44) u108 108)⟩,⟨Z956,Z2401,Z4891,Z956⟩,⟨(R u121 (R u93 Z1280 93) 121),Z2667,Z5740,(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1871,(R u121 Z3060 121),(R Z7146 u98 98)⟩,⟨(R u78 Z683 78),Z2083,Z3722,(R (R Z7729 u44 44) u108 108)⟩,⟨(R u20 Z989 20),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5600 u32 32) u96 96),(R u20 Z989 20)⟩,⟨Z1393,Z2700,(R Z6723 u98 98),Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u65 Z1701 65),Z2863,(R Z6843 u28 28)⟩,⟨(R u78 Z479 78),(R (R Z1949 u46 46) u54 54),Z3372,(R (R Z7289 u44 44) u108 108)⟩,⟨(R u71 Z748 71),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z3833,(R Z7802 u98 98)⟩,⟨(R u7 Z1132 7),Z2560,(R (R Z5626 u32 32) u96 96),(R u7 Z1132 7)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z1799,(R u128 Z2912 128),(R Z6893 u98 98)⟩,⟨Z548,(R u71 Z2013 71),Z3509,(R Z7491 u28 28)⟩,⟨(R u65 Z847 65),(R Z2240 u108 108),(R (R (R (R Z4837 u32 32) u63 63) u96 96) u127 127),(R (R Z7843 u44 44) u108 108)⟩,⟨(R u71 Z1175 71),Z2646,(R (R (R (R Z5651 u32 32) u63 63) u96 96) u127 127),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1834,(R u121 Z2962 121),(R (R (R Z7012 u44 44) u98 98) u108 108)⟩,⟨Z599,Z2062,Z3647,(R (R (R Z7648 u28 28) u44 44) u108 108)⟩,⟨(R (R Z966 u67 67) u84 84),Z2432,Z5462,(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1363 u28 28),(R u20 Z2676 20),(R (R Z5806 u63 63) u127 127),(R Z1363 u28 28)⟩⟩,⟨⟨(R u1 Z389 1),Z1902,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7154 u44 44) u108 108)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R u121 Z2112 121),Z3756,(R (R Z7743 u28 28) u98 98)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R Z2502 u108 108) u110 110),(R (R Z5605 u32 32) u96 96),(R (R (R Z1047 u5 5) u22 22) u29 29)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z2717 u84 84),(R (R Z6760 u44 44) u108 108),(R (R Z1445 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z1724,(R Z2875 u127 127),(R Z6857 u98 98)⟩,⟨Z522,(R (R Z1974 u110 110) u118 118),Z3378,(R Z7375 u98 98)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z3859,(R Z7809 u98 98)⟩,⟨(R u7 Z1145 7),(R (R Z2586 u54 54) u58 58),(R (R Z5632 u32 32) u96 96),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1815 u67 67),Z2923,(R Z6909 u98 98)⟩,⟨Z574,(R u71 Z2021 71),Z3564,(R Z7578 u28 28)⟩,⟨Z859,(R (R Z2318 u46 46) u61 61),Z4843,(R (R Z7849 u44 44) u108 108)⟩,⟨(R u86 Z1224 86),Z2659,(R (R Z5679 u63 63) u127 127),(R u86 Z1224 86)⟩⟩,⟨⟨(R u7 Z344 7),Z1854,(R u57 Z3021 57),(R (R Z7027 u44 44) u108 108)⟩,⟨(R u93 (R u78 Z631 78) 93),Z2072,Z3672,(R Z7696 u28 28)⟩,⟨(R u20 Z971 20),(R Z2450 u127 127),(R (R Z5590 u32 32) u96 96),(R u20 Z971 20)⟩,⟨Z1373,(R u20 Z2682 20),(R (R Z5836 u63 63) u127 127),Z1373⟩⟩,⟨⟨(R u65 Z418 65),(R Z1919 u69 69),(R (R Z3121 u108 108) u122 122),(R (R Z7168 u44 44) u108 108)⟩,⟨(R u7 Z714 7),(R u121 Z2121 121),Z3763,(R Z7752 u28 28)⟩,⟨(R u86 Z1056 86),(R u57 Z2518 57),(R (R Z5610 u32 32) u96 96),(R u86 Z1056 86)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z2741 u54 54) u61 61),Z6777,(R (R (R u93 Z1495 93) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1773,Z2884,(R (R Z6865 u44 44) u108 108)⟩,⟨Z535,(R u7 Z1984 7),Z3422,(R (R (R Z7449 u28 28) u44 44) u108 108)⟩,⟨(R u78 Z795 78),Z2226,Z3863,(R Z7815 u98 98)⟩,⟨(R u71 Z1161 71),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z5638 u32 32) u96 96),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1819,(R u57 Z2945 57),Z6945⟩,⟨Z583,Z2030,Z3572,(R Z7596 u28 28)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z2342 u110 110) u125 125),Z4853,(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z2663,Z5703,(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1867 u98 98),(R u121 Z3047 121),Z7080⟩,⟨(R u93 Z641 93),Z2079,Z3707,(R (R Z7719 u44 44) u108 108)⟩,⟨(R u20 Z977 20),Z2454,(R (R Z5595 u32 32) u96 96),(R u20 Z977 20)⟩,⟨Z1384,(R u20 Z2686 20),(R (R Z5867 u63 63) u127 127),Z1384⟩⟩,⟨⟨(R u65 Z431 65),(R Z1923 u69 69),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R (R (R Z7253 u28 28) u44 44) u108 108)⟩,⟨(R u7 Z723 7),(R u121 Z2128 121),Z3786,(R (R (R Z7759 u28 28) u44 44) u108 108)⟩,⟨(R u86 Z1108 86),(R u121 Z2538 121),(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127),(R u86 Z1108 86)⟩,⟨Z1553,(R (R Z2770 u118 118) u125 125),(R Z6808 u28 28),Z1553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12864 ok12864)
