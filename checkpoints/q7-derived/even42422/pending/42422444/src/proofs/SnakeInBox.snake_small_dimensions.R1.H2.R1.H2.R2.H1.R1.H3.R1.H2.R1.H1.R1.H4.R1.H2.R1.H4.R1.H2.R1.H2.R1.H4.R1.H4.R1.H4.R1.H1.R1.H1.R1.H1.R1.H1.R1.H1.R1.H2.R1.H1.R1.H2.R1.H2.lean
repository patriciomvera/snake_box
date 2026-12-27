import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s10878 : Store4 := (node (node (node (node (node (lf 1204357) (lf 6375989319) (lf 112161729380396) (lf 1204357)) (node (lf 10805813403) (lf 1144037465621381278) (lf 6051252709085342334988) (lf 10805813403)) (node (lf 1417261) (lf 140203773452463) (lf 1044936279626416164) (lf 1417261)) (node (lf 140200686117039) (lf 3440961) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 112711552868493) (lf 1008921229322190992) (lf 123159932829786) (lf 112711552868493)) (node (lf 14966579351) (lf 15369789603) (lf 6494001592850987663380) (lf 14966579351)) (node (lf 7449468967) (lf 958565) (lf 8781560015069509140550) (lf 7449468967)) (node (lf 13356277955) (lf 3490139) (lf 13356277955) (lf 13356277955))) (node (node (lf 14027202705) (lf 16711950553) (lf 119859653066816) (lf 14027202705)) (node (lf 11476983971) (lf 128108608413863) (lf 765702106673135652) (lf 11476983971)) (node (lf 106114751766673) (lf 1007707) (lf 106114751766673) (lf 106114751766673)) (node (lf 126457663250626) (lf 3408249) (lf 126457663250626) (lf 126457663250626))) (node (node (lf 1237138) (lf 1843357) (lf 6051198665889813790732) (lf 1237138)) (node (lf 15436406946) (lf 130857656139946) (lf 828753601639006240) (lf 15436406946)) (node (lf 16644571321) (lf 3178765) (lf 16644571321) (lf 16644571321)) (node (lf 58829979623499) (lf 119857237147676) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 1597587) (lf 14966989007) (lf 116560715481146) (lf 1597587)) (node (lf 10537312397) (lf 193520556818464) (lf 720658413683736596) (lf 10537312397)) (node (lf 26941055082509) (lf 1144045712428351662) (lf 8560081975002093977638) (lf 26941055082509)) (node (lf 1144019871287591070) (lf 3227975) (lf 1144019871287591070) (lf 1144019871287591070))) (node (node (lf 148439304618014) (lf 14295916739) (lf 1835104) (lf 148439304618014)) (node (lf 6509830173) (lf 107598678076773038304280644) (lf 8191102047635353419796) (lf 6509830173)) (node (lf 12819243183) (lf 17114783975) (lf 12819243183) (lf 12819243183)) (node (lf 15235342531) (lf 3408225) (lf 15235342531) (lf 15235342531))) (node (node (lf 10403111059) (lf 12765696389844702937114) (lf 123159530176596) (lf 10403111059)) (node (lf 15235113123) (lf 1908841) (lf 118758397100070) (lf 15235113123)) (node (lf 105564995944592) (lf 2089087) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564335815) (lf 3506553) (lf 14564335815) (lf 14564335815))) (node (node (lf 1269787) (lf 1826911) (lf 7231790286609372577804) (lf 1269787)) (node (lf 401447) (lf 7315742797) (lf 936849888300892192) (lf 401447)) (node (lf 104466155454634) (lf 3293455) (lf 104466155454634) (lf 104466155454634)) (node (lf 129207314800843) (lf 139648446742556) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 13221601413) (lf 16040714443) (lf 112163071557696) (lf 13221601413)) (node (lf 6375858207) (lf 123710025179297) (lf 6051225691885624573972) (lf 6375858207)) (node (lf 97318390292621) (lf 13651140117477859147826) (lf 8560289140584953397286) (lf 97318390292621)) (node (lf 106115691389089) (lf 3391829) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 1433759) (lf 1531287650685304852) (lf 139653412798566) (lf 1433759)) (node (lf 123708011454621) (lf 127558718603460) (lf 972881983049285652) (lf 123708011454621)) (node (lf 16040452267) (lf 25233924212) (lf 16040452267) (lf 16040452267)) (node (lf 55531042086981) (lf 3391845) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 7748434236364146507923) (lf 122610245066907) (lf 128658162139236) (lf 7748434236364146507923)) (node (lf 125905692565637) (lf 15638257893) (lf 114361558548560) (lf 125905692565637)) (node (lf 102266595197074) (lf 140204310388927) (lf 102266595197074) (lf 102266595197074)) (node (lf 15638143173) (lf 3391869) (lf 15638143173) (lf 15638143173))) (node (node (lf 120409073885339) (lf 8523620447) (lf 8559955859918876213260) (lf 120409073885339)) (node (lf 860209) (lf 1957999) (lf 6494001601647080685604) (lf 860209)) (node (lf 1564735) (lf 3457325) (lf 1564735) (lf 1564735)) (node (lf 59928820162629) (lf 8265123215508996046876) (lf 59928820162629) (lf 59928820162629)))) (node (node (node (lf 1155085) (lf 1712209) (lf 119860995244116) (lf 1155085)) (node (lf 10671579287) (lf 1013431976446263456) (lf 6125039689778361270292) (lf 10671579287)) (node (lf 96768634470540) (lf 1859763) (lf 1044943977549987910) (lf 96768634470540)) (node (lf 106115624272032) (lf 3359063) (lf 106115624272032) (lf 106115624272032))) (node (node (lf 10805715085) (lf 14295802005) (lf 8043699252721969889338) (lf 10805715085)) (node (lf 11208532131) (lf 61029942616103) (lf 747685509140365344) (lf 11208532131)) (node (lf 1450033) (lf 136905708339384) (lf 1450033) (lf 1450033)) (node (lf 14295801989) (lf 3482023) (lf 14295801989) (lf 14295801989))) (node (node (lf 116558702747794) (lf 1794253) (lf 101165808181280) (lf 116558702747794)) (node (lf 125355869642884) (lf 1925227) (lf 127557845565544) (lf 125355869642884)) (node (lf 16644571321) (lf 140204243140798) (lf 16644571321) (lf 16644571321)) (node (lf 127557845958852) (lf 3359103) (lf 127557845958852) (lf 127557845958852))) (node (node (lf 18143888236565) (lf 140202699612367) (lf 792716007184924684) (lf 18143888236565)) (node (lf 129205167038635) (lf 131407411994799) (lf 828759099465662500) (lf 129205167038635)) (node (lf 8523341883) (lf 3440955) (lf 8523341883) (lf 8523341883)) (node (lf 5436465223) (lf 112161729380396) (lf 5436465223) (lf 5436465223))))) (node (node (node (node (lf 1335429) (lf 7449731143) (lf 125355869110316) (lf 1335429)) (node (lf 10537361549) (lf 1144036915530023070) (lf 6125039685380314759180) (lf 10537361549)) (node (lf 26941055131685) (lf 1144045712696983758) (lf 999917875538673700) (lf 26941055131685)) (node (lf 140200686117023) (lf 3522881) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 112711552835717) (lf 696403) (lf 126458467762266) (lf 112711552835717)) (node (lf 14966841503) (lf 15772475619) (lf 828753600833699860) (lf 14966841503)) (node (lf 7449600047) (lf 958549) (lf 8560289158177139441734) (lf 7449600047)) (node (lf 13624713411) (lf 3539291) (lf 13624713411) (lf 13624713411))) (node (node (lf 10134659219) (lf 136354476007636) (lf 139650862661696) (lf 10134659219)) (node (lf 12013854883) (lf 9076870068535266394310) (lf 792723704437407780) (lf 12013854883)) (node (lf 105564995961004) (lf 1007675) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027382981) (lf 3424633) (lf 14027382981) (lf 14027382981))) (node (node (lf 1294487) (lf 1745101) (lf 6124985642184786214924) (lf 1294487)) (node (lf 15436464295) (lf 130857655943338) (lf 7010510433512864399392) (lf 15436464295)) (node (lf 11585104751532957909018) (lf 3195149) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 129206375243971) (lf 123155772080156) (lf 129206375243971) (lf 129206375243971)))) (node (node (node (lf 1597603) (lf 16040730831) (lf 119859250413626) (lf 1597603)) (node (lf 720662262378037388) (lf 193520556703776) (lf 101165137297428) (lf 720662262378037388)) (node (lf 11068532857727317475340) (lf 1007715) (lf 1044936279760633894) (lf 11068532857727317475340)) (node (lf 175926223028272) (lf 3178833) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 1302673) (lf 14295916691) (lf 139653010145376) (lf 1302673)) (node (lf 6510092321) (lf 107598678076773038304280612) (lf 8560036929110215540756) (lf 6510092321)) (node (lf 16040468655) (lf 2039929) (lf 16040468655) (lf 16040468655)) (node (lf 14161633475) (lf 3440993) (lf 14161633475) (lf 14161633475))) (node (node (lf 12013723795) (lf 12765696388194831515674) (lf 126458467762266) (lf 12013723795)) (node (lf 1351717) (lf 7047274597) (lf 792727002972291114) (lf 1351717)) (node (lf 483379) (lf 1720444884832075870) (lf 483379) (lf 483379)) (node (lf 15638077639) (lf 3539321) (lf 15638077639) (lf 15638077639))) (node (node (lf 50031738724379) (lf 6510338139) (lf 7305577262904345001996) (lf 50031738724379)) (node (lf 860199) (lf 7315693645) (lf 118759605141536) (lf 860199)) (node (lf 104466155454618) (lf 3522841) (lf 104466155454618) (lf 104466155454618)) (node (lf 129207314768067) (lf 8043618171436002656284) (lf 129207314768067) (lf 129207314768067)))) (node (node (node (lf 11074183301) (lf 14966972615) (lf 126456722931776) (lf 11074183301)) (node (lf 10805829783) (lf 123710025113761) (lf 6125012668180596998164) (lf 10805829783)) (node (lf 97318390243469) (lf 2023651) (lf 8781650069469870669862) (lf 97318390243469)) (node (lf 106115691323553) (lf 3424597) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 1695903) (lf 14295916741) (lf 1917034) (lf 1695903)) (node (lf 1008894837821505680) (lf 127558718603428) (lf 972891878654083092) (lf 1008894837821505680)) (node (lf 12819226791) (lf 136905775456441) (lf 12819226791) (lf 12819226791)) (node (lf 1459221259950268482) (lf 3506533) (lf 1459221259950268482) (lf 1459221259950268482))) (node (node (lf 1220629) (lf 122610245001371) (lf 136354743648356) (lf 1220629)) (node (lf 94569074278532) (lf 16712016103) (lf 14497022102) (lf 94569074278532)) (node (lf 170428463464486) (lf 140203773386943) (lf 170428463464486) (lf 170428463464486)) (node (lf 15638143185) (lf 3416479) (lf 15638143185) (lf 15638143185))) (node (node (lf 120409073868947) (lf 8523604059) (lf 8781316788803793485836) (lf 120409073868947)) (node (lf 1333122667527847972) (lf 69826438324327) (lf 828753601907441700) (lf 1333122667527847972)) (node (lf 4362592315) (lf 3522861) (lf 4362592315) (lf 4362592315)) (node (lf 112713566560397) (lf 9371927859933582409756) (lf 112713566560397) (lf 112713566560397)))) (node (node (node (lf 42334217805837) (lf 184723389923404) (lf 126458065109076) (lf 42334217805837)) (node (lf 12819095707) (lf 6913040483) (lf 972865490374623252) (lf 12819095707)) (node (lf 95119165653132) (lf 1728691) (lf 1044957171689521246) (lf 95119165653132)) (node (lf 106115624206496) (lf 3424599) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 11879456909) (lf 972894631594852500) (lf 8043735281518988918842) (lf 11879456909)) (node (lf 11476967587) (lf 57731273252903) (lf 101165808402464) (lf 11476967587)) (node (lf 4362477615) (lf 136905708208312) (lf 4362477615) (lf 4362477615)) (node (lf 125907840311429) (lf 3391859) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 116558232961156) (lf 1794205) (lf 101166881923120) (lf 116558232961156)) (node (lf 843815) (lf 59930565173323) (lf 6051252716781923729434) (lf 843815)) (node (lf 16644571321) (lf 140203706269886) (lf 16644571321) (lf 16644571321)) (node (lf 127557846040774) (lf 3383707) (lf 127557846040774) (lf 127557846040774))) (node (node (lf 18143888236557) (lf 1144037465621479630) (lf 6051225687487578062860) (lf 18143888236557)) (node (lf 129205167022243) (lf 140203773485263) (lf 972874287541518372) (lf 129205167022243)) (node (lf 106115691405487) (lf 3506491) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449747535) (lf 116559775957036) (lf 7449747535) (lf 7449747535))))) (node (node (node (node (lf 1597573) (lf 7449862223) (lf 105565599039546) (lf 1597573)) (node (lf 10805813397) (lf 53332689952801) (lf 972865489837752332) (lf 10805813397)) (node (lf 26941055131661) (lf 1144045712696983726) (lf 828759099599880230) (lf 26941055131661)) (node (lf 140200551866527) (lf 3547567) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 918820095555379332) (lf 6107603027) (lf 1785946) (lf 918820095555379332)) (node (lf 1318945) (lf 15772442819) (lf 7010510426915794632724) (lf 1318945)) (node (lf 11879702699) (lf 17114800375) (lf 8781650087062056714310) (lf 11879702699)) (node (lf 13624729795) (lf 3318163) (lf 13624729795) (lf 13624729795))) (node (node (lf 12013707411) (lf 12765696389844703002698) (lf 125358016593996) (lf 12013707411)) (node (lf 15235080355) (lf 9076870068535266394278) (lf 882795696984981540) (lf 15235080355)) (node (lf 97318457409680) (lf 1007725) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564253893) (lf 3449251) (lf 14564253893) (lf 14564253893))) (node (node (lf 270357) (lf 1745053) (lf 6493920523659648335884) (lf 270357)) (node (lf 126455515504802) (lf 129207784521898) (lf 882806692772347936) (lf 126455515504802)) (node (lf 105015911276699) (lf 3162383) (lf 105015911276699) (lf 105015911276699)) (node (lf 129207314784459) (lf 126454307012636) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 106663500726404) (lf 13893198023) (lf 1523770) (lf 106663500726404)) (node (lf 1302559) (lf 15101321425) (lf 936831195797913620) (lf 1302559)) (node (lf 11068532859376786243596) (lf 1007699) (lf 8191246172719034187814) (lf 11068532859376786243596)) (node (lf 175926223028256) (lf 3211601) (lf 175926223028256) (lf 175926223028256))) (node (node (lf 1433745) (lf 981901281160872082) (lf 1867876) (lf 1433745)) (node (lf 106113677910173) (lf 128108474425509) (lf 8560081965106489327636) (lf 106113677910173)) (node (lf 11745452199) (lf 206716307144808) (lf 11745452199) (lf 11745452199)) (node (lf 15235375299) (lf 3490145) (lf 15235375299) (lf 15235375299))) (node (node (lf 14161207443) (lf 14967070923) (lf 139652607492186) (lf 14161207443)) (node (lf 6778363941) (lf 8121032807) (lf 101166882144304) (lf 6778363941)) (node (lf 12550824099) (lf 1720444884832075838) (lf 12550824099) (lf 12550824099)) (node (lf 15638143175) (lf 3187075) (lf 15638143175) (lf 15638143175))) (node (node (lf 50031738740763) (lf 53332690034767) (lf 7674512144379207122956) (lf 50031738740763)) (node (lf 401445) (lf 7315693613) (lf 1044936279357980704) (lf 401445)) (node (lf 104466155389082) (lf 3457321) (lf 104466155389082) (lf 104466155389082)) (node (lf 981897982156300482) (lf 105563585773596) (lf 981897982156300482) (lf 981897982156300482)))) (node (node (node (lf 13221666949) (lf 16040714439) (lf 1572928) (lf 13221666949)) (node (lf 12819112095) (lf 15101272225) (lf 972862191839690772) (lf 12819112095)) (node (lf 96768634470564) (lf 2023635) (lf 855785096081817648) (lf 96768634470564)) (node (lf 106115288670369) (lf 3490133) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 1695919) (lf 117112149942421) (lf 2031736) (lf 1695919)) (node (lf 1008911880453079196) (lf 125909249589412) (lf 999917874464931860) (lf 1008911880453079196)) (node (lf 16040452263) (lf 136904835801273) (lf 16040452263) (lf 16040452263)) (node (lf 15369609413) (lf 3211631) (lf 15369609413) (lf 15369609413))) (node (node (lf 5704491029) (lf 1843419) (lf 136354877866086) (lf 5704491029)) (node (lf 125355869642914) (lf 16712016101) (lf 1044949472826425424) (lf 125355869642914)) (node (lf 20804255794) (lf 140204243271902) (lf 20804255794) (lf 20804255794)) (node (lf 118761216065732) (lf 3441021) (lf 118761216065732) (lf 118761216065732))) (node (node (lf 981871590655615122) (lf 140202833862863) (lf 738672811656380428) (lf 981871590655615122)) (node (lf 1400875) (lf 110621361574202983892762670) (lf 972868789983297572) (lf 1400875)) (node (lf 35738356244527) (lf 3359031) (lf 35738356244527) (lf 35738356244527)) (node (lf 1695823) (lf 9371954881531346681884) (lf 1695823) (lf 1695823)))) (node (node (node (lf 147337511141389) (lf 15101206735) (lf 1736788) (lf 147337511141389)) (node (lf 14966579355) (lf 15504023779) (lf 7010501419716539875348) (lf 14966579355)) (node (lf 96768634421388) (lf 135255098540210) (lf 1071984267011932264) (lf 96768634421388)) (node (lf 106115221553312) (lf 3391835) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 11879587985) (lf 22952001618) (lf 8412697184591615311930) (lf 11879587985)) (node (lf 12013838499) (lf 61029808136231) (lf 936836693490270240) (lf 12013838499)) (node (lf 4362477613) (lf 1040507) (lf 4362477613) (lf 4362477613)) (node (lf 8412670172895966150788) (lf 3252619) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 116558702747780) (lf 1843413) (lf 127555697860712) (lf 116558702747780)) (node (lf 11678310562) (lf 131407411765419) (lf 6125039693076896153626) (lf 11678310562)) (node (lf 2031801) (lf 3449251) (lf 2031801) (lf 2031801)) (node (lf 127557846040772) (lf 3441023) (lf 127557846040772) (lf 127557846040772))) (node (node (lf 15944730714125) (lf 1008928926708908190) (lf 6125012663782550487052) (lf 15944730714125)) (node (lf 837765199746654370) (lf 140203773485231) (lf 8560081973902582349860) (lf 837765199746654370)) (node (lf 106115691405471) (lf 3522875) (lf 106115691405471) (lf 106115691405471)) (node (lf 6375989323) (lf 1409068) (lf 6375989323) (lf 6375989323))))) (node (node (node (node (lf 1335443) (lf 14027448519) (lf 112162668904506) (lf 1335443)) (node (lf 10805813389) (lf 193520556818512) (lf 1044936278015803404) (lf 10805813389)) (node (lf 24741897609229) (lf 1076488969238724782) (lf 972874287675736102) (lf 24741897609229)) (node (lf 864796144299262110) (lf 3195205) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 918828891648401540) (lf 745555) (lf 139652607492186) (lf 918828891648401540)) (node (lf 4362346525) (lf 1876069) (lf 972868788909555732) (lf 4362346525)) (node (lf 11879702695) (lf 16712130791) (lf 8781695136252470034526) (lf 11879702695)) (node (lf 14161600707) (lf 3375457) (lf 14161600707) (lf 14161600707))) (node (node (lf 14161191059) (lf 12765696389844703002650) (lf 128656551526476) (lf 14161191059)) (node (lf 12013887651) (lf 9076870067985174806694) (lf 101166211055654) (lf 12013887651)) (node (lf 105564995960976) (lf 208915397509228) (lf 105564995960976) (lf 105564995960976)) (node (lf 15637995717) (lf 3473785) (lf 15637995717) (lf 15637995717))) (node (node (lf 18790744084) (lf 1679517) (lf 7010429357724455305228) (lf 18790744084)) (node (lf 319525) (lf 7315742821) (lf 891813892027105312) (lf 319525)) (node (lf 102816351084699) (lf 3244303) (lf 102816351084699) (lf 102816351084699)) (node (lf 129206509461699) (lf 1277980) (lf 129206509461699) (lf 129206509461699)))) (node (node (node (lf 11074117765) (lf 14966972619) (lf 139650460008506) (lf 11074117765)) (node (lf 6375612447) (lf 15101321377) (lf 118757323341844) (lf 6375612447)) (node (lf 97318390292645) (lf 811091) (lf 999917875672891430) (lf 97318390292645)) (node (lf 106115691389105) (lf 3375445) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 1695889) (lf 1531287650685304900) (lf 1884262) (lf 1695889)) (node (lf 106113677893777) (lf 128108474179749) (lf 118759605043220) (lf 106113677893777)) (node (lf 12819226795) (lf 206716307144808) (lf 12819226795) (lf 12819226795)) (node (lf 1613893) (lf 3514795) (lf 1613893) (lf 1613893))) (node (node (lf 12013756563) (lf 122610245066955) (lf 126459138850916) (lf 12013756563)) (node (lf 125905692565667) (lf 8121032805) (lf 118759068188720) (lf 125905692565667)) (node (lf 12550824083) (lf 1720444884831944766) (lf 12550824083) (lf 12550824083)) (node (lf 14564335813) (lf 3219847) (lf 14564335813) (lf 14564335813))) (node (node (lf 102815008792731) (lf 69825498701915) (lf 972858892767887372) (lf 102815008792731)) (node (lf 860197) (lf 7315497005) (lf 8560145022098342395936) (lf 860197)) (node (lf 102816283967642) (lf 3440941) (lf 102816283967642) (lf 102816283967642)) (node (lf 59928820162635) (lf 8043735265026314502172) (lf 59928820162635) (lf 59928820162635)))) (node (node (node (lf 13221798021) (lf 16040845519) (lf 1671244) (lf 13221798021)) (node (lf 14966595743) (lf 15101206689) (lf 6051252713483388846100) (lf 14966595743)) (node (lf 792728653582860428) (lf 2023603) (lf 999917876343980080) (lf 792728653582860428)) (node (lf 106115624272048) (lf 3539285) (lf 106115624272048) (lf 106115624272048))) (node (node (lf 113261375897744) (lf 119311307415701) (lf 2080894) (lf 113261375897744)) (node (lf 1008911880453062800) (lf 61029942616135) (lf 8560289130689348747284) (lf 1008911880453062800)) (node (lf 16040583343) (lf 136905708339416) (lf 16040583343) (lf 16040583343)) (node (lf 15369674949) (lf 3309935) (lf 15369674949) (lf 15369674949))) (node (node (lf 85771907383428) (lf 1794261) (lf 747674512212148236) (lf 85771907383428)) (node (lf 125355399856260) (lf 136355080093924) (lf 122060287426654) (lf 125355399856260)) (node (lf 1573049) (lf 140204243271870) (lf 1573049) (lf 1573049)) (node (lf 127557309087940) (lf 3473789) (lf 127557309087940) (lf 127557309087940))) (node (node (lf 1286173) (lf 140202833862815) (lf 765694409420652556) (lf 1286173)) (node (lf 129204361732267) (lf 140203773485287) (lf 8560036937906308562980) (lf 129204361732267)) (node (lf 8523358271) (lf 3424567) (lf 8523358271) (lf 8523358271)) (node (lf 5436465227) (lf 102266124582956) (lf 5436465227) (lf 5436465227)))) (node (node (node (lf 95118293082253) (lf 15101206673) (lf 139652204838996) (lf 95118293082253)) (node (lf 12819095703) (lf 15772459235) (lf 8191093040436098662420) (lf 12819095703)) (node (lf 4228243495) (lf 991349) (lf 8191264204709729747014) (lf 4228243495)) (node (lf 4765294659) (lf 3440987) (lf 4765294659) (lf 4765294659))) (node (node (lf 14027071633) (lf 16711885013) (lf 8634058113476532584506) (lf 14027071633)) (node (lf 15235063971) (lf 131407277777063) (lf 118757994446880) (lf 15235063971)) (node (lf 106114751783085) (lf 1007723) (lf 106114751783085) (lf 106114751783085)) (node (lf 1468229558850871362) (lf 3375481) (lf 1468229558850871362) (lf 1468229558850871362))) (node (node (lf 10604437650) (lf 1843405) (lf 675621317361434636) (lf 10604437650)) (node (lf 126455515504802) (lf 130857656139978) (lf 972865490777276442) (lf 126455515504802)) (node (lf 16644571321) (lf 3514795) (lf 16644571321) (lf 16644571321)) (node (lf 1663051) (lf 94568469331996) (lf 1663051) (lf 1663051))) (node (node (lf 18143888187405) (lf 1144037465621479582) (lf 972862191302819852) (lf 18143888187405)) (node (lf 1053944579064422562) (lf 140203773452495) (lf 855785095276511268) (lf 1053944579064422562)) (node (lf 140200686117051) (lf 3375425) (lf 140200686117051) (lf 140200686117051)) (node (lf 7449731147) (lf 139649520484396) (lf 7449731147) (lf 7449731147))))))
set_option maxRecDepth 524288 in
private def p10878 : Prog := (q (q (ReplayFast.packedGroup 6 0xdc09f8083023105ee0bd817c8b8701bc0b645c1803e050408c45bd8426076a1b5c22703c209cc2de836b048916fe016802b031116f61398227047916ee193824107b516e612b84248b6f162c13e85b58a8a085c2c545b3834e07022d8c2b1002e034a1d2c2d5097504c601a8131074916be10b827c809b013403045ad874e0a1a2d5c32906ad14a61b5852885030c7c14045a78006169a2d4c26902e2162a2c9c22704d608f2116c007001608b2125c2450b26092a29ec53d0455158e0f085628b4f001c02d45a5829a05a22c9c0690b25109e138826b084d168e166842e8b2709a42c9414d829a053c00645938b26167a2d0c3cb0455167e0bf83588b3b02bc0cd438584e60d2a1c0c27107010dae1c2839e85bb0b741b5459b82ba06621dcc31f07710cbe18f832e87670c640b4439787660cb21b5c17f0a55019e1cb836b00cd16661928354835b06ac0d6437186e2042a2cbc00f0049164e18b816a8a5714ac1ac407582d2026c03a4023804604621d9c3c1073a14a21cac009000a016a064c395076502ee06480bb0565158e2b185928b2b06d42be42dd82fe0b72179c2f3085d164e1128582866301541984591800a035a0ddc1bb01a20ad219ec33d065d163e1e0832c8b1b030409680fe85bb0d6c1ac832905b9162e19283588967126c259828509690a0619e83b88413082414040c381860382129c09d04a50f5e09683d68a83085c09880368a570c5c0b4452787860cb2093c12701c5137e003800101ad121605c80e088a30a7c15942dd842204c416e8306888f121422882eb088d121617482e7088911fe23f848509bd148e020803d0531144e295834a860b027c0c44303860600d4182451181f20452286c2eb055113ee112822e86bb0d74196425384a601d223fc07f00f211fa1b1c363003912ee192833686bf0d7c1064339864a0ce225bc0e901ce13ea245c4bb00ca122a15dc0eb096d0ade15d85110a1a0adc28942bb8576148c15c852485770aec15e8526874f0e9c11e448d80ca1232256c4ad01d6128227cc0e901ce13e21d3c399074d0dfe2a0823c831b0dfc0c64229800a002c114823a83e707cc2c4c1a303d90e862a480dc835b06b418e437b809a017a123c37b0742091a2c3c32906a90ab60ec82ad03b915f614e857c8b0b0a7c07b82e08b0709bc122455f8002157a2c0c327067115fe02a805c8afb0b4415843a584fa0d6a1b4c3a506d115ee24b807b08c115e611282308a870d0c1a343dd8a860f72242c07d0909031e06380c906390a061408577805608822bac041044115ce01e8149812e00da07ec0bb01f904a604a81290326061a04cc01300b500860a080210231012604c804900bd009e01d80268287052401681428ae310d42b7c2cf08590176111823080b3017400080588adb0cdc18982b2861f0e441d882a9061e08ba2b5c0f902dd15a614f82de871b06dc1584387872a0f2411541b3843606cc1c3838c8acf03e4170456581f205a21dcc3b90455154e2a98563873e0f0c1154561844a092a2aec039006d153600080d283530a8c16f41a78352069c18e453b853e0ac21e9c12b028905f60be8036814704a4051855c87a3084c0e043cf853e0b921e6c13706110f16051827c876f06840e042ad840e0702022c3af008a015c1568047063a0ccc0ae43af802614ea1cdc3430a990d3600980d286470cf41a6424986820922122c341048908c6191823086970cf41a5424b8682092a123c341048d058e1a18162845f0c8c11742a986420aa21c2c3c507350dde1e28376868f0f4c1a34029879a00a21c1c38507050df61c2837c86e70e141b9436b870a0daa1d6c3af07590e861d783a0872b0ebc1ca43a5874a0eda1c3c3cf070d0d1e1e8834687ab0f541a345538682154a1a7c33d069d151e1938546808b004c022452f8126018a149c2930a5d157e00481bc850700ac01782828abb010410480368ab704ac0a34559807a02ca1ddc02f006a05121b2c02b00620512014c36500510c461e983bb0621155e05d81188aab02ec0694553844e09ac1234551824e0372197c32f07730d1c1e083d307a10db61dc836c8a9f010c0304331863e0894198435f86be0e521d5c3ab05110e761e9839c87870f141e1436986d200a21c8c3d307210d3e138834e8a9b052c0bc81628417082c01b43bd813e018a1b1c3cf06c50d9e1b3802887130ef41c440d98266037206ac0d5000603622a5c0b901b90d361a6852b8a560cb22a4c0c3018a0c722a3c23f07b70b4c19b433184620e54198835f86be0f221c0c0a905110d761e1835d0702062a1bfc37f06eb0f6c1ba43a987220f4c1d44393878a0e4a2a2c32506ad150e1ae837702a915061c7839987b60e62097c12f01f914fe196853d850e0eae1e183c5075508361918223045d05ae0bf816a808b011402b41a5834a083229dc057000e035a29cc02b005e09f229bc02f006602ca29ac32504f514ce19b8327038114c610b80368a5f082405bc09704f902d605b802b016914b6192833a851f04ac184420d841a07b213fc097051e02ca13dc27f006609ea1ebc0c101f90aae18f832f05560f041d8c3d307610dc61a3837107720f5a10fc21d043e00da295c3bf07b30f6c1ec422b863e0cc2114c22904560032072c0c1025a0392294c34104d6089c12240f381b603ca196c31f0659) (q (ReplayFast.packedGroup 6 0xcba124c40b067e0b9c197409389a6018c2a78093049108d605383e283e70f8c1f64047846a011a091c2d50245046e08d82e0810b0c840f94051810a0142101c34504050f8e05583e2837b102c082832e802b00540de411388160cba013c113004d102e2d1832b0ae210cc2ca8251067e0ee2180c44f08fa120c26e411586020452200c4fb08490ffe10a83d106a90fae12884328713105c21981e10849011e023805a837f00b401a822081bf03940df40438092010a041c0df01061612180c597023105f618c817c849312bc03284ea82fb05f415940b784e60faa03dc30105fe00da021c04300f501be037813e80e302bc05680b70a8201c40b6419d832609220c6c15d033905ce0b980ab031a0e221d5c17f0b3e16bc1ab42a384d60eaa0d1c2a303450ece07c83b3023d0936126856887eb0bdc1e340c98416032404043f185ee161a1f4c50301ce143a1eac341065d0cee1a083d482d70bac0b54237846e016a18dc32706750a8609683bd0b1502e616a823f066d01fe15080b9056501e603c848080fb0fc413983f480f301f403f807908f5093e213831b084103ce18e824f041e03ca1f2c11f0422159a1f0c23700b10f4e07c8118863709cc215431582fe05a2187c0cd07fd09261ab824906b10bb617682eb08010b361a0834308150b16166832c836b06d404f425185d2105a0e5c3e9083d070e0e581c2848f091c22441c7856a071c1594131806204c2022c2a30589004e00980448263060409841338266038a0b5c1b1061d059e18d83150b3e09440b5402382ce008c0a643ab875608aa1dbc1dd076e076a1c6c2d30b010d3e0bc814b069d0a2605582888713052c0aa438780aa0e1c02e43718a860f020d4c0cd0859040e17b81a8803300640818476821304241ac436782fe04242cf43118686052c18842bf857e04d2084c199032e09241ab40198032040c260810909950af61f2805508350aa6019857683e70f5418582a882370b9408d821103e50aae07c811a841706c4286420386160aaa02bc009000a015a0fdc41d00aa0f9a0f2c41900aa0f820a4c20f029106fe04182e0824b0bbc00d837082470c4c1c64081844606c41174051815a02040318050823f03e4172410f83ca0b92083c125021d03be130827c813f0a7c15a40418082027a06ec35506260b7a04fc12b04150236046806308bd023606e8463013e023423581cd08dd027e0758470811b03bc23680dd08c602340fc845f013e119c08f8367071211bc06d81bf01d6067c23881d108d103be101847103a611ba063c0c701fd037601880dd0172041c239846101de03b423883d308c9041e237803108be041c21f8462820f07ec101847108be0734235808d013e119c091836707120af40e88107037d0af615e81cd08d507ee0fd846e840700c40758463087e117a0fdc20303f611ac0e4846c87a700ac15f83d301ca046a087c10f028910fe06e800700c1041e0cf8468820b0cfc21f4103820a041c0818478820b11d408284c2887f0d041a1843e8923005c0de4215842a07020b7c16f0a02039c285416f81d603bc279409b82de026c0b443e980aa0fa223fc4ad092203a4255434b892a0d2a0e1c1c3056101ee23f807a892303ac07884a0890315ec248407d8902136c03e8496892b03ac07880ef09e1120e03e848285870ca415182c2829f002c004815080e70a7c00480f9029e159c1e7816f042201cc0f6449381f2144408d8025807600921e6c2110799122e15182e0861f0c3c2c742c385ee0b0a124c2170491122610b820f03510b1619482f70589054e06d815286970d2c07480e709f90d2e27b80ed0a11028e2cc80a30a8909be137834a84a709ac29f404f81f205b40b48319009e094c172447d80fe01e423e430386060c1c10b835888a706ac1ac444f889e118a03dc46f092a01ec24d444f892601ec24c42cb8596113616682cf089d0b2e22982cb08a9112e107858886f7047c01440a181420dea224c14b02c504b605080628183030409680dc826b04d4071435f86be08aa15cc2bd05721462220c54901c10f760e0800b01c10f5e14f82e0878f0a8c2b3434f87ba0d3a1b6c1df05bd0d46054848882a7052c0a9433d8ace03e41d94323836e15f209fc141027e00da09bc32506aa04dc2c5430586520c041ab42c7807e082a124c12b0ae506ae0c18181006d068e17083d7058d014618a831700a1061615080cf0565022614f82b30112005c158417d863202f42d84165800e15320a3c31f067904362478065097d03ce0d581ec81170bbc086406980d213e42794089853e0b942aa82b280d303b40344083826a037a034c4f90a09016e00a805a80a7096c14f80f905c20b94108826703da068c158805305aa10d2029c261053e03e417282e1042207b40d182b502fa0ac416480cb0356077c041801f023204e401e808905ee0cb41e08391073a03cc034826500a501a60b483510639014e034808b00a615e420e406980d2059412482690a5503ce19683c706da03cc225408985920bc42df816d04ca01a40448437065a144c13783c1073a15842244089888211340bb8322810705f414f80f905c20b94108808305fa00dc0c285c281070cac0ac808302da04dc0c48305028e025408c80890915020e0378083006e04ac08c417d81f20a7c17282e1042217040bd816d00de) (ReplayFast.packedGroup 6 0xcbc2d08373011615f407480df08ad01ce0f5808504b20c14047800d07fa0bbc195814d00e603ec18a8415028604f41dc816108b501ce042808f04b20c14069800d853e047c06780d100e607ac006408f84b2096c1f3808f0819046e0d782e6811f001420e83430852105c115835f07720f240f883ad011d045613381fa810b021405ac00502bd0216002841d085a08ac1e0839101020d1201dc225016900161318265000a032c01d8115010a10b208ac5b904c60974191842f058a0f0401d841708520c7c1a08253072e07bc1a3403b84ca00ec21681b705cd043e2a9842481fb036c01140eb853a0ba40d180fd038d039e11f84908173127c07384a8813f097c13080048137038c19483a080cb08540a785b2809f04840754023898e008c29784e080470194251854f098d00862b280f9067a0ecc02780b9062e05b4010821108a60a3c011402d81f20cf41d9804f05ba0844016828f0229023e054828a80a70a7c0dd80f90ace047c12185a5029a0f3404d808e80230a7c02980f9013e046c08780108257014c1f7412381a2033c00640eb89de03ac271412180ca12c2037c17f00de0fba05ac3c1077e0e741ec80b4812b025404b858a8223069c1ff4109835a07b2082c133026a1512077c0ef0331040e02b822881ef00fc0ea40ef8ab2065a02ec05d07520e02066c2f3086501be03783d28017002c2c8403b859e0334131803a819b00ec12c832d083a10941e08225072207ec11840b584de0db42c1409b81f215941f2802102f500ee153803a811f03e41e382f90135021607782028077105c2b782eb000a032c1014005860a10b40428005059e023c053832d07820f2c1c180b5019a0aac288803b0272156c084818a819b0b3c1fc82ed019902d6182831f01de1002042c005011e1042002c2eb059e02140d88203028e023c053830506560564197832d08ba001416b80b5020a0fd407b400585d60b3c04780a702060c3c002841e821305c419e40b5811e0cac20a80b502b608d422c410587860c7c1f1841c82070c7c20783710659037613c81e901b903be13b842c81830a940c440b9854a078a056c123017101c610b807080ef01dc0f2408f833e03bc056808f0206050406082ff035503060cf830501de02b4081808f031e05040c180370209023e182819f018205ac07780ad02fe0b2c0818265011e060c2c38109088e082a084c489027d023e0cf8305018205ac07780ad02fe0b2c0818129031e060c03b832b05ae04cc28584ed027e023c082c44701820cac16b845d065d023e0fa851d024204041a482d9011e083c10982e30572044417a848706c60ed2047c2d903ea147409083490a36037404781a505720da417a4103833e0c14060816b01de04741958087031902b6182819f0182100c077832b033e0c14060816b078a05040818037015a166a081c3c5028209d41ab835b06260ca412d82df05ae0694225820f0442075a077c305033e092407782cb020604140bf81bc820b0cac1e283bb02560ca4082410381de067c19582f7020605740b7410381de067c195830505fa0304081816a820b05740844103878a0514057859a81df0b2c0cf8305018205ac081832b01de05fc0828249065d040e1658305033e03040b5832b01de09840ae810302df0c14195816e81df0f141ad8365077603ba165c19f060a030412d816a82df0b5c0b740c18656102c16580c105c105ae18c83ed04ee0c7c19683c102d60c2c12b82cd065d05ae18f83c102d6100218cc305033e0c640bf83ef080710cc19f8447065d10062a1840684ef0bac20b427586b609d413b813f07890fbe07c804f0a550c6618283ed04920ff4066c0cd040501d617b85aa800b03e42498001000a095c1f7831900ea15aa1f7c11f07ca07b20cfc437060a0cac2b8819e80df03e41d9816d067a0844037419f87da067c20b43ed860a10b2101c203065d0f8e12b833a82df04cc0b743c582ba065a141c2830a450db6178836c876300c40cd433b85de0cec212438788021072184c32f05df0ff41778416860b0c1404f81af06120d7c20e430b8a861022184c1b7013e0c161828433067e0944197411b81f2046a008c49300220aaa182c2c908a2102a180c4a501ce1272174c2f707ad0b861648045089900de17e82fb006d009e007802682070ca417b83f106ae040c1e2418183020c12060c2f70182122a0fcc223044e0fba081c20f020501fe07081f900fd082e196832f07820d04185834305c20ec421d820b08710b9e164853b0815061e09880fc81ef0bdc24583f10b5603dc0c342e58b7a0eda0f3c2e505be0bf407e418784ee061a0c4c1e705f60b7a04dc16901360622016c02d005e0c22170c341068610f20f1c1e305c90926176840305de1112121c1e3079d022e00d808a81e303c407585170aa2143a03cc07901ce0c020fcc0c1057e0f5a06cc55101b2066a0f9c4b70a0e03b427a41cd899203a42674031805a00c405941b3877a04b41ac403f807e0882095c12b060d067e1758146810b0cb41e083c307620212053c4330816092412180a704ba057e20e838707cd029e195815f082a029c05a84eb09da0a9c17081d103a6073417484e509d2139c0cf81f90365029e05381f284870984132832b04860b9a124c24908590d1613384168643036c20942e78656057c04942e1867e))) (q (q (ReplayFast.packedGroup 6 0x76c0ee81a1002a02d2004c00100220024009c01d01c606fc0ed400980220004004801700260d2a00bc3bb002d00260c2833706260acc2428009001f00040088063001e00cc00bc575076d0026000800d0976002402c825b04f6136412780f080270034242816500c20264004400d84ca00340478013002e009419982af01ae02f405f8233063900960068013066e0c9c2428239015a137c030800880270044000800d020601d405683af09be01840868537038203da006c0250026003412b8035047601340134035801a095c009854f004f000407240258472023c0088027006a06540dc8025001a095c0098001016a01242a7807907d201f41388084806b01d40934027811e003c0f98027066601d4000844101c6011c018810c804f000419b832702660ec4071401d806a0c9c16083368027003404784bb0b1616640c782bf03e50036000825704f6004c00680750209004e00082570a6a0cdc29c808f04fe04b4009810c801b07cc00e8057001900760008257011e09ec0c780110b6e0aa4067800d04720752006c08f025a02d2004c0cd011d000612e85bb0022000419283a50012010c00584910b1604dc1ff80a703a90026000808f064a06cc2dd810504ba098403b400184ba098402c80c3000204b408640018186009c12a825d04c216ec0478299043a00040c7813303e5000602c800103820024027400180b20044000856d03b207ec247855f00c100060cd828f011e049c02c833303f6066c00883010172024424780490096018c000807902120d940468101003a080400640c3804e095412e82610b76023c14b80d301c2030c01a80c5045a032c0ed40d3811e14bc03bc0590169009e047825d04c201642dd8485004e065403b80b783f611fa03bc48505aa137c03081cc804f00440218077004e066a021c25d0b760a3417282d50016124406781d4804f0954141802704ba098402c85bb05320874083828f0086137c027c0610219010e14c85bb090a016416a8337062e0c4c0b481c301a6018402780df008603ac0e58179016d03ae02c80b1094d037e02c82b7057a0aec25440d380b2043203bc25d04c201641de810c806b038c01a83dc8023096412f842904ce098c02c807701a6004429780de80230164086801101cb093c26b40df83f612ca069c26704c6016412f8259025a14e413f810c80ef099c131805904be096403b812d0526043203bc21900b201dc19281b30022043203bc0590852093c25a85ad044e01dc0fc40d1864a0442067c21307a20b4c29940cd821a06540e640cb86660c7205ac10d032a07ca000c061001e0004012401d803a129c1bd83608163036c21740ab81ca030c0998168814f060c10f409f80161244156408f863610bc18d80db0046022e0998127032d021613583f280f70b5419c4075864e0f6a038c2410749006e0f0801a8097012c030406d800a10d2035c0b100e100b6120852c8043008401640538b3a066c04b807a80531154099803a803714a42c940118a5a06442c5400f8a5e0ef40cd400d801a07f41028520801b147c0ff8524800b0c7c002841d000610941a08225001a10340078415002210a411583c107920e441ce8347075a0e1c00d8053005209b412281f7050d00a60368029071602ac14581f10435014e0428003000a003c11583c107220e1c0d782e7001a1054206817502760d7200dc0030022043c2144011800a10740018425066209841f3400f810a0034008801b00a6003c17b8181065203aa007c0530036000c2128341010a168c007806b04ce0c22035c00d081a000c21283e700d6021400d829f0022001420e81e703be1584293839e80a70044042801b053e00342068003084a0cac0458261013e0f9c067806b011e05c403a8052811f0034206814b00360044002841d00061094112824702c609a41bc83f106ee054c217408b801a103400184250852022c13383e700d6154a045c005010a006c14f800306560c14067822b07820e441c381af0a760b44029c42f01be00ee0ae80fc8037102c219800d081a001420e8003084a089418f801b04a2099c1f3806b065a0f041ce856105b60c4200dc00307aa1092008c005083a004400d803a802310dc008840b065a0efc1ec8003070a109201dc437002202142be80cc802310dc0018425010a00442b482f10116001420e801b835e0d7a008c1df086e006c1308437001a10340018425000a10741f3806b0ac20e8c1be839a801b000c2128085001a10cc14f803b023e0f942b382f1002210dc029858901170b9c1398512802300ec042800d08660044067829f06560fd421780df01b6008c0ac807382fe04aa01dc003063e02d411583c304ce0cea00dc085053e000c2128005083a10a401d822a801f06d4182400d800a0b64205841d0006109419683c1072215e408a8005001a0b64205832d07820e740078429083a000c2128225082e0e242b1824b086d003e16c80a6801b0b64001825f04a210941a081128007000c219833f04b20fac0894003800a09542148259000610dc20e841705020d7c13881f10a79000e12a808504b20c140658005083a105c18f808f001a0bbc1fe8003079e03d412d83e700360494085830d06de0f0c1c9832d023608ba001c08504b20c14047800d07fa0bbc14f80cb082e01cc0018017001e0b9c12d83e70036) (ReplayFast.packedGroup 5 0x1b408280b100450036036801d002610a420e83e701520032012c01d0b4d008603684d1066a135200ec06d047e000200cc4ff01da1452004c29f0011004e1208000801b0154033857e8017096c212400985aa0ac2003c05500b9000e0008325012a000c0bf83670b3e15140ca8291047e0eac03581670062026c192836700b2000419a80b6800700040068291000e02541928003001601ec0048191060616dc12d8030801700040068291000e0c94082801303220cd42a285b500ca006400580e7007e075a00cc325033a0d2a009c007020a008c192819d0542004a006c0010b16064419c8129026e001c04a83250006038c00682d5047e00b4059808704b6007408c80d500d100362cc8137000e000c0178306800f0034003858a801b0c94006800706ad00360c0800d064a067404d80a10002152c001858d0522025417f835300a6157413e8257022e00641fb83fb07be052c010400d80020c940038545033a014c1c683350a8e016405b400783220e32001c00306520bdc1ab8191000b0e340364003800600340138133000a001a006c15d0007000c0008325001a0d9c082819d066a004400ac0d50695003601282fd012a0c940008003026a06741638015066a0d2c17e809505f6157406a800b09be0034073815101a2075a00ac025064a067409a81b3002900962a281290b3206440968105002b008c009c0e9099900262a2819100f5000e0018039007a02bc0158035053e00240068083002603bc0ae82d5000202b415883e1016d004e0028012801300140048013832201ec0144009853e002416a858b064a05f407980888013001403f8032800f0094011400380060bec17e80370356002404a801306b1000e01a80070ad201cc2c2814906aa0d6c00181ab018214dc043805102460472003c035000e03740d58014800f15a41eb829f026205241ad82dd030606440978187000e02ec15a805f03a2134a01ac00500fe01c4019c03b08a9000e09481950005009e0cb8193032a000c0ce402581b61152010c57f0446007e1c78375073205542d4823c803b031c11680fe802f0104051401182fe00441fa8020802b09341ad401382ba000e00983290116008c06d8329064a000c22a401380260664297829509a5004e0cc80a50652022c07e83250652115421482a3084500460bf806f01f214ac19e801f02da027401b400f891a12f2006c5570239002604b8530800301d400082d5001a1074216842f00220004164829b0192105a000c00d0002004425d80090026027c1a5800f002a08242ba820703b2157c02d83e9091e093c12d81fa802b023c0088001001a0024009809f001e)) (q (ReplayFast.packedGroup 4 0x4600780110852088c1d382888023003c214827100130054000c001001200440114015804e10c407e81730156103a009c0db02ee008c0998127090a0062007c00f01250006000832080230414036400f848201b2006c23f00d9002e000841280130004221400780021012001c157000300ac20b800b00da00040038011001a00240148003036210b2006c1af000e0004008800380da007420e840d044608340a5801e800301b40038013085200ac000800b064a000c0d980290446003400781af03a2071410682c3071e0414058839909720a1411e400f80da0ff400480d5085a06a40d884c4801b01b40058325036600ac00380130002006c00681c9039e06fc1548017058600240718014801b002c003806d000200ac00183250366006c007800d004a0d34228401b8592074c010400d80da003419281b30056000c00e81d7001e0e5401283ff01b20112006c06d064a06cc0158003003a00040e7855f046e003a005c01d083a01b40068013000e10a400d82d50a7606bc005820d071e0e642c9401b80da088c0098429086e10b4138837f0101001e036801b005210cc0098429086e001c1f3836b0015006e0368433002610a40158325000606cc016801b001500b603680130852007402c81fb06a20f9a015c267001900a600e841c804f) (ReplayFast.packedGroup 1 0xc002800f08520024005800101fa0d3c05580068013024c00680110836003c21480130011))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10878 : (runProg 5 (evenMask 217) (s10878,get4 s10878 0) p10878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u100 := (R (R (R (R (R Z5360 u26 26) u36 36) u56 56) u90 90) u120 120)
  have good : Claims4 f s10878 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1995 7),(R (R Z5265 u56 56) u120 120),(R u65 Z21 65)⟩,⟨(R u110 Z682 110),(R Z2452 u107 107),Z6932,(R u110 Z682 110)⟩,⟨Z1076,Z2869,(R Z7529 u28 28),Z1076⟩,⟨Z1588,Z3616,Z1588,Z1588⟩⟩,⟨⟨Z289,(R Z2080 u120 120),(R (R Z5390 u26 26) u90 90),Z289⟩,⟨(R u71 Z749 71),(R u121 Z2542 121),Z7096,(R u71 Z749 71)⟩,⟨(R u7 Z1148 7),(R u62 (R u57 Z2970 57) 62),Z7822,(R u7 Z1148 7)⟩,⟨(R u65 Z1689 65),Z3739,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z370 71),(R u100 Z2285 100),(R (R Z5629 u56 56) u120 120),(R u71 Z370 71)⟩,⟨(R u65 Z849 65),Z2649,(R Z7203 u11 11),(R u65 Z849 65)⟩,⟨Z1222,(R u62 (R u57 Z3130 57) 62),Z1222,Z1222⟩,⟨(R (R Z1817 u67 67) u107 107),Z3859,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u126 (R u110 Z2390 110) 126),Z6887,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z2767 u118 118) u125 125),(R Z7413 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3372,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z1879,(R (R Z4944 u26 26) u90 90),Z1879,Z1879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z2012 71),(R (R Z5330 u26 26) u90 90),(R u65 Z32 65)⟩,⟨(R u110 Z696 110),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7038 u11 11),(R u110 Z696 110)⟩,⟨Z1088,(R Z2876 u120 120),Z7586,Z1088⟩,⟨(R Z1604 u91 91),Z3645,(R Z1604 u91 91),(R Z1604 u91 91)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R u121 Z2117 121),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8)⟩,⟨(R u12 Z771 12),Z2581,Z7104,(R u12 Z771 12)⟩,⟨(R u71 Z1163 71),(R u121 Z3055 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u65 Z1701 65),Z3759,(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2319 u46 46),(R (R Z5771 u56 56) u120 120),(R u65 Z424 65)⟩,⟨(R u65 Z856 65),Z2666,(R (R Z7223 u11 11) u44 44),(R u65 Z856 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z3211,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u100 Z1849 100),Z3863,(R u100 Z1849 100),(R u100 Z1849 100)⟩⟩,⟨⟨Z599,Z2401,Z6893,Z599⟩,⟨(R u20 (R u4 Z976 4) 20),(R u62 Z2780 62),(R Z7448 u28 28),(R u20 (R u4 Z976 4) 20)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3388,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z1911,(R (R Z4951 u26 26) u90 90),Z1911,Z1911⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z2019 71),(R (R Z5341 u26 26) u90 90),(R u65 Z68 65)⟩,⟨(R u7 Z725 7),Z2487,Z7054,(R u7 Z725 7)⟩,⟨Z1105,(R (R u57 Z2948 57) u59 59),Z7630,Z1105⟩,⟨Z1638,Z3708,Z1638,Z1638⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2159 u44 44) u46 46),(R (R Z5411 u26 26) u90 90),(R u71 Z330 71)⟩,⟨Z800,(R (R Z2607 u118 118) u122 122),(R Z7141 u44 44),Z800⟩,⟨(R u71 Z1171 71),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1729,Z3776,Z1729,Z1729⟩⟩,⟨⟨Z436,Z2334,(R (R Z5857 u56 56) u120 120),Z436⟩,⟨Z909,(R u100 Z2695 100),(R (R Z7252 u11 11) u28 28),Z909⟩,⟨(R (R Z1282 u90 90) u91 91),Z3255,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u100 Z1858 100),Z3874,(R u100 Z1858 100),(R u100 Z1858 100)⟩⟩,⟨⟨Z635,(R u43 Z2407 43),Z6899,Z635⟩,⟨(R u20 (R u4 Z989 4) 20),Z2825,Z7490,(R u20 (R u4 Z989 4) 20)⟩,⟨Z1553,Z3531,Z1553,Z1553⟩,⟨Z1936,Z5029,Z1936,Z1936⟩⟩⟩,⟨⟨⟨Z247,Z2030,(R (R Z5374 u26 26) u90 90),Z247⟩,⟨(R u71 Z742 71),(R Z2505 u128 128),Z7069,(R u71 Z742 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z2962 121),(R Z7752 u28 28),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1655 u94 94) u128 128),Z3716,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R u110 Z2180 110),Z5534,(R u71 Z362 71)⟩,⟨(R u65 Z840 65),Z2620,(R Z7189 u11 11),(R u65 Z840 65)⟩,⟨Z1182,(R (R Z3119 u122 122) u128 128),Z1182,Z1182⟩,⟨(R u100 Z1753 100),Z3830,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R u126 (R u110 Z2382 110) 126),(R Z6311 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z916 u84 84) u90 90),Z2719,(R (R Z7288 u11 11) u44 44),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z3260 u125 125) u128 128),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u100 (R Z1868 u68 68) 100),Z3880,(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩⟩,⟨⟨Z653,Z2441,(R Z6906 u11 11),Z653⟩,⟨Z1058,Z2864,(R Z7512 u28 28),Z1058⟩,⟨(R u27 Z1566 27),Z3593,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u7 Z1984 7),(R (R Z5197 u26 26) u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1996 7),(R (R Z5300 u56 56) u120 120),(R u65 Z22 65)⟩,⟨(R u110 Z687 110),(R Z2453 u107 107),Z6933,(R u110 Z687 110)⟩,⟨Z1077,(R Z2872 u120 120),(R Z7561 u44 44),Z1077⟩,⟨Z1589,Z3619,Z1589,Z1589⟩⟩,⟨⟨Z292,(R u57 (R u43 Z2086 43) 57),(R (R Z5392 u26 26) u90 90),Z292⟩,⟨(R u71 Z751 71),(R u121 Z2544 121),(R Z7097 u28 28),(R u71 Z751 71)⟩,⟨(R u7 Z1149 7),(R u62 (R u57 Z2971 57) 62),Z7830,(R u7 Z1149 7)⟩,⟨(R u65 Z1692 65),Z3741,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2291 u76 76) u107 107),(R (R Z5651 u56 56) u120 120),(R u65 Z415 65)⟩,⟨(R u65 Z851 65),Z2660,(R Z7204 u11 11),(R u65 Z851 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u62 (R u57 Z3131 57) 62),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u100 Z1845 100),Z3860,(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u126 (R u110 Z2391 110) 126),Z6888,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z2769 u118 118) u125 125),Z7414,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1470 u30 30),Z3373,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z1903,(R (R Z4945 u26 26) u90 90),Z1903,Z1903⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z2013 71),(R (R Z5332 u26 26) u90 90),(R u65 Z33 65)⟩,⟨(R Z699 u94 94),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7043 u11 11) u28 28),(R Z699 u94 94)⟩,⟨(R Z1101 u30 30),(R u57 Z2942 57),(R Z7595 u28 28),(R Z1101 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3689,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z2119 121),(R (R Z5402 u26 26) u90 90),(R u71 Z320 71)⟩,⟨(R u12 Z777 12),Z2582,Z7105,(R u12 Z777 12)⟩,⟨(R u71 Z1165 71),Z3071,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u65 Z1703 65),Z3760,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u65 Z427 65),(R Z2320 u46 46),(R (R Z5829 u56 56) u120 120),(R u65 Z427 65)⟩,⟨Z864,(R u20 Z2670 20),(R Z7227 u11 11),Z864⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z3232 u59 59) u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u100 Z1850 100),Z3864,(R u100 Z1850 100),(R u100 Z1850 100)⟩⟩,⟨⟨Z609,(R u43 Z2402 43),Z6894,Z609⟩,⟨(R u20 (R u4 Z980 4) 20),(R u62 Z2789 62),(R (R Z7449 u28 28) u44 44),(R u20 (R u4 Z980 4) 20)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3439,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z1914,Z4971,Z1914,Z1914⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z2021 71),(R (R Z5347 u26 26) u90 90),(R u65 Z69 65)⟩,⟨(R u71 Z736 71),Z2489,Z7055,(R u71 Z736 71)⟩,⟨Z1114,(R u121 Z2955 121),Z7631,Z1114⟩,⟨Z1640,Z3710,Z1640,Z1640⟩⟩,⟨⟨(R u71 Z331 71),(R u110 Z2167 110),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),(R u71 Z331 71)⟩,⟨(R Z806 u76 76),(R (R Z2608 u118 118) u122 122),(R Z7163 u44 44),(R Z806 u76 76)⟩,⟨(R u71 Z1172 71),Z3106,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1735 u2 2) u36 36),Z3782,(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩⟩,⟨⟨Z440,Z2336,(R (R Z5860 u56 56) u120 120),Z440⟩,⟨(R (R Z911 u84 84) u90 90),(R u100 Z2700 100),(R (R (R Z7253 u11 11) u28 28) u44 44),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z3257,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u100 Z1861 100),Z3875,(R u100 Z1861 100),(R u100 Z1861 100)⟩⟩,⟨⟨Z644,(R u43 Z2413 43),Z6900,Z644⟩,⟨(R (R u20 Z992 20) u28 28),Z2836,(R Z7491 u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u27 Z1554 27),Z3534,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z1957,Z5035,Z1957,Z1957⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R Z5377 u26 26) u90 90),Z267⟩,⟨(R u71 Z745 71),(R u57 Z2509 57),(R Z7078 u44 44),(R u71 Z745 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u121 Z2963 121),(R Z7766 u28 28),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z1656 u94 94) u128 128),Z3719,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z2186 u122 122),Z5543,(R u71 Z363 71)⟩,⟨(R u65 Z843 65),Z2623,(R (R Z7192 u11 11) u28 28),(R u65 Z843 65)⟩,⟨(R u20 Z1187 20),(R (R Z3120 u122 122) u128 128),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1757,Z3835,Z1757,Z1757⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R u126 (R u110 Z2384 110) 126),(R Z6495 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2725,Z7293,(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z3261 u125 125) u128 128),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u100 (R Z1869 u68 68) 100),Z3881,(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩⟩,⟨⟨Z654,(R Z2448 u107 107),Z6918,Z654⟩,⟨Z1067,Z2865,(R Z7518 u44 44),Z1067⟩,⟨Z1581,Z3595,Z1581,Z1581⟩,⟨(R u7 Z1987 7),(R (R Z5198 u26 26) u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u7 Z1997 7),(R (R Z5327 u26 26) u90 90),(R u65 Z23 65)⟩,⟨(R u110 Z691 110),Z2463,(R Z6942 u44 44),(R u110 Z691 110)⟩,⟨Z1079,(R Z2873 u120 120),(R Z7578 u28 28),Z1079⟩,⟨Z1595,Z3620,Z1595,Z1595⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z2089 57),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),(R Z295 u69 69)⟩,⟨Z758,(R u121 Z2550 121),Z7098,Z758⟩,⟨(R u71 Z1158 71),(R u121 Z3045 121),Z7831,(R u71 Z1158 71)⟩,⟨(R u65 Z1698 65),Z3756,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z421 65),(R Z2316 u46 46),(R (R Z5740 u56 56) u120 120),(R u65 Z421 65)⟩,⟨(R u65 Z853 65),Z2661,(R Z7207 u11 11),(R u65 Z853 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u62 Z3181 62),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u100 Z1846 100),Z3861,(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R u126 (R u110 Z2393 110) 126),Z6890,(R u12 (R u4 Z557 4) 12)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z2770 u118 118) u125 125),(R Z7445 u28 28),(R (R Z969 u67 67) u91 91)⟩,⟨Z1485,Z3382,Z1485,Z1485⟩,⟨Z1905,(R (R Z4947 u26 26) u90 90),Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u71 Z2016 71),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z705,(R u110 Z2482 110),(R Z7048 u11 11),Z705⟩,⟨(R Z1102 u30 30),(R u57 Z2943 57),Z7615,(R Z1102 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3690,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2131 u107 107),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R u71 Z321 71)⟩,⟨Z787,Z2590,Z7126,Z787⟩,⟨(R u71 Z1167 71),(R (R (R Z3092 u44 44) u59 59) u64 64),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u65 Z1704 65),Z3762,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u65 Z428 65),(R u110 Z2323 110),(R (R Z5836 u56 56) u120 120),(R u65 Z428 65)⟩,⟨(R u20 Z877 20),(R u20 Z2675 20),(R (R Z7238 u11 11) u28 28),(R u20 Z877 20)⟩,⟨(R u121 Z1279 121),(R (R Z3233 u59 59) u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z1852 100),Z3866,(R u100 Z1852 100),(R u100 Z1852 100)⟩⟩,⟨⟨Z615,Z2403,Z6896,Z615⟩,⟨(R u20 (R u4 Z982 4) 20),(R u62 Z2790 62),(R Z7451 u28 28),(R u20 (R u4 Z982 4) 20)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3512,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z1919 u69 69),(R (R Z4988 u56 56) u120 120),(R Z1919 u69 69),(R Z1919 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z2022 71),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R u65 Z70 65)⟩,⟨(R u71 Z739 71),(R u110 Z2493 110),(R Z7064 u44 44),(R u71 Z739 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u121 Z2956 121),(R Z7688 u28 28),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1649,Z3713,Z1649,Z1649⟩⟩,⟨⟨(R u71 Z332 71),Z2171,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R u71 Z332 71)⟩,⟨(R Z807 u76 76),(R (R Z2611 u118 118) u122 122),(R Z7167 u44 44),(R Z807 u76 76)⟩,⟨(R u71 Z1174 71),Z3117,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z1750 100),Z3820,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u12 Z453 12),(R u126 (R u110 Z2377 110) 126),(R (R Z5866 u56 56) u120 120),(R u12 Z453 12)⟩,⟨(R (R Z912 u84 84) u90 90),(R u100 Z2706 100),(R Z7285 u11 11),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R Z3258 u125 125) u128 128),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩,⟨(R u100 (R Z1866 u68 68) 100),Z3876,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩⟩,⟨⟨(R Z647 u69 69),Z2435,(R Z6903 u11 11),(R Z647 u69 69)⟩,⟨Z1023,Z2851,(R Z7497 u44 44),Z1023⟩,⟨Z1555,Z3572,Z1555,Z1555⟩,⟨Z1977,Z5041,Z1977,Z1977⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R u100 Z2061 100),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨(R u71 Z746 71),(R u121 Z2535 121),Z7086,(R u71 Z746 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7768 u28 28),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z1658 u94 94) u128 128),Z3735,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R u43 (R Z2212 u11 11) 43) u44 44) u59 59),Z5560,(R u71 Z368 71)⟩,⟨(R u65 Z845 65),Z2632,(R Z7197 u11 11),(R u65 Z845 65)⟩,⟨(R u20 Z1193 20),(R u62 (R u57 Z3125 57) 62),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1763,Z3854,Z1763,Z1763⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R u126 (R u110 Z2386 110) 126),(R Z6563 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2761,Z7294,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z3333,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u100 (R Z1870 u68 68) 100),Z3883,(R u100 (R Z1870 u68 68) 100),(R u100 (R Z1870 u68 68) 100)⟩⟩,⟨⟨Z657,(R Z2449 u107 107),Z6919,Z657⟩,⟨(R Z1070 u69 69),Z2866,Z7520,(R Z1070 u69 69)⟩,⟨Z1582,Z3596,Z1582,Z1582⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z2010 71),(R (R Z5329 u26 26) u90 90),(R u65 Z31 65)⟩,⟨(R u110 Z693 110),(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6999 u28 28),(R u110 Z693 110)⟩,⟨Z1082,(R Z2874 u120 120),(R Z7584 u44 44),Z1082⟩,⟨(R Z1600 u91 91),Z3633,(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 (R u43 Z2095 43) 57),(R (R Z5396 u26 26) u90 90),(R Z296 u69 69)⟩,⟨(R u12 Z770 12),Z2560,(R Z7103 u44 44),(R u12 Z770 12)⟩,⟨(R u71 Z1161 71),(R u121 Z3046 121),Z7852,(R u71 Z1161 71)⟩,⟨(R u65 Z1700 65),Z3758,(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u65 Z422 65),(R Z2318 u46 46),(R (R Z5747 u56 56) u120 120),(R u65 Z422 65)⟩,⟨(R u65 Z854 65),Z2665,(R (R Z7217 u11 11) u28 28),(R u65 Z854 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u100 Z1847 100),Z3862,(R u100 Z1847 100),(R u100 Z1847 100)⟩⟩,⟨⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R u126 (R u110 Z2394 110) 126),Z6892,(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,⟨(R u20 (R u4 Z973 4) 20),(R u62 Z2777 62),(R Z7446 u28 28),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1490,Z3385,Z1490,Z1490⟩,⟨Z1909,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),Z1909,Z1909⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z2018 71),(R (R Z5339 u26 26) u90 90),(R u65 Z67 65)⟩,⟨(R u7 Z714 7),(R u110 Z2484 110),(R (R Z7049 u11 11) u44 44),(R u7 Z714 7)⟩,⟨Z1103,(R u57 Z2945 57),(R Z7627 u44 44),Z1103⟩,⟨Z1637,Z3707,Z1637,Z1637⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2157 u44 44) u46 46),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R u71 Z322 71)⟩,⟨Z798,Z2602,(R (R Z7133 u28 28) u44 44),Z798⟩,⟨(R u71 Z1169 71),(R (R (R Z3093 u28 28) u59 59) u64 64),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1712,Z3763,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z430 65),Z2332,(R (R Z5854 u56 56) u120 120),(R u65 Z430 65)⟩,⟨Z897,(R u20 Z2681 20),(R (R Z7244 u11 11) u44 44),Z897⟩,⟨(R u121 Z1280 121),(R (R Z3234 u59 59) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z1855 100),Z3868,(R u100 Z1855 100),(R u100 Z1855 100)⟩⟩,⟨⟨Z628,Z2404,(R Z6897 u44 44),Z628⟩,⟨(R u20 (R u4 Z986 4) 20),(R u62 Z2792 62),Z7459,(R u20 (R u4 Z986 4) 20)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3530,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z1927,Z5013,Z1927,Z1927⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z2023 71),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),(R u65 Z71 65)⟩,⟨(R u71 Z740 71),(R u110 Z2495 110),Z7068,(R u71 Z740 71)⟩,⟨(R Z1125 u118 118),(R u121 Z2957 121),(R Z7727 u44 44),(R Z1125 u118 118)⟩,⟨(R (R Z1654 u94 94) u128 128),Z3715,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2177,(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z810 u76 76),Z2619,Z7170,(R Z810 u76 76)⟩,⟨(R u71 Z1175 71),(R (R Z3118 u122 122) u128 128),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z1752 100),Z3824,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u126 (R u110 Z2380 110) 126),Z6051,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2714 u84 84) u120 120),(R (R Z7287 u11 11) u44 44),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z3259 u125 125) u128 128),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z3877,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩⟩,⟨⟨Z652,Z2437,(R Z6905 u11 11),Z652⟩,⟨Z1053,Z2862,Z7499,Z1053⟩,⟨(R u27 Z1560 27),Z3575,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u7 Z1981 7),(R (R Z5194 u26 26) u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩⟩,⟨⟨⟨Z287,(R u100 Z2074 100),(R (R Z5381 u26 26) u90 90),Z287⟩,⟨(R u71 Z748 71),(R u121 Z2538 121),Z7092,(R u71 Z748 71)⟩,⟨(R u7 Z1146 7),(R u62 (R u57 Z2966 57) 62),Z7820,(R u7 Z1146 7)⟩,⟨(R u1 Z1663 1),Z3737,(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R u71 Z369 71),(R u100 Z2282 100),Z5562,(R u71 Z369 71)⟩,⟨(R u65 Z847 65),Z2646,(R (R Z7198 u11 11) u44 44),(R u65 Z847 65)⟩,⟨Z1210,(R u62 (R u57 Z3129 57) 62),Z1210,Z1210⟩,⟨(R (R Z1788 u3 3) u36 36),Z3858,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u126 (R u110 Z2388 110) 126),(R Z6884 u11 11),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z2766 u118 118) u125 125),(R Z7303 u44 44),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z3337,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z1871,(R (R Z4921 u26 26) u90 90),Z1871,Z1871⟩⟩,⟨⟨Z663,(R Z2450 u107 107),(R Z6928 u44 44),Z663⟩,⟨(R Z1075 u69 69),Z2868,(R Z7522 u28 28),(R Z1075 u69 69)⟩,⟨Z1583,Z3614,Z1583,Z1583⟩,⟨(R u7 Z1993 7),(R (R Z5207 u26 26) u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10878 ok10878)
