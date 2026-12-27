import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s39245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 1044953870872805398) (lf 57349)) (node (lf 12013887651) (lf 17046683672) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1053947873035026484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 7010393326728413020168) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 855785096081817648) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 102265050841140) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 9371999934020294885434) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411994799) (lf 7969849198544423469064) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 12483387450) (lf 8781587035567761784900) (lf 3288473609)) (node (lf 169328347856916) (lf 1835060) (lf 169328347856916) (lf 169328347856916)) (node (lf 1513254010252492816) (lf 1117021365481701482) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 9445854496202495295672) (lf 7453250294686092181516) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1270031589404983306) (lf 105562176667712) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823350956087) (lf 128658296356966) (lf 69823350956087) (lf 69823350956087)) (node (lf 1576329145188270158) (lf 1103478676869480486) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293455) (lf 936849887495585812) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335429) (lf 3211601) (lf 828753601907441700) (lf 1335429)) (node (lf 1368103) (lf 1053944574500093976) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 136354475212852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835916005) (lf 7674512142180183867400) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269899) (lf 10470088728) (lf 7969930285327948841008) (lf 1269899)) (node (lf 1433647) (lf 1026920781068402742) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 1144037463540351040) (lf 13893214411) (lf 13893214411)) (node (lf 974947) (lf 1044949471886704648) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 15704612970) (lf 1044957172897398858) (lf 1812127763)) (node (lf 105015642841255) (lf 105565599039546) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 1103492968507588616) (lf 1728707) (lf 1728707)) (node (lf 141304358887615) (lf 7453340366678639755276) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684861589) (lf 128656551526411) (lf 12684861589) (lf 12684861589)) (node (lf 140200686117039) (lf 1008906383632285740) (lf 140200686117039) (lf 140200686117039)) (node (lf 141302345490641) (lf 1103489672657010736) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 7969930269934786052116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 139646433148952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486173379) (lf 1026932877441138742) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630361895557480490) (lf 6493992579054663139336) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 9060401176) (lf 999907981276201030) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 123158725361736) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323533) (lf 1117015866312949832) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 7453151215494289850380) (lf 2007269) (lf 2007269))) (node (node (lf 3556974613) (lf 1116987273641295883) (lf 3556974613) (lf 3556974613)) (node (lf 136352328261814) (lf 128655746220096) (lf 136352328261814) (lf 136352328261814)) (node (lf 65427317907527) (lf 1103472078591655956) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248821441) (lf 8781650055176219508748) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 128657893941354) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 1117004869317623852) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1103490773108179006) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 828753600967917590) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 7969876236634862157862) (lf 13221666949)) (node (lf 8633913991695816810634) (lf 15436316774) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852041) (lf 9371999931821271629878) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 7231916385199915925512) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 102265050841099) (lf 7969885257028256448574) (lf 1433745)) (node (lf 864788446912544912) (lf 105564659515436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 1144050658485190776) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 6125012663782550487052) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181766) (lf 100061329932299) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855787295844221098) (lf 17047322750) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930377) (lf 1103500666028621846) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 6272640663966070390804) (lf 3178761) (lf 3178761))) (node (node (lf 123158188490896) (lf 128653330300952) (lf 123158188490896) (lf 123158188490896)) (node (lf 17248559281) (lf 112162400288820) (lf 17248559281) (lf 17248559281)) (node (lf 130307497435301) (lf 1103512764146368586) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391803) (lf 999900282413105174) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 7231889373497756303386) (lf 548869)) (node (lf 55528894275619) (lf 123156845395992) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778560517) (lf 1026930672914726964) (lf 6778560517) (lf 6778560517)) (node (lf 128108608413863) (lf 7674476113383164837896) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 79174032212100) (lf 3359103) (lf 972878686393663536) (lf 79174032212100)) (node (lf 97318390243469) (lf 10469687348) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 8486403099391829803072) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773452463) (lf 7674728314962298044424) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187981) (lf 13422878792) (lf 1044957172494745668) (lf 1187981)) (node (lf 30239992635415) (lf 16643981364) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 9150639029324633423974) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 828759097855049740) (lf 2007277) (lf 2007277))) (node (node (lf 102814874558611) (lf 112163608395787) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705583) (lf 139653681234026) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382309134366) (lf 1103492970520854566) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227927) (lf 1071957876316946452) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3490133) (lf 7969759141945038684196) (lf 1335431)) (node (lf 10847144907794593103878) (lf 123158187737112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56629748359235) (lf 1144050653250650164) (lf 56629748359235) (lf 56629748359235)) (node (lf 1117020816129425608) (lf 8781316786604770230280) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887652990688889487364) (lf 1105944) (lf 936853188446388286) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 123157785837626) (lf 7449485359) (lf 7449485359)) (node (lf 15772262603) (lf 112163608510536) (lf 15772262603) (lf 15772262603)) (node (lf 2023669) (lf 8781623031379431981064) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 17046683659) (lf 1071984269159415896) (lf 10134659219)) (node (lf 135802505322647) (lf 15033909306) (lf 135802505322647) (lf 135802505322647)) (node (lf 679957) (lf 134705744773128) (lf 679957) (lf 679957)) (node (lf 140204310257855) (lf 7674737324360576057356) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2080595991) (lf 125353386082390) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866551) (lf 9150422824656682041388) (lf 140200551866551) (lf 140200551866551)) (node (lf 17248821465) (lf 1103500667773452336) (lf 17248821465) (lf 17248821465)) (node (lf 3260711) (lf 8191327227616722354196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 828759099599880230) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1117019159478976536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035941177416278150) (lf 1116992771199778870) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407411962059) (lf 828753600028393480) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647185) (lf 126452897726488) (lf 972891881070067792) (lf 647185)) (node (lf 16040583343) (lf 15034056860) (lf 16040583343) (lf 16040583343)) (node (lf 1062963875027697804) (lf 9371981927318366765128) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147479) (lf 1044916486805815308) (lf 8121147479) (lf 8121147479))) (node (node (lf 10470203538) (lf 100064618266676) (lf 10470203538) (lf 10470203538)) (node (lf 34638576050203) (lf 13422477384) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511405016791359471638) (lf 1103489670777962516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 7305586274501646270484) (lf 3219847) (lf 3219847))) (node (node (lf 12953313437) (lf 1053967664244621323) (lf 12953313437) (lf 12953313437)) (node (lf 12953575613) (lf 1144008871808516140) (lf 12953575613) (lf 12953575613)) (node (lf 8634112179769926238370) (lf 1103496271069052996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244337) (lf 6494019608349008805910) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3539313) (lf 7969930279830390702118) (lf 73735)) (node (lf 26941055131685) (lf 94568469397548) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 918844287629197370) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 1044931879700398088) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 10470121558) (lf 8191327250706466537534) (lf 1695883)) (node (lf 3691421747) (lf 15033794604) (lf 3691421747) (lf 3691421747)) (node (lf 14966989007) (lf 136354475212886) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86871553228934) (lf 864793387331960843) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 15704342614) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16644776136) (lf 1103478676735262756) (lf 16644776136) (lf 16644776136)) (node (lf 3293449) (lf 6494019607249497178132) (lf 3293449) (lf 3293449))) (node (node (lf 3422855203) (lf 426008) (lf 3422855203) (lf 3422855203)) (node (lf 6644342851) (lf 1035927976698888244) (lf 6644342851) (lf 6644342851)) (node (lf 9003074083391570215076) (lf 1103503968992739416) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244351) (lf 8191210135125922136086) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 7969759136447480545306) (lf 548875)) (node (lf 125905692565667) (lf 5771788312) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 139651667968052) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 6051198663690790535176) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 109960827576454) (lf 3473791) (lf 7305793455477668479024) (lf 109960827576454)) (node (lf 103915460010125) (lf 128653330300980) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262138234951729288) (lf 1053954475876499520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696787118) (lf 7453376393276635529224) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 11879456905) (lf 704523) (lf 8781560015069509140550) (lf 11879456905)) (node (lf 105015777091763) (lf 13691699254) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322191048) (lf 1103463281693196296) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089087) (lf 1044931879968833548) (lf 2089087) (lf 2089087))) (node (node (lf 12550660251) (lf 1053952273028038728) (lf 12550660251) (lf 12550660251)) (node (lf 96114251527134608856891438) (lf 864785690750517292) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 140202833862863) (lf 134705745018918) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490073) (lf 7969876226739257507860) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3162463) (lf 7674638258362913259556) (lf 1597579)) (node (lf 100617059360931) (lf 1026930672914726936) (lf 100617059360931) (lf 100617059360931)) (node (lf 98530627489893313900199942) (lf 918839889314185270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 7305586267904576503816) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112710479126669) (lf 9060122648) (lf 1071961177267748926) (lf 112710479126669)) (node (lf 4228243495) (lf 900825489059938368) (lf 4228243495) (lf 4228243495)) (node (lf 8634004080183119200394) (lf 1053954476413370440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 837764092583575563) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 136351925076026) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 565269) (lf 1103475376589717516) (lf 565269) (lf 565269)) (node (lf 1153061708849987774) (lf 8781541968785162420236) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375596055) (lf 136348502523990) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 9150449846254446313516) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 134703463465030) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 6272586621870053474326) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 909828290939273254) (lf 9463472261)) (node (lf 102815948431523) (lf 12215091254) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964805) (lf 1117015865104990262) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690250) (lf 1044926382142177288) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385031) (lf 139647037456408) (lf 999917876880851032) (lf 385031)) (node (lf 4362477613) (lf 139648446742614) (lf 4362477613) (lf 4362477613)) (node (lf 5436465227) (lf 125359359623268) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 6272568601973985820684) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 13690634251) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 136352864600136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973401625) (lf 1103503964429336596) (lf 5973401625) (lf 5973401625)) (node (lf 3285391) (lf 1044917586854330388) (lf 3285391) (lf 3285391))) (node (node (lf 15100780689) (lf 1117021359777448042) (lf 15100780689) (lf 15100780689)) (node (lf 141300197744817) (lf 1144037462198173740) (lf 141300197744817) (lf 141300197744817)) (node (lf 1603336999258325028) (lf 1103512763743715396) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424565) (lf 7674638250666331865110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3473779) (lf 7969786166841337839658) (lf 1122439)) (node (lf 1351106279510458404) (lf 900814493943660588) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128107668906183) (lf 1144026468021420090) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523735143) (lf 909828288926007304) (lf 8523735143) (lf 8523735143))) (node (node (lf 1433759) (lf 139648446742539) (lf 8191246189211708604484) (lf 1433759)) (node (lf 12550856883) (lf 136350985551916) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 1144042956669141078) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 1044925282898968588) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13745439023113) (lf 112162669420602) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 15436873830) (lf 12953559213) (lf 12953559213)) (node (lf 14966939803) (lf 1103490771363348516) (lf 14966939803) (lf 14966939803)) (node (lf 3244301) (lf 7305703368091958116372) (lf 3244301) (lf 3244301))) (node (node (lf 3422904355) (lf 13422362648) (lf 3422904355) (lf 3422904355)) (node (lf 13624713411) (lf 123157785034804) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 134706148212846) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 1044942875756363798) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 999900282681540634) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 123157516566552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 139646433148980) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 7010429355525432049672) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 221195) (lf 94567060045835) (lf 7674737344151785357360) (lf 221195)) (node (lf 8707655931444491223180) (lf 864791194482769974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1486230763019452426) (lf 1026943873228505152) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 24696963152) (lf 1044943974328483848) (lf 24696963152) (lf 24696963152))) (node (node (lf 14027202705) (lf 15436144742) (lf 1044953874094030918) (lf 14027202705)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322158224) (lf 134702523547656) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884563509310) (lf 972878683977744396) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537361549) (lf 13691314262) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405487) (lf 1116987273641361452) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621381278) (lf 1103490771766001706) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 8191246162823429537812) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 891813892295540772) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 15033090072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 1008916279908171830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 1044917586049024008) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552835717) (lf 105557411430411) (lf 127556503666756) (lf 112711552835717)) (node (lf 11879702695) (lf 1116998271174115392) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871749) (lf 1117002666804428872) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 94567060389932) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 12885606464) (lf 12886417590) (lf 12886417590)) (node (lf 65426915254343) (lf 1103496267310956556) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249067233) (lf 1044946173620207628) (lf 17249067233) (lf 17249067233))) (node (node (lf 1564831) (lf 139646433148939) (lf 1564831) (lf 1564831)) (node (lf 9371810785588751483038) (lf 8412616112101741101100) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772459235) (lf 134705074077790) (lf 15772459235) (lf 15772459235)) (node (lf 3326251) (lf 6493992586751244533782) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 127555698212902) (lf 10000375941)) (node (lf 129205167055019) (lf 1671324) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166964745) (lf 9150611981338590085174) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 7305676339897124077576) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81605370723245044590002182) (lf 94568469331979) (lf 130857454469230) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1144050655263965304) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 1117019165116268646) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7674521151578461880332) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 136347495333899) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 15302492260) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 134702523662358) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 6493992585651732906004) (lf 3449251) (lf 3449251))) (node (node (lf 123155906789520) (lf 100066027552792) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953559217) (lf 9371999926323713490988) (lf 12953559217) (lf 12953559217)) (node (lf 125909316706469) (lf 134705745281094) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359031) (lf 891813891356016662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7674728333653995716650) (lf 1122313)) (node (lf 97318390292621) (lf 1053936881274535980) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 1117015865373425722) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076833839) (lf 127555697967112) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 1138740) (lf 1044946177378304068) (lf 1187857)) (node (lf 12550824083) (lf 12885426228) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297862) (lf 1144039664711090276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445854497302812360920) (lf 7674593209172499939340) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1261056275853262856) (lf 1116994970222805003) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (node (lf 14899822746) (lf 1103503965503078436) (lf 14899822746) (lf 14899822746)) (node (lf 3162383) (lf 855785094202769428) (lf 3162383) (lf 3162383))) (node (node (lf 15235063971) (lf 15301640216) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 112163071459380) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 6124949611188743929864) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522881) (lf 7969903249436533407766) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 8781623039076013375510) (lf 90117)) (node (lf 15235113123) (lf 864785690750451736) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1116998268757737524) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 7231754255613330292744) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9740205138888510980100) (lf 3187075) (lf 882806693846089776) (lf 9740205138888510980100)) (node (lf 103915460059277) (lf 105563585773620) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107668971721) (lf 918844288031850560) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203773485263) (lf 1044939576281907208) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957257) (lf 12886007872) (lf 8191327254005001420868) (lf 5435957257)) (node (lf 1387137825643986964) (lf 15301640244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912858317001) (lf 1144042963245973610) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105589) (lf 7969759128750899150860) (lf 2105589) (lf 2105589))) (node (node (lf 10404224882845061103626) (lf 105558888153099) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956063) (lf 136354877866086) (lf 69823350956063) (lf 69823350956063)) (node (lf 1576312102153994270) (lf 134702523793446) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326223) (lf 972878684514615316) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3244369) (lf 7305658340891777351716) (lf 1597573)) (node (lf 56628540137507) (lf 1116994970222805016) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026932878448541828) (lf 139653010145332) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608659657) (lf 7969660047360073564168) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1400971) (lf 10469179403) (lf 1044949474571059248) (lf 1400971)) (node (lf 3288719403) (lf 1144014371380248630) (lf 3288719403) (lf 3288719403)) (node (lf 129206509478091) (lf 9150639008433912496192) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 8781587002582412951560) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 16644104312) (lf 1044953874765119568) (lf 3422740499)) (node (lf 105015642841239) (lf 109963645616186) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 1103496267042521096) (lf 1728659) (lf 1728659)) (node (lf 141304358756543) (lf 7305793435686459179020) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684861581) (lf 136353133035531) (lf 12684861581) (lf 12684861581)) (node (lf 140200686117023) (lf 9150404810258172526636) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321425) (lf 1103490772168654896) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 8191291198819703324692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 7969885242734605287460) (lf 4630585349)) (node (lf 1400875) (lf 125359358771224) (lf 1400875) (lf 1400875)) (node (lf 927851487757353094) (lf 1144026467752984630) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407546245323) (lf 828752500516749320) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7527046286980976582794) (lf 15033491480) (lf 127556637884486) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 1026930676673052744) (lf 16040452267) (lf 16040452267)) (node (lf 130305886822541) (lf 9150611991234194735176) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 3556941829) (lf 1116987274916986924) (lf 3556941829) (lf 3556941829)) (node (lf 16644571321) (lf 136352327729216) (lf 16644571321) (lf 16644571321)) (node (lf 52232641372183) (lf 1103473178103300116) (lf 52232641372183) (lf 52232641372183)) (node (lf 1157564758855778496) (lf 6272568606372032331796) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12819095703) (lf 128657893974122) (lf 12819095703) (lf 12819095703)) (node (lf 21475369022) (lf 1144026467081895980) (lf 21475369022) (lf 21475369022)) (node (lf 15504007331) (lf 1103496270666399806) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 7305658333195195957270) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3441009) (lf 7674737338654227218470) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 15704752234) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101460469257547055112) (lf 9372062982216054931510) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676909) (lf 7305703361494888349704) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 102265051504698) (lf 8191246185913173721150) (lf 1695889)) (node (lf 105564995960976) (lf 109962706092076) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449862223) (lf 125359358771286) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 6272586616372495335436) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 123157517230134) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221082) (lf 1835094) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136354476007624) (lf 134705744887830) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 136349911810072) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 100061329932340) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229124) (lf 1103500669920936016) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 127555698081814) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 7305676349792728727578) (lf 548871)) (node (lf 55528894341157) (lf 1053936877918584856) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 1144024264971190324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 7969624018563054534664) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900799099506311300) (lf 3383707) (lf 127555698294832) (lf 900799099506311300)) (node (lf 130304007577765) (lf 15033663540) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 9150485886046581620800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144045712696983758) (lf 7969876220142187741192) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11879456909) (lf 13422911560) (lf 1071984267817238596) (lf 11879456909)) (node (lf 34638307581975) (lf 17046683700) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912724066449) (lf 9372063008604333998182) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007229) (lf 7305703363693911605260) (lf 2007229) (lf 2007229))) (node (node (lf 10537361555) (lf 109960223178824) (lf 10537361555) (lf 10537361555)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321423) (lf 1103496269055787046) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 7969849205141493235732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3539285) (lf 1044928583044513828) (lf 1597575)) (node (lf 10847144912192639614982) (lf 1026926274868150296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630151028807) (lf 918836590779252790) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093924) (lf 828744803935240200) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1206973497100812292) (lf 196619) (lf 972881985465417790) (lf 1206973497100812292)) (node (lf 3154468903) (lf 1053944577855930426) (lf 3154468903) (lf 3154468903)) (node (lf 13893198019) (lf 123158994157640) (lf 13893198019) (lf 13893198019)) (node (lf 2007267) (lf 1044957168468213768) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 17046790270) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 125356808634426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729157) (lf 1103512759717183496) (lf 729157) (lf 729157)) (node (lf 140203773386943) (lf 7969885229540465754124) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112411) (lf 125351037157387) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866543) (lf 7379562415175108132908) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821457) (lf 134705745100848) (lf 17248821457) (lf 17248821457)) (node (lf 3309863) (lf 1044953870738587668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 855785095410728998) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 1117021358502264856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035941177349128326) (lf 1144014369366655030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 7231871349203642138632) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253963) (lf 128651921014808) (lf 999913478834339920) (lf 253963)) (node (lf 8781505959783715651750) (lf 125358017052772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062962225558880396) (lf 9150639012831959007304) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 10000416900) (lf 100059182432267) (lf 10000416900) (lf 10000416900)) (node (lf 1414164371814629418) (lf 15034024008) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777753) (lf 1103490770289606676) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7453160227091591118868) (lf 3227907) (lf 3227907))) (node (node (lf 15100797085) (lf 1117018059967332363) (lf 15100797085) (lf 15100797085)) (node (lf 106115691389105) (lf 1026943871886327852) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1103500669115629636) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7969759134248457289750) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3359091) (lf 1044949473899970598) (lf 188423)) (node (lf 26941055131661) (lf 819749700650844204) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 900822185827434554) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960551) (lf 855785093397463048) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302663) (lf 125354795368459) (lf 1071984267414585406) (lf 1302663)) (node (lf 3959857203) (lf 125355869110316) (lf 3959857203) (lf 3959857203)) (node (lf 16040730831) (lf 139653010145366) (lf 16040730831) (lf 16040730831)) (node (lf 25233924184) (lf 7969687071156861091852) (lf 25233924184) (lf 25233924184))) (node (node (lf 100065692762246) (lf 900822189115768890) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559227) (lf 16643981398) (lf 12953559227) (lf 12953559227)) (node (lf 136354476007624) (lf 134702523777060) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326217) (lf 828755799856988180) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 12214255640) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1116992771199516724) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041038983332) (lf 134705745428568) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277119) (lf 7305793441184017317910) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 891813891624452122) (lf 286739)) (node (lf 125905692565637) (lf 15032811544) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 15033090100) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 6124985639985762959368) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 109960827576452) (lf 3539327) (lf 7674728336952530599984) (lf 109960827576452)) (node (lf 130303739076749) (lf 136349911810100) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 1144026468424073280) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712428351662) (lf 7674737322161552801800) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14026940553) (lf 1835143) (lf 7969930297422576746566) (lf 14026940553)) (node (lf 101717107957927) (lf 12214517814) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265082710607389065360) (lf 1103472077786349576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438225983) (lf 855785093665898508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12550627475) (lf 1117002667811340360) (lf 12550627475) (lf 12550627475)) (node (lf 96114251527134608588390430) (lf 900814488306352172) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862815) (lf 1103512761730449446) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162395) (lf 1044942875622146068) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3211615) (lf 7969786163542802956324) (lf 1335443)) (node (lf 127005338427555) (lf 1053952271081603096) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 1008911881861595190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 7674521149379438624776) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112711552868493) (lf 100064618266648) (lf 891820490707484740) (lf 112711552868493)) (node (lf 7449468967) (lf 112163072213056) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 1117004871196672072) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 6124985642184786214924) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 837764098019508268) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 139650460008506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257321074708) (lf 1103478675124649996) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1153061708313116862) (lf 7674755338759085572108) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6375858207) (lf 136347495612427) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 9371810775139363586092) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181475939) (lf 134703731900490) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 828747003898052630) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 936849888703545382) (lf 10000343173)) (node (lf 129204227498147) (lf 12483526714) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 1144037462869262390) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690218) (lf 6494019600652427411464) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 385055) (lf 1278087) (lf 127557845844056) (lf 385055)) (node (lf 4362477585) (lf 126458870857830) (lf 4362477585) (lf 4362477585)) (node (lf 5436465223) (lf 128657894506602) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 6493929530858903093260) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238247673875) (lf 9060401204) (lf 30238247673875) (lf 30238247673875)) (node (lf 11584834533905444192282) (lf 139651399532616) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882121) (lf 134705744871444) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 8781325800401094754324) (lf 3293443) (lf 3293443))) (node (node (lf 15101075613) (lf 1144050653250650123) (lf 15101075613) (lf 15101075613)) (node (lf 17248559295) (lf 8486529189186280128556) (lf 17248559295) (lf 17248559295)) (node (lf 1603336999258325028) (lf 1103496271203270726) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 7969786155846221561878) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1044931881982099498) (lf 1237127)) (node (lf 1351106279510458380) (lf 112161730035756) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119310502125705) (lf 123157785264186) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927727) (lf 936849886690279432) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695903) (lf 11543830572) (lf 1044943978355015748) (lf 1695903)) (node (lf 12282388643) (lf 139649520484396) (lf 12282388643) (lf 12282388643)) (node (lf 14966972615) (lf 1035953273654001764) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185273) (lf 828753600296828940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48929945346069) (lf 102260353220619) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559197) (lf 15705309290) (lf 12953559197) (lf 12953559197)) (node (lf 14161633435) (lf 1103492970386636836) (lf 14161633435) (lf 14161633435)) (node (lf 3260685) (lf 7674638249566820237332) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1671192) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1053944574500094004) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 5460866824533992112136) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408193) (lf 7674737329858134196246) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 127555698114586) (lf 1106053)) (node (lf 125355399856260) (lf 1026920777309929496) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026932878649893058) (lf 125359358771252) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076843046387410583718) (lf 7231790284410349322248) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 352267) (lf 100064618266635) (lf 7969885249331675054128) (lf 352267)) (node (lf 8707709976289488486540) (lf 900819991501799478) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1486246156383641610) (lf 1035951072483262528) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 24696963120) (lf 8781541966586139164680) (lf 24696963120) (lf 24696963120))) (node (node (lf 1204243) (lf 15435874315) (lf 8781623065464292442182) (lf 1204243)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229187940496) (lf 1103486371437723656) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1720444884026638398) (lf 999900281742016524) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12684861595) (lf 13690912779) (lf 12684861595) (lf 12684861595)) (node (lf 106115691405471) (lf 1144008871808237612) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179345) (lf 1103500667370799146) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 1044943975133790228) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3514795) (lf 936849888569327652) (lf 1089541)) (node (lf 1035923583015338118) (lf 126450683002904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113812943986883) (lf 8412616117599299239990) (lf 113812943986883) (lf 113812943986883)) (node (lf 1630363545429098570) (lf 7305604282303086018568) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 109960223064088) (lf 1071964475802632260) (lf 112711552966797)) (node (lf 12819243183) (lf 1144019868938387520) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 1144024264971305032) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1026915282100977708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 15033958464) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106488855) (lf 134705744805900) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067201) (lf 8781559983183671934988) (lf 17249067201) (lf 17249067201))) (node (node (lf 1826975) (lf 125359359058020) (lf 1826975) (lf 1826975)) (node (lf 9371810785588483047582) (lf 9150485875051465343020) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789635) (lf 16443572408) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 7305649325995941199894) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 1071957877524906022) (lf 11074117765)) (node (lf 129205167022243) (lf 1278038) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852101) (lf 9371972910223507357750) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 7969759126551875895304) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187979) (lf 10470088756) (lf 7305793463174249873470) (lf 1187979)) (node (lf 864788446912544912) (lf 11543150636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989323) (lf 1144040762880540774) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 7969669056758351577100) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 139646432870411) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 15436709990) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 1103489670912180246) (lf 5973286937) (lf 5973286937)) (node (lf 3482023) (lf 828752501322055700) (lf 3482023) (lf 3482023))) (node (node (lf 123158188507292) (lf 109961632350232) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953526449) (lf 9372062976718496792620) (lf 12953526449) (lf 12953526449)) (node (lf 130307766132933) (lf 1103512763877933126) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 909828289865531414) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 7969876238833885413418) (lf 40133852209157)) (node (lf 130304007577771) (lf 1116987276057837612) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 1144037463137697850) (lf 114912455598217) (lf 114912455598217)) (node (lf 110621361574202983892762670) (lf 1071957875511640072) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1140957193) (lf 12214919222) (lf 7969930296323065118788) (lf 1140957193)) (node (lf 837769598262853778) (lf 13422362676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1712209) (lf 1053968771675144294) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360888) (lf 8191102043237306908684) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1261056275853246472) (lf 1144016568389681163) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738356244535) (lf 128658162139236) (lf 35738356244535) (lf 35738356244535)) (node (lf 14094516378) (lf 134705745002532) (lf 14094516378) (lf 14094516378)) (node (lf 3211535) (lf 882806691967041556) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 15435874328) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 105558888153140) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 6272523563778688778248) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 1044946174291296278) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 1071984264730230806) (lf 155653)) (node (lf 8338730055520019054755) (lf 900814488306286616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778560579) (lf 1144019866924613684) (lf 6778560579) (lf 6778560579)) (node (lf 135805324288199) (lf 7305541231908302716936) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9740205143286557491204) (lf 3219847) (lf 891813893100847152) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 109961632350260) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013001) (lf 900825484362317888) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773485231) (lf 7305793433487435923464) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5436219409) (lf 12885426187) (lf 1044953873959813188) (lf 5436219409)) (node (lf 169328347742228) (lf 15435874356) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573325) (lf 1144050659827368056) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105581) (lf 8191120057635816423436) (lf 2105581) (lf 2105581))) (node (node (lf 102815008792731) (lf 1026926274868150283) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 139653412798566) (lf 34638576148527) (lf 34638576148527)) (node (lf 1576329145188204574) (lf 1103489671985922086) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3162391) (lf 999900282278887444) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138823) (lf 3342673) (lf 7674593222366639472676) (lf 1138823)) (node (lf 56628540203047) (lf 112163071459352) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 1144039658134208564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835915977) (lf 8191020976244990836744) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 10470121496) (lf 882809992917844030) (lf 1663115)) (node (lf 3288719399) (lf 864793393506025530) (lf 3288719399) (lf 3288719399)) (node (lf 13758980291) (lf 9371999937318829768768) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 8191327221019652587528) (lf 811059) (lf 811059))) (node (node (lf 5570224147) (lf 16643981323) (lf 8781623070961850581072) (lf 5570224147)) (node (lf 105015642742935) (lf 13691732026) (lf 105015642742935) (lf 105015642742935)) (node (lf 729171) (lf 1103500665089097736) (lf 729171) (lf 729171)) (node (lf 140204310388959) (lf 7969876222341210996748) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 846763051944411276) (lf 139651667968007) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911309487) (lf 9371765739143089799212) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821471) (lf 1103492971191943216) (lf 17248821471) (lf 17248821471)) (node (lf 3211559) (lf 1044949472692011028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 7969930278730879074340) (lf 1409392645)) (node (lf 58827831877675) (lf 136354475212824) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486430125394151096454) (lf 123157516828726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245291) (lf 7231862342004387381256) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 139275) (lf 125353386082328) (lf 1071965575314260038) (lf 139275)) (node (lf 12819226791) (lf 1053952274437324872) (lf 12819226791) (lf 12819226791)) (node (lf 1062963875027697860) (lf 8634112164368642523208) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523817079) (lf 7969660049559096819724) (lf 8523817079) (lf 8523817079))) (node (node (lf 85771907383428) (lf 1144008871808172043) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 139650862661696) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 1103478675661520916) (lf 65427317907479) (lf 65427317907479)) (node (lf 3187075) (lf 828744804740546580) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 136354475368568) (lf 14966579351) (lf 14966579351)) (node (lf 21475369008) (lf 123156845740076) (lf 21475369008) (lf 21475369008)) (node (lf 15772442819) (lf 134705745215550) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 7674593214670058078230) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7969885243834116915238) (lf 7231862348606289805445)) (node (lf 8633913991695749628042) (lf 16644276344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614661) (lf 918839889582620730) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 7674638242969750470664) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 13691486219) (lf 1044943977952362558) (lf 1302667)) (node (lf 105564995944592) (lf 13691617324) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027448523) (lf 126458870415446) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 7231817308207136849932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615985488019) (lf 1026920777309929483) (lf 100615985488019) (lf 100615985488019)) (node (lf 855787295844155546) (lf 15301640278) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15034163400) (lf 1103473179177041956) (lf 15034163400) (lf 15034163400)) (node (lf 3227913) (lf 7305658332095684329492) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 139648446742552) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 123157516566580) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 134705745363024) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 7305766419586253045782) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 7453250302382673575962) (lf 155659)) (node (lf 10773132750418740527108) (lf 1116987273641295896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342723) (lf 15034056756) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 1044912088490803208) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 900799099506311300) (lf 3408255) (lf 1071957878195994672) (lf 900799099506311300)) (node (lf 103915728511117) (lf 125354795368500) (lf 103915728511117) (lf 103915728511117)) (node (lf 7969930299079227113608) (lf 123158994092096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144045712696983726) (lf 1044942874816839688) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026940557) (lf 1671303) (lf 7969903275824812474438) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 102266795671606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 9372063010803357253738) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941693) (lf 7453277316283856453644) (lf 1941693) (lf 1941693))) (node (node (lf 12550643867) (lf 123158725189704) (lf 12550643867) (lf 12550643867)) (node (lf 69823216672799) (lf 819749693805723692) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114603743) (lf 1103500667102363686) (lf 17114603743) (lf 17114603743)) (node (lf 3293463) (lf 7305793440084505690132) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3359063) (lf 828759099465662500) (lf 1204363)) (node (lf 10847144912193109417990) (lf 1116998268757737496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687899719) (lf 1008908583326662710) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541542600) (lf 7010438362724686807048) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887652990688889487364) (lf 94567060045848) (lf 999903583229689918) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 1116994972639232058) (lf 4228243499) (lf 4228243499)) (node (lf 15772278987) (lf 1026932878649098312) (lf 15772278987) (lf 15772278987)) (node (lf 2007251) (lf 5534689831825006821388) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 94561490010123) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 126456320278586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729109) (lf 1103463281961631756) (lf 729109) (lf 729109)) (node (lf 1153061708850118878) (lf 8191246158425383026700) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375596059) (lf 128651921014870) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866527) (lf 918839888643096620) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564909264) (lf 1103512762401538096) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326247) (lf 8781623037976501747732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 882806693175001126) (lf 4630683653)) (node (lf 102816082665643) (lf 11544002604) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 1026943872557416502) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 7305658325498614562824) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 128649974185995) (lf 127557308973136) (lf 385035)) (node (lf 1450033) (lf 128656551936106) (lf 1450033) (lf 1450033)) (node (lf 1062963875027648652) (lf 9371999941716876279880) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800679) (lf 6051207673089068548108) (lf 8523800679) (lf 8523800679))) (node (node (lf 85771907383428) (lf 102258474123275) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414164371814629402) (lf 125357748158536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973401673) (lf 1103496267847827476) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 7674521155976508391444) (lf 3252619) (lf 3252619))) (node (node (lf 15101075615) (lf 1144039658134208523) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 1053965469650599980) (lf 12953575609) (lf 12953575609)) (node (lf 195719848542276) (lf 1103503967650562116) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375413) (lf 828759098526138390) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3391859) (lf 1044953871946547238) (lf 319495)) (node (lf 24741897609229) (lf 837764099160358956) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013063) (lf 1053954475473846330) (lf 119311039013063) (lf 119311039013063)) (node (lf 8523735147) (lf 882806691161735176) (lf 8523735147) (lf 8523735147))) (node (node (lf 1433735) (lf 128653330300939) (lf 7674737355146901635140) (lf 1433735)) (node (lf 3557187603) (lf 126455380754476) (lf 3557187603) (lf 3557187603)) (node (lf 13893198023) (lf 1117019159478976598) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 8781343810401557757964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100066162565254) (lf 112162668756999) (lf 100066162565254) (lf 100066162565254)) (node (lf 12685107373) (lf 17046683734) (lf 12685107373) (lf 12685107373)) (node (lf 14967005387) (lf 1103486373316771876) (lf 14967005387) (lf 14967005387)) (node (lf 3178765) (lf 7969759133148945661972) (lf 3178765) (lf 3178765))) (node (node (lf 3422871587) (lf 12482723864) (lf 3422871587) (lf 3422871587)) (node (lf 6644359235) (lf 1144014369366392884) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1103512765085892696) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 7674728322658879438870) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 936849887898239002) (lf 548883)) (node (lf 94569074278532) (lf 837769590141796376) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713432342661) (lf 125351037157428) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266394310) (lf 6493920521460625080328) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 9059893259) (lf 7969876242132420296752) (lf 1138699)) (node (lf 6936768500368374268044) (lf 139648446742580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 123158187917376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9372022478413690945710) (lf 7969885227341442498568) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1450129) (lf 15301927012) (lf 1044949476047454278) (lf 1450129)) (node (lf 101717107957911) (lf 15033876534) (lf 101717107957911) (lf 101717107957911)) (node (lf 941365585509941392) (lf 1103473177297993736) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563640414) (lf 891813890684928012) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6862900449933387776138) (lf 1117002668079775816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251522628260181950494) (lf 112161729183788) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587343) (lf 1103478677137915946) (lf 17114587343) (lf 17114587343)) (node (lf 3195163) (lf 7674737328758622568468) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3277151) (lf 1044931881579446308) (lf 1597587)) (node (lf 127005875298467) (lf 1117002666804314136) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 918844287360761910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 7969669054559328321544) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 102258473893899) (lf 936856486981271620) (lf 95118293049477)) (node (lf 7449600047) (lf 123158188490816) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323595) (lf 123158724788296) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 864785695783780396) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775721031) (lf 134702523580428) (lf 52232775721031) (lf 52232775721031)) (node (lf 1148553160883421374) (lf 7969903243938975268876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302683) (lf 136348770959446) (lf 1302683) (lf 1302683)) (node (lf 9371810785588751548590) (lf 918844286689673260) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7181492323) (lf 134704134553680) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 7305604289999667413014) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 972878685722574886) (lf 11074084997)) (node (lf 129205167038635) (lf 12886179904) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852103) (lf 8486529194683838267446) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458493610) (lf 828755799051681800) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647199) (lf 1277963) (lf 1071975470918910040) (lf 647199)) (node (lf 11215908654132681342992) (lf 1117018062383415396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 136354475901048) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 828744804203675660) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 125351036878859) (lf 30238650343447) (lf 30238650343447)) (node (lf 105016045559979) (lf 1671254) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106505241) (lf 1103512760522489876) (lf 48934106505241) (lf 48934106505241)) (node (lf 3318163) (lf 828747003763834900) (lf 3318163) (lf 3318163))) (node (node (lf 15101075601) (lf 1277976) (lf 15101075601) (lf 15101075601)) (node (lf 106115557171377) (lf 8634103141776224976940) (lf 106115557171377) (lf 106115557171377)) (node (lf 195719848296484) (lf 1103500669249847366) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506485) (lf 1044931880639922198) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3375481) (lf 972878685991010346) (lf 1368199)) (node (lf 1351104630041640972) (lf 123156846313516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128106595147913) (lf 1026943872825851962) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735119) (lf 972878683709308936) (lf 8523735119) (lf 8523735119))) (node (node (lf 1695919) (lf 11543863340) (lf 7674755369545411149892) (lf 1695919)) (node (lf 12282388627) (lf 12214255668) (lf 12282388627) (lf 12282388627)) (node (lf 16040714439) (lf 1053967672163516516) (lf 16040714439) (lf 16040714439)) (node (lf 141303956054201) (lf 7305658327697637818380) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945346057) (lf 1026922976333217803) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 16644833400) (lf 12684992669) (lf 12684992669)) (node (lf 14899888330) (lf 1103496268921569316) (lf 14899888330) (lf 14899888330)) (node (lf 3293453) (lf 7969786154746709934100) (lf 3293453) (lf 3293453))) (node (node (lf 11476967587) (lf 704536) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1144016568389681204) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 5682227753418909384712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440961) (lf 7969885235038023893014) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 7305793443383040573466) (lf 1138821)) (node (lf 1026915284114751620) (lf 1116992771199516696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 918844288368394372) (lf 126458870415412) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266164902) (lf 7305577260705321746440) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 614411) (lf 13691314187) (lf 1044943977012838448) (lf 614411)) (node (lf 8707709974640019669132) (lf 112162401124406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328513094792527882) (lf 1053965470992777280) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317522141232) (lf 7969903241739952013320) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1543675923) (lf 15436177510) (lf 1044957172628963398) (lf 1543675923)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 1103489669972656136) (lf 1728595) (lf 1728595)) (node (lf 141304358953183) (lf 127555697999884) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 103914386186381) (lf 15034056843) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117051) (lf 7084369473998944649260) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345490649) (lf 134705745051690) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 7674755343157132083220) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3375461) (lf 972878685588357156) (lf 872488965)) (node (lf 1035927981061849222) (lf 128649974693912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520195) (lf 9150485880549023481910) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098538) (lf 7969687068957837836296) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 13691314200) (lf 936857586492899398) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 112163609083976) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323589) (lf 1026943873765376072) (lf 130306155323589) (lf 130306155323589)) (node (lf 1108019663920054450) (lf 7231790286609372577804) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 125357211287616) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232641470535) (lf 1103512759985618956) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018081) (lf 7969930265536739541004) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 125359358771211) (lf 10671579287) (lf 10671579287)) (node (lf 9371806279240076607646) (lf 123158993928236) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789603) (lf 134706147819630) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 7674584207470803320854) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 7305793449980110340134) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 1835164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 9371981917422762115126) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 1044928581165465608) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187975) (lf 10470121524) (lf 7969876249829001691198) (lf 1187975)) (node (lf 105564995961004) (lf 100067101294636) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449731147) (lf 1117021364139524202) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 1044917586317459468) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 900819990092513334) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 15705145450) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 1103490770423824406) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880251736208) (lf 125354795368472) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 141300197695665) (lf 864791188308672564) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132901) (lf 1103496271471706186) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 936849887629803542) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 7969885246033140170794) (lf 40133852274697)) (node (lf 103915460059301) (lf 1144008873822109740) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668906181) (lf 9371972912422530613306) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203773485287) (lf 7231979435594699227144) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288473613) (lf 12214255627) (lf 8191291225207982391364) (lf 3288473613)) (node (lf 29140480991253) (lf 1671220) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 1117019166458445926) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302812229816) (lf 828755799320117260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 900825487650652224) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 136354743648356) (lf 35738356244511) (lf 35738356244511)) (node (lf 122059885199514) (lf 1103512761596231716) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244303) (lf 891813891221798932) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 15704342552) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 123158187737140) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 6493884492663606050824) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178821) (lf 7969930271034297679894) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 828753601236353050) (lf 286725)) (node (lf 1351717) (lf 94563771711512) (lf 1351717) (lf 1351717)) (node (lf 6778593349) (lf 109956934729780) (lf 6778593349) (lf 6778593349)) (node (lf 135805324288167) (lf 7453115184498247565320) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9740205143287027277830) (lf 3416479) (lf 936849889374634032) (lf 9740205143287027277830)) (node (lf 103915728511141) (lf 13691486260) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 8412616123096857378880) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452495) (lf 7453367386077380771848) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731940489) (lf 12886040640) (lf 8781623064364780814404) (lf 9731940489)) (node (lf 1499191) (lf 15704342580) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 9150621013826612281444) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 1044928581433901068) (lf 2105533) (lf 2105533))) (node (node (lf 10671595675) (lf 1116998268757737483) (lf 10671595675) (lf 10671595675)) (node (lf 69823216705591) (lf 136355146301546) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382309134366) (lf 1103490771497566246) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211543) (lf 127555698065428) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3473749) (lf 828755800930730020) (lf 1204359)) (node (lf 10846928735012479320070) (lf 105558888153112) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 1117021358502264884) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1044916486537379848) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 196615) (lf 891817192172601406) (lf 1155085)) (node (lf 4228259887) (lf 112162669559866) (lf 4228259887) (lf 4228259887)) (node (lf 129206375243971) (lf 9372062987713613070400) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 1044953869933281288) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422773267) (lf 17046757502) (lf 1044957173300052048) (lf 3422773267)) (node (lf 135802505322663) (lf 12482953274) (lf 135802505322663) (lf 135802505322663)) (node (lf 680005) (lf 1103503963624030216) (lf 680005) (lf 680005)) (node (lf 140204310388927) (lf 7453376395475658784780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 15033491542) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 8633913990591875072044) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272273) (lf 1103496269726875696) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 8781587009179482718228) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 828755801064947750) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1144039658134208536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035937878814244998) (lf 1026920777310191670) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307900137643) (lf 7969732104954111623176) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253969) (lf 125351036649483) (lf 127556906319946) (lf 253969)) (node (lf 16040452263) (lf 1117002669220626504) (lf 16040452263) (lf 16040452263)) (node (lf 936861435992506508) (lf 9150620998433449492552) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1144008872681259052) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115755) (lf 13691846728) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215151126) (lf 134702523645972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 7010438369321756573716) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 139653010145291) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421881) (lf 1116987273641639980) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 1103490773510832196) (lf 15772442787) (lf 15772442787)) (node (lf 3211569) (lf 1044926383081701398) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1044943976341749798) (lf 1105927)) (node (lf 1417261) (lf 17046929534) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1008911882130030650) (lf 119310502125765) (lf 119310502125765)) (node (lf 1067481769849749676) (lf 7969786148149640167432) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433739) (lf 10470088790) (lf 7969930293024530235454) (lf 1433739)) (node (lf 1466419) (lf 11543429164) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 128657893703766) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 7305604284502109274124) (lf 25233924214) (lf 25233924214))) (node (node (lf 819742003734659206) (lf 1116992771199516683) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846779546229620890) (lf 15435874390) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16644833497) (lf 1103475378200330276) (lf 16644833497) (lf 16644833497)) (node (lf 3260681) (lf 7674593213570546450452) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 11543085080) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1026920777309929524) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 1103512764549021776) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 7969849206241004863510) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 7674611231267590848538) (lf 286731)) (node (lf 10773348923200854310916) (lf 1144008871808172056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 136353133035572) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 5534689829625983565832) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 109960357789828) (lf 3441023) (lf 7305766433879904206896) (lf 109960357789828)) (node (lf 130304007577741) (lf 126454307012660) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 1035940077366984768) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1076488969238724782) (lf 8781532959386884407304) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187977) (lf 1106006) (lf 1044946177512521798) (lf 1187977)) (node (lf 11437512784544503578646) (lf 105565330604086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085524113) (lf 1103458883646619656) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753864851644) (lf 7969786150348663422988) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10671579283) (lf 1026930675263766600) (lf 10671579283) (lf 10671579283)) (node (lf 96111964126363120197550110) (lf 837764092583641132) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 1103503965637296166) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 7674728321559367811092) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3408215) (lf 7305703376888051138596) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 109956934729752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687883331) (lf 8412553067204515938358) (lf 56630687883331) (lf 56630687883331)) (node (lf 1117020816129425608) (lf 7231799291609604079624) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293082253) (lf 94560952975371) (lf 127556101013566) (lf 95118293082253)) (node (lf 7449468971) (lf 1144016570403504186) (lf 7449468971) (lf 7449468971)) (node (lf 15772246211) (lf 1035940077903855688) (lf 15772246211) (lf 15772246211)) (node (lf 2007219) (lf 5682263784414951669772) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 128655343566906) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973254165) (lf 1103472078054785036) (lf 5973254165) (lf 5973254165)) (node (lf 1153061708850118846) (lf 1044943974596919308) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228112407) (lf 128649974693899) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 8633941012189639344172) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 134703329247300) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 1044957169273520148) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 891813892429758502) (lf 4630814725)) (node (lf 129204361732267) (lf 1278004) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453701) (lf 1053965470321688630) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 7969741112153366380552) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647179) (lf 136348502523928) (lf 1071971072872398928) (lf 647179)) (node (lf 4362477615) (lf 136353133330552) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 15034056790) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 6124994649384040972300) (lf 8523800663) (lf 8523800663))) (node (node (lf 10470203524) (lf 105557411659787) (lf 10470203524) (lf 10470203524)) (node (lf 1414164371814563866) (lf 128656283091016) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120901719) (lf 1103500665894404116) (lf 8120901719) (lf 8120901719)) (node (lf 3260675) (lf 7969669061156398088212) (lf 3260675) (lf 3260675))) (node (node (lf 12953297041) (lf 1117021358502264843) (lf 12953297041) (lf 12953297041)) (node (lf 12953575601) (lf 1117015864433901612) (lf 12953575601) (lf 12953575601)) (node (lf 195719848542244) (lf 134705745264708) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391797) (lf 7305703369191469744150) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3424627) (lf 828759099868315690) (lf 581639)) (node (lf 26941055082509) (lf 864785696924631084) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 1117004870257147962) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960527) (lf 891813890416492552) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695879) (lf 128653330571370) (lf 7969885260326791331908) (lf 1695879)) (node (lf 3959873587) (lf 128654404042796) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 1144040757645852758) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 7969732107153134878732) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 819742003734659206) (lf 112162668757003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107357) (lf 15302656100) (lf 12685107357) (lf 12685107357)) (node (lf 14967005339) (lf 1103489671851704356) (lf 14967005339) (lf 14967005339)) (node (lf 3195149) (lf 828759098391920660) (lf 3195149) (lf 3195149))) (node (node (lf 6644097059) (lf 12885426200) (lf 6644097059) (lf 6644097059)) (node (lf 13356277955) (lf 112162668757044) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 134705745477726) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 7969876227838769135638) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 972878684917268506) (lf 548899)) (node (lf 125355869642914) (lf 100061329932312) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907571875973) (lf 136347495612468) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394278) (lf 828743704423596040) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 1105931) (lf 1044942877501194288) (lf 106507)) (node (lf 8707709976289488486564) (lf 837769596718497846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1116998268757917760) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 8191246156226359771144) (lf 7449747505) (lf 7449747505))) (node (node (lf 1712273) (lf 15301640203) (lf 8191327255104513048646) (lf 1712273)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322190992) (lf 1103478674856214536) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640382) (lf 936849886958714892) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10537361557) (lf 1144024265575612488) (lf 10537361557) (lf 10537361557)) (node (lf 106115691405495) (lf 1035922479140732972) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114587295) (lf 134702523826218) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 7969885233938512265236) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3318163) (lf 882806693040783396) (lf 1597603)) (node (lf 127005875364007) (lf 15034056728) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 900819986804178998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 8191029983444245594120) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 105562176487448) (lf 972885284000301124) (lf 112710479093893)) (node (lf 11879702699) (lf 1035933477881299008) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 1053952271081717832) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 112161729118219) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 13691781184) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232775720983) (lf 1103490769752735756) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249067257) (lf 8191264172823892541452) (lf 17249067257) (lf 17249067257))) (node (node (lf 1302679) (lf 139647037456470) (lf 1302679) (lf 1302679)) (node (lf 9371810785588751548574) (lf 900814489246040108) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15504023779) (lf 134704671424600) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 6272631657866327261206) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3260783) (lf 999900283486847014) (lf 13221568645)) (node (lf 102816082649251) (lf 13423050824) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453641) (lf 8634103147273783115830) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062978719843958954) (lf 7231889363602151653384) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647215) (lf 1278091) (lf 127558248497246) (lf 647215)) (node (lf 106114751783085) (lf 1117021360918298730) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747535) (lf 139653010784382) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 7305586270103599759372) (lf 17114800375) (lf 17114800375))) (node (node (lf 47830836387863) (lf 136348502523956) (lf 47830836387863) (lf 47830836387863)) (node (lf 105016045559963) (lf 1835212) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882073) (lf 1103472078725873686) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 6272631656766815633428) (lf 3350935) (lf 3350935))) (node (node (lf 105563720745104) (lf 94568469331992) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953559225) (lf 9150638997438796218412) (lf 12953559225) (lf 12953559225)) (node (lf 128108474425541) (lf 1103503967784779846) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522869) (lf 855785094336987158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3408249) (lf 127555698245674) (lf 1630343)) (node (lf 97318390292645) (lf 1035922482765021228) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013061) (lf 1053965470590124090) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324327) (lf 999900281473581064) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 425995) (lf 7969903274725300846660) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 12482723892) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 1117018066946818148) (lf 16040845519) (lf 16040845519)) (node (lf 136904835801273) (lf 7453232280287582666764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48929945329673) (lf 1053944574500093963) (lf 48929945329673) (lf 48929945329673)) (node (lf 864795044787617948) (lf 17047486590) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14899888282) (lf 1103500666968145956) (lf 14899888282) (lf 14899888282)) (node (lf 3326221) (lf 1044931880505704468) (lf 3326221) (lf 3326221))) (node (node (lf 12013838499) (lf 1835032) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 900825483422728244) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 6051162634893771505672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473729) (lf 1044943975268007958) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7969885237237047148570) (lf 1204357)) (node (lf 125355869642884) (lf 102260353220632) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412634141899923931268) (lf 128657893703732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 7453151213295266594824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 9060401163) (lf 8781541988576371720240) (lf 1155211)) (node (lf 8707709976289488437388) (lf 123157517402166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813212455107) (lf 1117015865776078912) (lf 113813212455107) (lf 113813212455107)) (node (lf 24696717360) (lf 7969930263337716285448) (lf 24696717360) (lf 24696717360))) (node (node (lf 1812111379) (lf 15704342539) (lf 1071984267951456326) (lf 1812111379)) (node (lf 135802102669463) (lf 139650191573046) (lf 135802102669463) (lf 135802102669463)) (node (lf 712787) (lf 1103490769484300296) (lf 712787) (lf 712787)) (node (lf 141304358887647) (lf 7305766414088694906892) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10537312397) (lf 125358016593931) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117047) (lf 918834391084875820) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321433) (lf 134702523875376) (lf 15101321433) (lf 15101321433)) (node (lf 3227941) (lf 7969903248337021779988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 127555698196516) (lf 1409359877)) (node (lf 1035927981531652230) (lf 136347495612440) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 123158994010166) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545428901930) (lf 6272631650169745866760) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7526974222789667537028) (lf 13690404875) (lf 972886383511928902) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 109961632464968) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 1053965471529648200) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 7305577262904345001996) (lf 2040053) (lf 2040053))) (node (node (lf 1677893637) (lf 1053936877918584843) (lf 1677893637) (lf 1677893637)) (node (lf 16644513974) (lf 126456722931776) (lf 16644513974) (lf 16644513974)) (node (lf 52232641470487) (lf 1103464382010146836) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018049) (lf 1044957168736649228) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 125359359090788) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 1053954474534322220) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 1103489673596534846) (lf 15772475619) (lf 15772475619)) (node (lf 3440941) (lf 7969732112650693017622) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 7674728331454972461094) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 15302099044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 9150639002936354357302) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 828759097586614280) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302673) (lf 100066028249142) (lf 1044942878440718398) (lf 1302673)) (node (lf 97318457409680) (lf 102266124582956) (lf 97318457409680) (lf 97318457409680)) (node (lf 6375989319) (lf 1144042961903796330) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 8781325796003048243212) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546404981246148614) (lf 100064618528822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 102816351084699) (lf 16644669560) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 1103496267982045206) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 1044925283435839508) (lf 3383707) (lf 3383707))) (node (node (lf 123158188507280) (lf 126454307012632) (lf 123158188507280) (lf 123158188507280)) (node (lf 17248559289) (lf 900819985864507444) (lf 17248559289) (lf 17248559289)) (node (lf 128108474179749) (lf 134705745313866) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 972878684648833046) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 7969930282029413957674) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 100066027552820) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 9150639005135377612858) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411994831) (lf 7305766411889671651336) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 12482723851) (lf 1044949475913236548) (lf 5435957261)) (node (lf 169328347856932) (lf 704564) (lf 169328347856932) (lf 169328347856932)) (node (lf 5436416017) (lf 1144040764222718054) (lf 5436416017) (lf 5436416017)) (node (lf 9187586568371679461560) (lf 7305676342096147333132) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10404224882845061103626) (lf 112163071459339) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956091) (lf 139653278580836) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1103475378334548006) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 909828289731313684) (lf 3260687) (lf 3260687))) (node (node (lf 15235080355) (lf 16643981336) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1026926274868150324) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 828739306377019400) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227973) (lf 1044949472826228758) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p39245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e23a6c0690e994a463bc80d8a3cf479c114528f81e21a42946c6f7067921b6443886d0d4d1dd63ba87aaa5170dfc58652898b4e11b428c528780be0512905c06924154a163b287c8810f01a4043520b808201fa1c9c1a701be03c43898393077e0b8a8f9c069241620dc3d582270026001c8f9520b80d21da43c6920aa3fb47f411647eb90b21faa941c0f105c54a0613382da8e93006406c87490e8d1ede41b87b682d701cc0b5527f80e607140b4527780e604a493b47ff90e61ffa93ec21b24f707d414d527980e649de0db8168901f1fbc407527587960b8a939c129029507860cf81e0a4e349048e6d1cd24711e8e3d180d8a4df016c13f926d83ea08523bdc77b01b11d461a4817f81b21d440bf526b87b60d0a934d24b078948be02f922ea4cf01a407d80a9010249963b28770848f0d2412351df80ea477a931c2bb0771496e078925aa4c3026c12347cf910e1f3a92fc37f0781497644687e1910e1f8292dc0df05c5014e038805323ad4966920925785d6473a92ac11505c5494e41287ef0eed110e03b84e707de110a928c05f02951dd641b8774a49f0454926c2b905c5486e04f810b0512486a925c8790fe92a4654889e182822782924c88124811d4e41b8752a48f0ae411c524590b21dfa921c073025205aa8efc2b923bd490636286e6a37f11bc28a47dfa37e1f7a43cc87b10f148fe2ae89fc8f031e0406c523d85d60c0291dc3c12387470c3ef523985d60bfa91bc1bf077948d617783870699478608491e09113222c44491d0a4671f7c44588750dcd48c627580f68eaf041c3ab522f83e60852916c0e30d2147a603981c323d119d604d866d0cea48ae12480d90e921ec23d7c8830f5d023e02a808ea45307ac2f8822e8f4f21cc3d3476590e61d920b6c07302d94876036921ca44f01ac06c91ff02c5489644587dea447045c2d381dea4434734373521f80a6022a90ec03f00fd1f3e3e782fe8edf22143b751ef8d4e47bc41e521b80b602f2907c09b00da07ac907824924331e9490bc8850f6147f68fe87a6a3f301b490747a38ef2220c3b64757813e014405e4755901e03643ab87828e8b1e8c3d587450eaa1d8440691f890131df406c474d81b21de43be87450e9a1d8440491f9a3f2020a90ac0d908661df4909c873101148463d588371019483e0f58228a41b0fac2a18438a41701fc002815aa41301548b7520781520b543b787c7910a1f1a902c0a52407139407b51fba3f60362900c8730f1147fe3c491fd90e61df28fdc77f230e056a3e5c7550f9547e60048432a3c3027c0cf91e08f0b220c3c251e380fe03648f187608f3321643cc51f1a3e21e8a8fbc1a902b547d644187a28f2b22143ca4805910620123a8c7950e9322143bd400b83021e543cc87490ea21dec40c80d9001612623d4c3cf0771022608380888f171e2c42c87a8a3e7056c03f878523e3220c3b051ef911621aa10fc0a3043d47b63aa87aaa3d72234428c88710a147a618c8166a3cf1eac06c87550f01087e1608260842f085c010821ea3cb07ac11347c585aa03643e291e391061de28f0c0590179477e0f9823890cb01d416281f304751d6e3ad8864a3bb1b143af8716a3b701dc1f78446a3b3008c01b8214a2af015c8ab51d7821e022289ec4fb09890ede362913c876b0edc07883b4a3ab03cc1dc51b9a3721f7a0ffc1fd03fe1af23afc75f1111474e05884cca3a31b1438c51b7a36e1f7a8e7c301239b21dc8e5c8870f9d1d6643c87590fea0f023afc75f10ea1ba28e4c0f50b31471e36d86bf0e7e0cdc37e51c5a30200e28e1c75f0fe147063688718a37f1d7c3f883c2a37b1fc43ecc88b0fb11f463e883c30eb21fd28ddc8892373222c3e6430f82b20c3a437c86f0d4d1e4636b872e8ebb1d743c851b7911621d2416c88b105946d61b1836505ee097a8d9c87b0fa1172601980350b9146c610182c304bd46be355914ea35b0b0412e51ab857e097a8d4c65d095213128d3c7150d32146e444888b10bd144628880e30a35469639b86faa347007c01a841ca34307dc0fa8366a33f0d8c1b380a303ea0b0412f519d83ea09f412e519b873a0d8a8ccc07102220222047c0710912023a8cbc12d02891c0639e8700a32b0db41b351938e7646461b8870ea31f038c07981d8a31b115474c518b80ee110a045c071021e022a8c4c80b230f21643c551858bf6181435e518381d203bc01c518183ee07e435e517f80ee13b4221400188aa00028bec6f70ad545ee0388117090a022a8bcc4f701ed45de36c86fe829b00d40a65175821e45ce0388088a2e3043c038847f011520c6441883083c304a40a341db83c2037c0ed516f80e2121c046516d8ac21c028b5c6bf0dae1bf28b4c5a322cf13a428c516580e212040465163822a0f6c171400189a6002400085350862458628088051106207a8afc6d70dba18a28aec2bd0d2516ae2d5870ea2b71684387515989ce01dc23283ef0889455e038811308f6022a8aac6650d5a454e1ba870ea2a31ab48a7c3730e1d45361618260a29707ec12e51498dce173c8a3c877107f221c41f51458d5a450e332870ea283141c28780f6a27f1b1430f8669227b1b9c38b913b90ea44e64458888a26f1b242ab86e8a26b1b2c37451338dd21a8c17f513185a21a7a897c2ef06f60d2a896c1fb057e0902895c2d104e1) (ReplayFast.packedGroup 6 0x71c8bc479f83ce09243cf820ea6c71a4c34885bf0cad4d861f28430a5fb070c03992fca6bf05a401a918aa6bb0fd4210535189ee4d429adc4f3089545e61649178a6b313cc22453578b72195a9aac5bf0c354d4e279918aa6a31cac997534f8f2606029a6c03302954d2e175834aa69348e48dc834aa68f0c1c1d9516f822645ba9a2c4210cc213229a1c03704354d06273918aa67f0bfc8e587f3078100660ae918700314cf608481d686670424199429185260a44387533b87de462a99cc30706754cd640987830ec2203c99a53378dee15a299ac0832667002421853318a86058a997c2c90d2546868d08214a65b1c8c3875317a62e0eca995c3ef08954ca60f591f50f5e089c1258307264f0d141d953258bda112a991c08323e24792990c76501054c7e27a83ef08894c7635f833ca6371d3c3e6531980aa45ca98bc2c90e594c561f28432a6270f3419c42998cbe0a5a14ac2990e1a0a52390c2c90e420ee2988c05b02120a44987c1a301794c3632e870ea6171cac16483baa61300cc10e53078bbe1082982c1c302d94c0e1a283bf07654c063b2807ea59f177c10b52cd821a12fc06052b787de1082958c65f05354aae9558082a5531fe41e143f587ea0fcc35e529580b60a4c26180c0a5231bcc19d526785921c841dd516b8e6e45aa3cfc79f0f6548a615291fd81fa011c13791fca41f04a40b4520d8f661e9c8f243338a322fcc28a432b86561ad41995207a42210ca1c7c7b50fd60e3a3bec0750ef9002e04e800aa3fb025c90351e7812e4a928c6c06d23cd45b603691fc8eab13643aa474580de1d12123c09b048d222e08192b6910f027494a488585624ac2441c06f245121ee26d920c90e7025c933487180ee4b3a437c077259921ae26992a8815b025c05648678556483a42ec05f0429216e230918c90b31afc8b6408380d2020a03fc06900fd02160348084810301a4040422780da089a124c09b0491060604c8180830702640c1443580de10d2219c06f086502a604b80a8886301bc218443980de10e221bc06f086d08ae036822a845f01b4117422980da08a2116c06d0459058e035816282bb01ac0ae415f80d6057a0b0c06b02c1056e035815a8933027424c449b813a126a055c0970155092e04d824a893b027424e484190f621ba3eec87b0fb920ee43d88408f7b221c3de474b90e61d2a3cfc8730f3d204e44192908ff7220c40947f98ff61fe23f3c7fb0fcd1f5e3fd87d68f871fec3e14829907620a2408c83b102121564338854909b219c426484390ce210a3a7c88b0e9d213e445884e9093222c42447ef8fde217241cc7ef107120963f7882490071fbc4014837906e216a3d0c8370f4120d642c88348e8f22143a3479d910a1e72353c8710d4d1d3e43586a680331d3c00c474b8e9600623a3c7470031479603691e4a3ef048403591f6a587139c961524780ea491a8d8c0a3236146ae05191aaa35b028c8d651a58d7e4692380c6bf0e0145de35f9176a32f017c8cb519d814646728b4c11722d1030604f80c08bcb1b042f2423980ea08e2258c0a50961090603a8240847b01d411e423b80ea08ea11fc075047d0996051826484bb028c12e425f8146097a130c0a304c1452e051914a84c7028c13146f98d7e1be2222c077088905be039816e812301c404840bf813e02fa05ec09f0179030e04f80c282d301cc0b445e38d82178a2f5c6c10bd5179e36085e68bd31b042f4408d80e2023237dc6bf0df51bfe35f86fe8dfb1afc37e419581420652223c077088d112603b8448a2ff0fdc8bf5209822648228b8c05722e144b603a912ca5ff1ce438752fd859248c297dc6610e1d4be62e28038a5ef1d0c38752f58fa61f0643387c0a43b040490e4bf3898216aa4f0c9e117e51f1e0db816c82cf01cc0db81668f631f1c3d851438e820dc48a152f38cca1312978c5a703b54bbe0cf8059029d4bb60dd859f03b1112e03b844aa5d7167c974c1bb0b314b9e8c78598a5cb045c28a47ed906e1fb2971c1af23e520763f7881ca5c31db43c9c8830f251eae04b80fd04de011c054475380321d4c3d552df853a4b7608582e2a5b702840e09298a5b306dc07b52d7806e108a96ac1f30435466602a9198a29b028c8a652d380e20154046524589e6187a06cc58501b2491441a528f81e64a3a3bfc77f01b10226028807101114b4602a9174a59f11d404652cd8232139c07b529982324a4e27480f6a3af006494c8770952f2a5c1c08aa482cf059c00f91d68127015c0494789857a0b8a3bec06901b201a43be88730f124a4c0ad52cb95c22b7c1bf8af2a593045407b52c7900a1d823aac069013a1d54953486990d21fec3fc83c4a58b1e5440352c380ea11bc3048448a52b0fac94a414780c2051a8fed1fd01b1479615591e4a583046495e52bf900e20564428814a57b028c15b80f68ef301a406c877911061d84041800723cd47fe06c91ff02b94aee08592b980ea0ae407b52b788ba1402958c1ab01324ac295ac0e301ea0b7a959c30b23e54ac609092af8616489a056c03d01594ab607182e2a5571d943d952a789a201a41f592a6a55301a4953c45708654a7694e80d8a54b1e8c05452a389e21a42950c10901ed4a7e1618690a53b1df43b28082a537169c28c47838f06036294cc8730e954a5e3898394a52b18dc24e5293860e)) (q (ReplayFast.packedGroup 6 0x103c20b8038aa430e041e1551f859a1a6aa8ece49209a114c827551ba08e414431b905aaa3320ec43155178db2545639f86faa74b4e9404155139f9a41241859080aa2341dc78e826b21154d169a284c6aa1f188c2f1550d86f21cbaa85c26f1df9542605280a10af1541e1558812a9fb02940519357013e00c400e865d29f954163348732aa0719a438b5501a39648f2a7fc14129f553f626584c90a121082a7dc30129f31f5c44086e8a9ef1b04331870ea9eb027c051829b052a198ca6854f38b9e53c642187d2a9df0ba418054eda36648e2a75c387076d53a62d985cea9cf0294050858d0af12296452837311d15396122863c91d3027c016801d0142237e0a581a4914b229447488de914b22940a088dc91d3029405088e3114a237417783010af615e43e6851d11d215fc41686d502b215442a3430f8daa0c3aa71c7d71055538600e802f0429537e39d87308bf317e435e54dd86e2027c00e80a3005e464ca6dd3d90539536612283510c7a535e42a87e4a9ab0a6ca69c0e701b60b8aa68c01d005e086aa67c51909915336420888ea997039c06d82dea9930afc0fd823aa98f0ae4a5f54c580ba0302100c20104061af2a61c7070e060bdc35e820306cd530604d82a30f0152fe0f9823aa97b50dc1ba80bea57f13641f58439257e12729c7c3ef271d52ee08a94b987b60b6aa5bc4dd07d617c421c54b5813a136c40954b3856206cc40454b183ca0832a57c6cd0e2d52b608a94ab837203daa54c4b90e1d529e1ed82dca94b0454a51c1bb01ed52862d38564a93f13d4224549d856e0b7aa4dc4e70a29526615b9498a0f741ec15b9094a93309dca4bc1f504b9525684290a7292706e415d83cf0765423e1ed83cd211d10be09081a900d61dec40492270e8e1e9c217822ea2673c740228f868feb0f0c3f987f5239621e48994889911221d2a48d12920da17c488c548fa28e1b9aa46c5b30ba5522e031935ca91351bc07b80a106cd521e9f9863ca90b1a6c7a9c75b10f93d2e2d885b518ad3d0e7a58f4302e205dc80186371f953d0ea4281751e8618dc7a954859eda18dc7d654839d8a05d4756548182e205dc7e9547f86721bf2a3ec11702123b0aa3dc4d308ae4f7421b54798be23b5aa3bc1a90242060aa3ad265015151ce07d9471807a02aaa37c0a3058203daa36c65d0ca551ae08e81211d5d51a63f983c2a3ff01ac8ff546784d607ac930546580c6518e2ef821aa8c3018c01c545f8e721cb2a2ec5c128b71b8435e47b185460b543d89260a8b30a8c0f382690491515e07a80e304760084046543b89da50eaa2ac1bf06ba0b041d9545386ba46b2a28c37904860d82a27c6a10e290b961dc835b26d10b7617280e105b951368d987f4a8970e5c1788360a89316c42e75447909220f2a22c73f0e1d05260a7801f0291510e3368716a8830b041dd543f85864672a1ec10d0a2d50ee1fb8444a8731734212c83b10a5106e20d8023084950de08680c0a86b017425d943387e21072a18c6a50b990d3e1bf834ea85f025c04d8272a85b02eca15c18d034950a63a085aca84f1adc2f285e300c60fcc20e5425909e1eeaa11c57f23a150863f191b32479507e12a9194a83b19b431f541b8b721942a0cc37906c5505e2548574a82b06342bb54138b7a00e2a08c6c50dd1503e20984cca81b0b041dc540b8d824beaa04c5bd0b7600e2a03c09d013618faa02c36d0e1d500e92583c2a80307440e580f684e70b4413953ff86f20f0a9fec2550ca54fee12a8360a7f30bac1a853f783ea097a9fac09d01364fba9f9c87910a54fc63948362a7df16cc320435385de0e1c1a953ed89e21a3a91bc2c106ba48da9f5c06d101a484c8f68809001e08a2950c09f25414fa600f8214a7cf0fbc233918a8d4f17dc42686a6a7cb017405f439586920e529f1c05f04354f863b78806a7bf10cc9eed2c701054a4e0dd811725254f6e035854310f646240b153d98d82086a9ebc5bf0ca14f5607e804923cd4f4e021845308664b1c04053d1a7a2426c22f9090a7a3114c22c9094a79f3cec2f88f26a79b014405f53cb826205aa9e4c1bd026206529e3c66509954f162df8690a78704448b2c05722c94f060d7830b02b54efe09581b5032e06529dec0ff009202a29abc65b26ad4eee0ca81390ae94ee602a848901194ede07a8514a76b16a438753b38372077a9d8c48501214ebe0e18168a75b046416f52f98082020a7cfc5c725f1183e27485988c17182c30786bc9e973d2c0b881771ff13d2e7a581751f3d4eae15d82e0a7531b7c3965283a506075a18fc315063e0fee1fd83f90d794e9e04d82ad0ea14e968f88228a7470c2c08e91e50f16056a9d0c3f508394e7e2f68446a73b4e741ecc3e107b21c3a9cec1a30b560b8c17280f50176145a9cdc4e708894e6629b815ca72f45d40db801f02d14e560f2920b272747c4113539182320b8a9b6c11526d94e3e2348444a71b1d8426a8812a71701cc0e180f6a7130aec96e53878b46077a1eac3d50e1d4e16183816ca70700f422e808127034994055537f8cba195a9bec5b90bc54da61dc83bb06de4da29bdc2bd05b54de615e82dea5b301cc96c537781e2075a9bac1190a294dce1e79371857649529b7c1b903ad4db61e782e2a6d7169c8be428d851a0cca9b4c2f106cd4d9e1cd80f6a6cb0aec0e39298a2f3) (q (ReplayFast.packedGroup 6 0xa415288ad02ea3e5c6ea81450b5657ac87783332bc214549e38f2b221a197426d825f27aa41f6135907c915b0a94b0d81011c2a06c4b0e8e2523e64acc1839619115922de8e786e6915b113403b8f971baa43840a296210e1e0f3445b80ef01ba145433288acac4303b407587410e720eeab0fc4df00ce06c42a1889f000b0404152881323fe1d84002807eac3b586c03b8e1500e6587485f96111fbd587603b8e1500e61164b0c8fd8ac37385403b80712c363a5403996111c69586e70a807700e601c4b0b8e312c3314dc48756178a6a243a49cc4fb005257b4af595d7097e0a7c49c870f0de61d0439c89b1130226dc8988f53248158563a083d70e1d56ae22680ef01da037403b80712b4e577cad58e1d1a22388c2288e1b272257acae9d6150a3156aead395df089a03b406e95ab08a61164ae98f912b124e44af59615a3220b7aad5ce1500ee01cc7a495ab1f2d584e29b88c0abbf01dcaef96131f2e11847ca561388b2115c7d055df80ee01c4aef8e1cac23150c48755ab8a6e56aaafcc0772bf25836b0684592c1f115c864560da17e582e23090bcac0f01c4b02960708aa3a8288cd0f308be4462b04cdd508be371ab02c4592c09581e0388ea6ac0b115c891560383d64632b00c20b060a53c42ea55ffabda372a8fcc2ab23f157ae07780dd2bd522b616888aca0470b444814ef5820201dc03a90231dea01041379301015957f60d792b2abf722249204145804e006c0d08144abf301dc0388e6f1cea115473955f78dc20cea215c2a503ca09bc8f380a908561dc43d38228abeb1b5c37c55f181da01c4014826704ba57c46fb82691bf557ce91094eeabe309ac1378e3eabdf26041688938abdb00ac00d86c1084157ae25e8514abd3134c03880672bd2395c04d82ab10261db431980dd00e2006c33086630bba03047228e0304da02a2af4c0ed005257a412f865b0c6557a63318632abcf06341788362abc303bc06e84b50a293856ad38e14a9f353e491e55b18056006c2108661083943f62d390fca0c71134319504381d6037403b81d903be067c1df92291e55410603b807520ca56c48314fa3a08611848204f99a22a118488c4e159226385403b80711c3a3e8c7ca84611f2e167c7cc5275889a3ea6015801b08393e8e03880771c2a38747cc80731e9238942cd8f9702ea15344604e25889a562270ac9131c2a116422b8e250b46167c7d04e259f52169c7d14e1580e2389448980712bc107be03880751c2603b406e82b1054a386493a8e1483db07bc0f6874eabcb1b943a78874abc714ec46055e18b3e168caefce2308aa3882408c5191c4117ce2db85e48bdf204443f41538c6618c42db85e8824b03b406e86330cc60b7a091c2a500ce1dec3c095810e8e47b42f985ef02460494113874f02a621d437288ceabbb20543d255db8b621732aecc2b125653cf603a9069054a03ac06e81d903be067c1df91fd1e79575e2ef93e2abab14647d2461da3960c1230cc61d0d621862ae9c02b00361b042108d48aba3114c85a53078056006c983558b8bbe562a980d3010ee1573e44b8812ab9b1b1438a55cb89521942ae4c66501761332ae3c3cd03bd57161f58498ab871f3c43b5257a4ae1baaae0c0eb01ba077a44ec071012e027444e8dff097639c2adfd5b71cdd56f60388e78ab77005c00393de9c7301cc0388e38a34b1b5c8d255b980e239b27c6c0772b72115c22e8f8cab7301dc0388e1d089e386a0a9c15502a61d22adbc45708ba42caadad3e10155545636d83372a293aae22b8eaaab67115c8604225a4161d841128812a67f0ba499f53d387ca4f4aad8c07700ea01c422a84611c9956bea2495ada9e20bfa4c6c0ef01d61662461c8c3134e15544c655ab82ea2302ad4c22f0f16058aad3c0270036052aad2c1711fb9568e07580dd03be0dcc0ec55a19cee3f840b88f84ab3f05044a953c581de03b403b80750db2186c9e2861cab3b19c438a559b87024704accc3c12b2f1fe44495595a3960c02ac9d58f0841236e07680dd05c50b6e13b82da9143236c45048c9919222ec21688c0ab2322a4487815911f5563e03b80752b1b16dc30d558b803600a410d558981de037428c54db8e16536aac3c489012156160108238ab0719343278614ab030a948c6557f8e8a08a2abec2f12af70db41b15579837a05a2abbc3e508a210c2abac1e52ae70acc11455718866035c11453218a024c84411555380a2554aab7c7ff102d55b68c18444aad713d422255698b7e1962ab3c2bf04f60b7a34ac0e301c21cac34a55658dbe1cbaab1c1ff047155861b7870ea52f06cc15a9296aabf01ac0d88780aabb04240cc80bcaab70ffc35e5559855608baaabc061084555560d78162aaa7041c046555180be17a2aa7d4030dd55536278864907fe12c2aa5c17d092e15e2aa4c84f0f99551e0b48334a8970daca254a8d951a05044ee48db8282236aaa2c075047600bc07b554390ee20fc2e6554186d61c3aa9fc6dd0e5954f636386e4a3231d048c8553b880e54e62d985cca9bf1b7c1cf94deaa6f06e4a3755358c7647ac38a543f8b724d5ca1f8650aa6712a4265550f8b6e543aa98c5e50bc6018ca19552f8b72093c329552da36620eca18d431060154ae38284a3099154a633694398b6650e431d55278cd616d431d552586ea199405d829aaa47) (ReplayFast.packedGroup 6 0x107a3f5c44d00ee3e64af591188c8b1914230845f21d91916877845d222517be1ed88da8a8b3e6425f911888c703ac06e95c103ae16a4111c1a30e1d051603b8071024639bc0a2822287d3026c0f58746844701dc03882231d2a01cc718811d089a0fa423195891d25118eae0807100ee01cc71883cd1cfe06bc03a8e4d07b6398c152830b08c6041427e9227110a025c71d81991c090fa603b807104463a542d380731c62167c74b81b107d20474231853f83a60d0a231c07500ee01c472680731c6203ac06e92ed03ae076474b83db079a169c0d88e631cfe3a4c15281050616135444f9226844701dc03880731c6205cc460414580e201dc0a2854d1d2907b6075802703360d5c0ca414580e201dc1118e931226048c0398e31023a39bc68f844d0056006c0a2815902ae16a42cf8e9707d207b438784630cca198c20f86331331118e26a807500ee01c472680ed01ba118c29f82a50562398c84782e08a7f14fc03a807700e23934076806700521dfc40487990fd61e9c8f28e5904ba097c1a286451d36060c94b8e3b06ba39fa29fc0ed00ee01c4014809b013a3964748864704bd118e07680dd00ee01c408294b91cc50fa603880771d26167c74b84d50b5201d47268d1f089a03b407580dd00ce00a437b89992b621c3c1eb81d703460dbc1ba8e0504ba025c02280ff01563964184d5070ed905162a5807100ee088c749891300e638c4737859f1d2e06c42a2853f09aa051437b8e98828b051446741ed87ae0d0a0a2c895028a01c403b8e93024601cc718811d00ea393473780ed00ce0134372916310ea398c0f682a5020a20248fd874b06120fa43a74429ab621c3a111c91300e201dc0398e310b46169c74b85371d29051637285ef08c5048e22680ef01ba051428c8223024601dc03884291cde39b42278e728853048c1118429133301dc0388e990b0f3a342278ea0885310a40a2844d22f90516111812308523854076807700e601c403380291c1e44347b881451d0a38c470e85a71c5206c474992ef09aa381402480ff22c6398c15291e70d2e099c1358e9b1cb2191412f41459ee2113403980710b0e386c71781b10a86169c71481451d124bbc4cc8e8d1c0603fcaf480471c8a177431945878b4e0f9422784df01de03b403880671f1a410c0d8854325de38248b18e65239e203c41c84390b0e17b42f887110d263a8a8e7c097054a03f43c1510d8446048c214807700e239bc736844f0b4e39ca831c0ef01ba130428a504380e601c4717844f1c653e360388f8d1c413dc603880270036052c6884f4d8dd6384e7a98698933301c435f86f70e7a3a3420389a925f62662707c22300ea01c4ad38e12844710a411185a71c4a088e707845d044601dcad38f949c5305149da4e1f84de02a2707c223024610a4226807721664cdc87948c38b6e178a408c87d0dd5088e22b84531c2a048c03982232c223fb2111c2230b4e10a2111c45708a6048c22695a7044510ae2a188c0844756247c741ef90721e3a091c44d0056006c20e80270036052c2148e151ee207bc091961100e6169c7a6412383de3dc42268e1500e6048c2a195891e99048e0f78e151ee2137c461844d2bda10a42a5807500e6204470786f72b123d347b381b108563b0c25d84c31f3a0fac1ee8f73013a0a940808067000a202403d9213024610e40098223244d10ae22695ed2b121bdc2158f73024b04941eec8db07ab0f741ea442b81f600f403a8f6700ce006c01482a50856479c7ae82671c23177c10c4e0f81de0374aea481180e203bc06e881083df38547b884df118601cc03884571c1e389c2a1904300e2387c2ef8e1109fe07ba70fc097013a37cc25d8e1e83df01c403a8e1303ca07bc0398e0f0362019c3c188390b0e463438880ef01da01c42f686710d2638a2821cf7108ae230c0388e2708521bdc8314f71918610a4ad380771f363d9637b8f49889a15a279ec1e5044d391e122912e9abb19c42fa49a78ce20e04a5748c391861134214893981de037494d48c39186569c7c048c39186006c038802708ae052c70b48c380ee569c7be48ad915a39bc22f90b2915b11642288e6c8abf1b2437444299c2a15fc03a807300e200a4ad588ad2bf2577c214893909be581c2af8e671d3e38d47278105054a113c2a18e8b113e575caaf8e4723da0794113830706163a0446196210b59230e07580dd2b8d157e49c96070afe113429a855f118524e603b80710afe01cc74a8e311d3214dc4d3855f8b5a1bcc4d8855f118110a603b8073085224e423096191fe524e603b8f99208215fc03980292226426c7fa845d0206135415281b121de575c7d18041208603ac06e807700ce16b43a081d7033e3cac04b826f254910a6afc857f00ea01cc01484df2c0a114c22c845721f641a47fe90a12bae06c42a181012c3e411444f807b03ca3cf4ac085ad08521bcc09148ad889a01ccb0d8e25115a114c22c95ff12723d3c7f781451ee124e670a9611115b3854ad5961b2c3a389422680ef01ba01dc03a8073115a41947b28fc308be14dc0a2905d1272419a456d61b1c4a113403b8073115a35747fa8f4908be05147f58f71abd616aa456ce152b56586cb0e8e25089a03bc06e8077115a3dc49e8909b028a14dc84e893992721452456ce150362586c712844d01de03b406e807700ce)))) (q (q (ReplayFast.packedGroup 6 0x226e1aa919c885349843db94c087bb0c1ca2a41ed83da048c0b888a883db048c0f6814502e6578a0f6c42906120514091844d00e2226c74f844f09a63a2c450889d07ba227c0d781ed1d01227e08e807100ce47ec04b809d1c163a7425d8fa887bb01c40768105113d07b62268071028a226c74f844f1d16244c0d48e3d03da0f7244ec071028a226c74f89130612048c08e842909a6227403a8e4f01d60c1c1858e812c4216b4985893b11ce399a49dc5ef0611239e03886971d51228603a80711c9e03b4152889fa2c6399a44ec07500e2393c03383db079a399c74082a5020a0c2c0d7889523f5226e2148145089a03bc06e851900e2168c2158ea4885301c40a28123089a03ac06e84291d16113c74f889b03be168c75285432b3d226e4509588885301c4692830901d6037421481df2b460f7c387844d2b611fae35986bb066910a6226830900e234943f583df07ae10a23f5c44d028a01c409183090fd63a7c07580dd03ae226c1eed5b1028a01c474f84d32c0e349403a8e4f02460474184870f07ba1bcc39c85a51cce3a9415281050362150c44f89b1136e1a5c913830b076d226e269807500e2393c08e80ed01d6019c01481a303360dd41b78e0b1c7a097404b804501fe06a472d82ab03d64e9c21793471d011fae0388d2501d6037470a95eb2b12168c2d5961503ae066c2bc4309824601c445483090fd605c40b98e748fd70c240a2807300e238ac22c8fde8613048c4548071028a113403983091c56115c49c95a48613048c454814500e205c444d83090a861faa44dc071028a1134adc844f127239ca184c93b00e222a409181711a32051422680eb01ba24e473984d3113657040eb85a90b3e39dc0d8889d085201d40388e4901da019c01481a306ea0dbc6ff825d01fe02ac1848e54913701d403888a9024605c4724844d127239cc4b18e4303ca24ec015801b11ce226c20e48e783a6239a44dc8a9024605c444e811d028a01c4033889b098612e46ff8e7101fe02ac1f591d692c722a40918171089a4c1cade489b80ea01c4454812302e2392468c80732b46226c387493b80ea01c4454812302e2392468c80eb01ba01cc022804d009637fc7368e4326224a5438785a903be226e1e9832b1cd60c2c4b147eb9cee167c4894645abd657b407780ed01ba574c9c8454589661452170c1b10a8605720a2c44d01de037403b81450a8a191417095b70fd50b8603b854505c2430a3f5d29b21790b86322812300e601dc2a28fd9028a05c4226801b005224e485e810305c21d84905946320710b862a28145024601cc03b8fd902e204742268645127242f408189130b3e43040d884d50fd60de42d48db10f0a1e4c0ad830711364214a4a83cf068a0b8438781ed28ee404a44dc07700ea413c03382a52b9d1fae03980771fb201d482780670656429c158830b113647ea322c145024601cc03b85451fb205c4226960d217e56242d19613218115160a28123089a01dc03985ef0c8a24ec2a294812136118484c909d00ee0ccc78580fb0fd61d8c905958b205d1fae07d803f0ede02aa2a2c93b089a1914af68123028a00fc03b80dd0056006c0808e0502e238442a2833320820a9490e87630f3a562c7d181e5272a0c1c7d484c30842172c1078267017a068c38783df2521151603b844d01de037400d85451f321fac28994bd0b553846702817100ee01d47088f2f20ce48743b1876f28e53856015801b09661072708ce0502e2040401f844d00ee3844820921d0ec61dbc0558f2908c23caa708c0ef01ba14542598171020200fc03f87610ec61dbcac58ef5054a02ac8b4807700ce3cb479381b129693816080803f00ee1134039801b00523fd423081771fe601fc7fb87630ede0ccc76b80a904ce09bc7088fba866757b407780dd00360ccc25f94bc9277113432295ed024605142f7803f00ee01cc49c893b0dee562c454817100fa3f3c7dd8e051fca38a476b8e1b1c2a066408f8fb49c5301cc03b807502e23f0c01f8e1d83ca0a948fe8e1f077e1dc43d39339044d3856039807700ea3f0c152844d2bda24e47f980671c36066470a8fb50f3202640d584fd0efd386e07580dd0036075c0ec80bd017e130c8c84e1580e601dc0cc8fb503560602702c07300ee01d47e1958b1f76079415286f72bda00ac00d83cd1c0a0c1c11387a50ede387c76b84630bb6130c20f4e05879a0cf249dc5ef127605c444a8e05079a57042cf817100ee01d40339067222a427488e82a5020648740d8938c9c0b24ec03b807520ce445484e90e5054a040cafe493b80ee01cc7fb4645828a01dc2268645223224e44cc4645828a01dc091893b1eca1912701c2d1078924ee2f78077089a03bc07680dd005224e49e88e251c06418c28a86610cca197412f88a12bde381449d84070a9a43ba702c0770a9a41f479548a183a62282701ce2500ee3814b0a8e029c0b11349b596089c0717bc03b844d01da03ac03a80731c064f44b048e051fea41940b8811d243a1d843c2879327824384ac485ab0b4607b488b901f035a47dc1838e0f876638261a281829c0b01dc22680ef01ba01d4039817708be3fac82e811d243a1d843c2851900ee01cc7f5807520ba4f0486d85ab0b4607b4878901d035a4e62701c5a72b812666879845d22290b8607680dd0056006c17086650cc6) (q (ReplayFast.packedGroup 6 0x1c5a9d4c4132a1d4e9e08b8518a747570c3755099873a42629ccc8770dcd4dae31085b726d5230e31088c2a72b21449c6c8610d314e0e366959ca6d71b6430a53479f121a5c7c05339a3660c124f2c14113c94c8630e8876884b16cc212953aa623018c10d530fa89a0f12985c02304354c1e354870e9443050451052a5805203b413250998e76426294bc6bf28894a4607881dea4eb4fe48dc9238884b1094320488991121ba22fac42d0be9497630f86170c4a462a914c0ed0071487628485610b5947f689c9118a3f7104c2f451d78cda47728e7c063099946c63eb8300a3571b143678c16a33b5074336919b90aa224438b517da80644d28b0c419042617a28a5cf791f121c4c7c2511d90f2490288cc671295d445e0da80f6a21b106426650fd856e0b8a878d3f328394396a718304a1b707ec15f8264a1331ccc39886dd1c0d423e237861f0c5541f607080df04ca00cc0ca50678dae1cc20eec1b503b9419627191e6a0c7497438b505d8ce253aa821c6c50d962fb2820c103264140be0d593a6a03f1c24a6d4d5d8d9a357280ec10f0121404e03694b29feb040ca3d4ff383624f6a1cac2ad07293fae0d793a28eab040c3aa4e358d7238d24ccc4fb1331118e32f84629fa701b48e743e980da0fa27e8c70d287d3f3e0d681829f8b0104a584fc381fe02aa7dfc11929353eee15d94ac9f6b0dbca164fa981fe4e0a123c2ad048d221e26c888691070abc441487b80de21ea439c03d10e538a60fe8e2890ff134443f4fa3857a458a7ccc65f2a5d3e3609895789ee30e048e04f65838e4c2a438c11110e13d2607d80ac9e530dac8cd48598e7a216271dc73b1c753c2e32d941a91370b0444d4ef58e6e57d23c8c7370f213b6e15f914a9ccb399476b80c09db312c401b83fd282a098a76bc02100463aae12f80f509613a96382872d0e661acc1ae85769d4717c47024e9b831a15e274bc70d1d23063473fc5770d760d9a738c09901364fe2732c0e101c6097c01b84b09cbb13dc16180f69cb313cc9f34e558d6a0d82728c20b04e93936726893d0cb624fa726c6630cbe2722722c1f30471390e178832c9c7b0e743974e3b873e559271cc2b9047d38de019801f043538d61b1836906da46c2719c109261d38a6189823c9c4b07cc11e4e1fa7e61ba270ec6b90c35386e2dc865b0bc938560808e049c231aec1984e0d87ca10d2703c4f1058619343474e05ab7655fa700c1eb2ab137e639c8730999b431c86c863720ed332636986c90d9e342a4ccc457133133166628cc90cd63332662c6710cda33126fac6e10b6e18524b1c36704ee467a42dc9631d42216c7534963ac0a3e62473c407168d23260f282b1044d041e08393cc843307d410c48a181fe135c8f348998b8600e225cc6c5097121fe1f384988eeb0ef41dd836b06cd1d7e300956a8e9307ec8d5468d821e561a345c3b927520eca322c65d0b8a129c32845ef949a297c1058a4e8b0f07cc12045138d1603d4346446384aa0a5a215c2b904750f5e02e80bc8667116c07f84d30aa24584abb4309813204840d4874883db07648c881d682f30444ac341458046462a092c6c70b62550c37341238be255ca033c073089a05140338123024a116422b8ffd2b12048c033814506121134092845900e6115c7fe84531fde57ac6b09615200219147e983331db603ac06e85ab2b163efc13781d706ea23ca092c07300e238d422a8e331c4a168cb0b8e368247019c1848145089a048c1eb812522fa38e2092c44d01de0374015801b0856113407780dd0a321134229812502f207b426188e70e1d049622680ef01ba1464226845302f2115c039807503da3f147ff8ed92b16570437b81251f7a0efc9148fd08857144c20e81ec87af048cad1417980e657b46ad41238b4e019c09183091c721bdc2a588a91246243c36486e510fe1d740bc4123889a051403381ed00e60c24091803f08ae3ffc37b807300ea3f14af6802b0036562c2d48fbd03ca17bc7e88101054a0f5c2ed841f0c52130c2f68ed904521dd470f43d7820201cc03a8fc50e1e0f5c2318e1d1db107b6039904308a6115c7f64067828a07b4033858708a6115c489859f21fa048c2c38171085605122c3c06703da0c240a285871e911bc60cc80be8b0f113403886f71272161a033c1ed06123d94033844d03da048c378817100e224e475046f183da0c240a2844d0056006c3af86f12b2623223afc44d0ad207b225cc75f0e2910be0f2958080cf05142698457089a07b41848067085e00ac00d95c12b46239c20e83cd07b657b403a80710e1e130c25c86611bf238346fe8e011c0e1bdc3148105054a06bc185809d0bda45b2217c067028a115c22695ed03da0c2409180710b5249d42178e0d1c36130c0e98462885f57b437b958b085e176c319442f8dee134c07580dd00ea01c438788a107ae075c231837506de066c6fc8df71bfa0cf4af88df50096079408282a5060e2264217493b8f4a089a033c14503da048c033830891cf0f7cae048a187aa0d0a033c045089a4cdc22695ed08ae56c401580a71142006c20e88e701fe025c26980ed01d6037403a807100ce00a472885a90b3e52a475583d70362075c1ba836f015609743b695071cb9239e226856b0dea568c38748a189f61134015801b083a56c4264489f8eb21baa44ed1ed0451) (ReplayFast.packedGroup 6 0x588c1b38363004200a401982c1075a58fab56c595094215e2a61c36f2986588a285c5030a1553cea7982fead570ba4ad756a98cce1c3ab53c3fb08955a963c882c304bd5a8e1639562ad431d6c3fb569f8cd20de43c8513d892e44f2b4ec66d2c995a6e24b84c4ad33125c20184c4a69b00849a65637831a0dbcb1b569781825a5602e81a4ad27548c2f156918e925a3e18b8360ad1b59d42bd544186ce51041b1566385a21a6aa61c0210066530a794c18d177933fe20b85e6933b33fc794899cac6f1aec29196230042530a794c7371e514f361d4963499ff267467f873f1e53590c5ab4cff831a58dc1b7964519af30fc0ef4cd38cd633fa61fc0e30b3126769e68c0d279a267466a4bbd873a598a4cec18d177a568c9e6836f19a6267461f8f2905d21b2cb1b8cd70afe19b4ae6888d111e472c43c83010a5a1ba2a0cc66d223b4474ae64ccf877646d25decbbd279a3352646c4ef09612ef69e6836f28320634b1d8c45177a323466782d10a9e49a2a0cd3cd2c6e15fc1b7818d19a62ef466b8c8d0cda0b44ae6959b112630fc3fc82f128320f02b1bc18d2c6e15e2b45c66d05a25932b2cc87d109a17da794cf292cb15a2616382388f67079c3a587b324c15a1e2db85e68183069408480c0ad0b19b434c5671804200dc20e545b8d8216dca2d55e985a21d62a43d4870dcd443633080b7221955463688716a987052cb384c398ab230e29e6d6430cc20dbc0c695e9279a1c8c1b183650d761ae417c80a30af6530c05b84192aa206929e6c36f031a57a4b2286610b3203a407784a109e613dcb42857b0822104c20c86b30d6e1aec291803906ce1d249e6861f0c6159160729644ad0b13a425084c4abd31984af48e9aa99f027c05280db01d2533a45dc0671175009605080252cd95a0eb328360acfb00a4102825701ed578eaf1967cad0302840179622a3a7045c8e9567f9fbe415473a90891f0642ac971c2b1061605c408092e2acfb33042a68ce898bb1b1436586c718b959ee27784f1213159e62da866b0c7959de36586c917c559d62778598ace7284c2ab8c12ace30dbcb3081b906c559be33684b8acdb0d8c1b280a32cc959ae05080a306c959a606d80e503bd599e0c49622accb0bdc17c8038acc70d941b180a30d6a5962b30c1a50212077ab2fc4cb021a1462b2ec2d10781596e15b825eacb31cec1ce91b506ca595e161872e988b1b243658c44a98706341b79643094a1c7439194c3245246d2b2ac73b073a1cc2b29c3f10961594633695ccac9f188437f5599ab321c5ab26d4852481592e3388698ac93186c30b964789ea462ab22c0f1038e46d29d4c6612751590e36086612ac158d636d82f106de58d299cd3390f7d5906336863b0d421c5ab1fc8df01ed58f689587c10fee0f02b1dc2f107520d8ab1cc2f107520d82b1bce911cca1984af4563586c60d840c281890e92551aae9d44b072e574ab18c20b0d8a58c2ae3d1cb105d426639b95c69cab0dac84c873b1ca9318636286cb18c158ce168820b267d58c69209149a29221dc35287ceac5f1a8cad6562d8f7a21dab15c20b15d1341e2da8d06ac531b842e186bcac4f082c57856258e920d82b10c6b70d665882b11c36706c60b0412f5621846a187ab0fc37906c9587635c8360ac37100ca475619a28e1b92b0bd5eb291952bea7983049d570bc41d283608cef19dc75591eb295d584e35f82f10db61af23acc7590dcd58461788368a91f523ca9c47159d5647ac38a560d84162b82b04c6b50472187a990c1412641581e03184208e2b19dc3668714ac0b0ba4af255ff8a9e33aaafec02322e53b6608480bc9d4b1aa435586149d2f3a5c76c84f11d4939561ce8e54abf3147c3a755f585e2512c1cb86db066e1d2419655f183220eb42bb86b30e6121264248874abdf082caf6c5b10d8e4522a09c5eb0bca1064a0955eba9e20c12af4c36f2af212840c68e910aee1adc35d919f06c617a4160841904be237c0149536abc7153c2ac8cb4abc315cc35e55df8282276aa97d52f226957563748877107e472ca468531060956ae1b7818d2b55237e05888deaba71d247215451a8a21c5aae7c37906c1571e36b872cab871b1c37355bd841656e617482fe9d230dbc748555b87fa556aad8c54f19c53b5e10583049d5716d433b863a9ccb3aac76b8e6506de063446f55ab8aee569e356870eab4b13c407b55a386d60bc41cb8362ab3f1acc2bb559da60e187a755c033006a3aaaac9c2cd052d562e27285ac99fb19dc67e5589aa921902ac0c4fb0b5955fe1bc83c0aaf3148c0c985769e531ad4794557389ca12c2aacc3a90dbe1cc2a2ec2f128b9550e1fb84ed0961395672a8730aa5f0ba4ae145538aa61b92a93c6d90c3d4c8699086e8aa0f03cc1dd54e386e24a5aa6dc853107654e2a5ec5192b9145f61bd917ca9731cdc83354b380ce264aa58c38122f926460338990a95b0adc132549b82fa4fe2a4ac0350046052a285c50b01ed52060a08300a8f71afc39e870ea8e70b341e25269a4d21ba242fc84f10bd518e36883810e2d506e1d4941aa88b1ce4a9f543f89f61a62a16c73b0e59506e36f8734a7e746e49a553db86fe49048db934a908b20a442253d58dba187a9e8c3ff07e2178a9e6c20303ea179270fc6c71c3e549a9c1d383223b447444753c18a9e156465b53b5a376))) (q (ReplayFast.packedGroup 6 0x185a5d9d1d7180a5b0c5d955ad8d8a324aa6dc381078151fe33694852821333e1688ca4933b2674a3f86af06de333c970c6670e1e0e6c80bc6bb0b4a5052667c39b03a61aecacd8c1785e20be435d839b06de0d140c694150af6163c05284a502de333c0769665067a00ec05b859f0b463c648648fdf202e3f0c970947697d7300c6138c1717d630a42d9866d0a3e1b3ca6d559ba9fe0e6aa61c4fb0d3d51fe1cd81d32985302e39e856128fd2f7e6058bdf291a2fdaac0c6bb29ff1634a0a54dba99a518a2fac66b0be9530e1cd873d05e21ad435d94150b3e51fa9c6c83f2719334e669836f2c460694010814aa91b0b441c0959b2d6215fcac0499d8dd2338c4ce8cdd06de06341b3824306c60de4732857f2d9e3382a11c36f030a59129e6c1d3073546ee2848568a28f0b44acc4e978d9e1b446244ce387360dbc0c6836306ce0b040e589c099a3565c38b4a438db2290a622c36f031a26fc1b183a5074e2702521c73d0ac2271631286f893830dbcb40839b031a588c0e8802901ee12842c58e9a937f0e6c1b7818d039651024ddc36f075a06141b1499d86de0e6c333947a91bf1644a00471b8756595c1b0450d8a1a141407b46e987361ce41b79681031a16341b196232be23a6cad583ab00523a5c0e896ad01ed0e6e38d86e9133a26ec67b89c119f21b141cd82e7183653fc521439b8dd226740c68cd1138233e44dd8cf706de334c8cf962306ce00843a488df073606341b7836704060d8c1bc86c5137e0e9c4e2967c87371ba44ce89c1183633444dd8cf719f21b1467a8c4d0736338a374cc450dd12266b1785ce8feb170444c46e996e61ba438dca130e351ba64e086e92d7e147438d818d2b4616cc5808bc516291ba64e0871b16020dbc0c6836306ce0de41218a130fea1b1437447f597a2328410587f491131b144444f299022173a67ec2a7020a1f12374c6e910ee21d4428913927de474424b8ce78afe15e2671c36f031a0d8c64ac1b928812f2ead6948c938b1ba425088751d3644e4a11483d97362f145d2471b9376267467b89bb138234146808bcf18421c6c10582f110791c6e38d89bb1842270468289bb179e082c680818d2b4620f662882e90da220f4674471b9376327c4e08cd31a0216cc6108bcf138a34141b7818d17960d8c1b3919f2c4631441bc83a704861d24010820319aa237cb3e84a10af63a6c2bf84f309ee1c6cb108cfc988b270435d96be983f0634ad14bcb841656f417486d123761f343a7857f0a3a50524e0c36f1e52307c4e0899d19322f2c1b7818d2c7656c462282d124d1307e4e089bb133a33da609d2530a011f0e3e1912a981b04143d84811908620425e6d4db2d8d28e651c86ea88530a8c2144bc58d9658124e0c36f138230346718bc5179a339c627820b0a9e54ba5e2cc450b66304c1058bc51742153c28f960498275754295852d2c2d30361b78ce31826147c4e0854f0d92307c2d98be5226a21dc4368c95181927064dd836f1a022f3c6748c21041627046288ce3831a58ea64ac2e7031a58fa5dec6e51473451ca744a138aba153c51c49c3839e03da4e0c2e90b66147c64a49bb9426270c4ce89c106de284cafa8c4d19ea06345de8cf918361b441cdc66d05d226741b7818d177a33e40e78cf51376338cb5d851f0d661adc35d836306ce0de41cd874928de1c5c250888d1d3621b427984f70b6a187c6794a13933a270464c8bcb05a233d46718a13279a58d467c91eb86f233ee33686cf2b31284e4e0899d189a338c4ce8c1b05d2147c36a818d137e58dcb658a43282a04f42a881590afe0c04ae385469383530c4e089c38e7e1afc4ce86672a81270650994c32bea313c1b7818d177a340c36881cf183e0ba44e089c319ce5aec28f86b70d760d8c1b3837907361d24a3784a11d3615fc8bc84f32382549c44691eb19f5530ea6186bf2d8226741b787372d51530e5098c9d2d7a284c5e6836f05a2063460f820b279a58fc62796a52c3e4cfa41ac77f106a160a98dc2f12c4a390a675c847107e1fe443083c12d3e1a6a41ec5b30a3e1d3c41e87cd291a14c41814cd386de00ccb334c958daa4c6cadc4a13831a16cc35f899d06de284c39f95f5177a5504b5f86670a3a1adc35d81cf2d020d8c1b3962306f20e6c1cc82430e9200a407b84a11d3615fc27b84f32a4e325438d96c718a633ac61196d110a5284e50996c0992b19b46694a13942616cc9e6818d06de530cb3482e72d4a5b2c1b2813d06f20c043e691cb0fe60f0c6198c950daa57e2509c18d06de284cb5f86bb06c60d9c1bc82431846304c36796c894274f340c685b32c6e304ca618be51426505436a81590a3e1544173857f10da20bc2a3548185d25202b69c20b15e55b4617486d510815b3e336871aa613017c98451eb8b6221b238dd6c723d61c6aa27d44f0c79311e36786d1188d46ee7b891bb2b715b3636786d117c55b2e1b7966101e206e48da56c98cda466e8cd96c78b6618f2b62c66d0c794ce6105933904e95b0e10582750f871f0ca7456c1ac6e5afa732c18d1cca15e2b5fc18d06de50542bd96452ce91f0e3e18846ad7b58dcb5dc18d06de15eca0a84a12c8a1662b5cd5b929e253a2b5bc2e92d6b082cb59d5ad29d121a6434869ead630b4489896afad420f02b52c2f706b25a92a26d44d060158feb56836f2d02) (q (ReplayFast.packedGroup 6 0x2942bd47d185d60dfc3e853698d661ad409d402586de028405180e501ce4da4012522981ce48a2b65c6b90d620cba308c6110d795b26370861a987330e462856c38b7a08442f256c1825e0692948c0e1252133be01c81892cd933266648ceea9cb16d4a7253b586fe4ed491c56bf848a0d3a138c24504e132162a7855919095526aa4863cad0309a49a5550b84864d2a838c0a101460d9a814d6bd21b9409e837950b204d3c3e05296809e07071c1b14eef9dde41c4787826d20653bbe777826904de3c0a777ceef04d640a2b5ed1030e26441a732c18b1cc95aee2cc8578ad6f0adc15e8652ad5309141a54f19a07a3c641379088ac2f16e42f296172d4b018c2f14fc380923f0ab4fc1f504c54fa601993e8ad030fc401c567d823a0572b34c2c104c9599e31b8248a75f0cc49d7832c8b4316e42d047d18fa20bfab2bc2c50475591627984448f3f0abc3cf563f86fe0f0ab1bc4a5098943561a489eca1a342ac868871321a9460e291818b230632342bd51838aea15dc258818b230558d60c385769f1717c45c14e819d023e2ab19c6e12c0a1af29e6d3cd15f158be01f8080abf32c7c599837b16894a2eafc928b161d58b61989625826a1af2b0fc0e101be0ee283ad089207a09a483a56178b72195c93685e4ac0b0bccb02497d80ea03b44be52cd80ba4b322d0c5a10ca5581617a8038abf30e041c38b20abeb0b1c11d400580da0012aeac18b0af5571e8678713215126fe51389beab6315fc88e559b81761322ac0c6bb065931ae2ac8c6a9d033a047f354b386fe0d2a740c1711d0152be030814aa91b153c57f5423830e15ea9e6d23916414d9e096812f0d794bde19c86fa9d2f1b1474b52e18b521d0a8fec0e301e6077a678c2f5065932de0dc83b8992f48e41bf93f28b43197c2dc8c970bca08442f180630cae0fc42d084f1014a0dd43608cb70e1e1d0c67885b90d821b64340958f0d7a00e40968137034a15dc0dd92a099e3168432f85b90cae325c2f185e500c608441f88cb709e2029434980ed01e200e40c58cf0992f197c64b85a10cbe0dd436085df23fa230c97b51fd8b72197c32b84f10d26084c10885a10b72197c32b84f1014a03b407884af0072062c2918cf18b3215da669c37f188b47f43e649978dee42d24b5c37f223116862dc865f0cae13c405283750d821c3c64b82110426334c622896b0b421b84340958f280116862f183f109e232dc052869301da038401c818b0aee16742d0844b2a6245cc249496b8cbe16e432b84f1192e263433485df19e21a4ca87896a92fb01cc07583b9065525ae32f837528f602944b594b3280125ae052940100ce265c4be8ce312d547460338908a02f1b245b64e658a4615da678c65f0b72195c27886c106ea1c3c64b85df04260844a3d80ed01c21a04678863099df1b1c6774cf1814a12bc01c818b0a4615dc2ce85a1089645cc2464ce386fe0eda669d525057a07441714c9786ea0a7414b80af0f1131164c686c10cbe0dd4387947b0b72195c1088213192e178c1f88cb71889333e1bd933e996f13c405286b30a4600e4076958f0d2531161ba865f0b72195c4c6947b0d821c3c1088213192e178c1f88635188a17b434082390676099c82c886720ed325e27880a50b7212bc64b86b30a4600e403a807701da019c34986232966265c4ae896b070e44fa64bc4af09e202942dc86c1188a1a042ff86bd05f6009ca004c4589e2029434980ed0072062c605c5a50aed26361ba85b90cbe0954329898d031a39fc1b282c90e56071c9b44bfb859250024c6c5b90cbe09543298657014a1b045f1898c97d70e649b3498d976e0dd40c68e7f06ca464c4c69178830b06141b24be38cbe46425dbc375015e0b6414d4a278a9e15745134bb3a82a3a6c5d1c521096100ae00d802b00e201dc21184908a4b4f342924a3f86f2510a51ec20b295d14965198524946b13cc2494a3385e2338a508ca350ab6154465c49bf992e154451645258a4a00a44df8a078a9e157450349bf8a9e157451e8a112d6e285a374c5590a9e2eda292c0290dd226fc5d985b314662f6c5d88b9917460e0417486d128862234292886c946728fc1b78a33188a1aec3578c2717bf12d43874a3f87360dbc0c68a3f202e510251fc1cb073528ce2a5839b0b5a508c5d9836f031a51041738beb041614ac5e549bf946600a4374839b137e1ad46058cb694671ba40148bdf147e28ca5efc39b0e7a152c51f8c4505ce5ad45ef854d18322f8ca468bfa947f0e6c60586b5188928ce51f8a3d0a9a28ca374c39b2b021ba265bccb7140e15345024cb78ab615445db4a3f8ab6154465b4a35946a153451f4ca5978e15445064c0184863002613c18d0af5305e84490c90d2e43525d9cc5f194634341c08bb29803125c3204bd981c2037c1dd4bb397ae309c62f963319452ebe319861491bf237c2d6499d8b6618ea014d3cd133a00a45d786af06de4b825d7c6bb2b361b8c60b483d85760eea014c36f073626740c686e906c60de41b3824319a6029cb11825700525a045d7883d1766504443a913923a215fc74d8e65094250025d9cbd9199e33c43648758907b0dbc0c683672c46095c1b183790dd216cc8eb8bb317862f244e0851f074e20f25d9c36f031a0d9c12186e92d86338c6084baf976630046528baf1ca258b4a084c058dc2) (ReplayFast.packedGroup 6 0x5cc621080372e615fee0108037084149ce0309272a68b02840528579013e00c400e9169268946de89a91b7225d5486a908f70aff3027c05192b0ad7703a407280a501425aea7acc26d04d63d62bfbc36b20e1454e3329152aad302940519568afeb1ad435c8614a6c74d8c32a57f382e23de2a26c2eb28995fc63608663232137f633094cf08265b426fdc0a301420bc48ca4df79bf65fc46fb82691bf95fc6135826d1c81387635a8e1cafdf028c0508e52a58b028c050836d06c9394e1b583649c7f21ec9628fce9bf737ec71f826f1ca55fb61718294a8271984a0957eb8cc2178abd0c5b72f4146c6a9c948f108e1a8c8d852a5853a0a7c95292bcafd300d429097e78af65d6ebad8574956f2aec88c8ab6ac335864a9c57e586da09e415d8367037e03daa94c4cd0992100c24b9528afc70db4bf182512d055f8e01c81932cd95f86250858b0ae90be612a82f903264652befc0a3014a4d5abeec29d021602fa668c37f19a258fabeccd292fb23792bedc2c90ca55f2622b845d2f923762becc4571bb11f3e41f87cf0d4a1742bebc5ed0c555f5608181011b4d057e08e815e8457079411552218d964884adc534380c64d0c21057d3ac562dbabe8c6a505fd5f3e36086bf0c655f366da83331b615d9e25b810d2ecd5f2e12a944aa3df47bc2e657c99b9e018cbdb489d901a0794152889caf8f0acc1528dacaf8b0794be1c2a504511ff640287fcaf8312ec21157bf897e4f92bdec46508de373abddc1af2cf95ee608196f2ae5307d4b9456e18d965b82bdbc6c1256d5ed635f833d1b5d5ece0a08a92af6305bc0198240af5f1b8419a57ad85d65eae1228350af53197cbd3c5bf0ca55e969e884b0af4741647f1830b215d521e2da866b290d564e1bd912f0782090cac956f7859a5bda675c2d119d51f0e12287c2af435d2430f579f865a0cc40e1962d02d154361e086692a195e761058898932f265c87d579b84a24652bccc67d1c755e5e33185e4adbb13dcb6e579589523a6abc9c4f709de4f5a781c1c11e0538c6034806b00de38c284fc4d309ae427a9f1c1f327c5482e942920aaadf0f9c24e956f08155e4602d9436af1f0e1c177834aabc357841b345eb8cc217aabc6c6710d9a469a676c0a305865b9a524cced0aa22922ac0c6b32b013a8e2708ea2af170f6c3c4578981f6020abc3c5130d1e13dc398578585860992bc1c4e708915e06897837b2475565e39d96db0e615486acb9520aeff045c2d653558d224d54349577b89c25deabbecebd1d663afc27081e52ef70f942289206838b0714258803502dd589e5be962716113d4e7a9869eaef308fc11d831d03fd0576090815caeef46049f1577582420602bb9c20104b95dc60df835d27755dbe7d284571f355db60fd860304755dae7d785431f355da62ef9730a50b4a1416a576789ca1452bb2c2b110255d8e2328442aec30fac26c8432aebf00f4040575d89ca594a1a6c2ef06995d6e0e08194aeb307140b6575781360264771575581360a8c13487c4aea7413c18590a6a763044c9d857518cc6178aba7c3750cbe51eaba6c10f036e077aba5c5b70c421792ba4c1fb057e08e2ba3c11124995d160db9660ae87043c0ef574189da0fdc225573f80225cf600b918ca2bb0af4956915cae770fc464657158cb65c52b9cc4e30cf55cde254857aae6b16342bb5733858e08faac5c1412b2945262c5958b0ae922668a486a1113145268a486e6ae63018c10e54cd846a0852652c6b70aee15ec1ff8c8c8e33533438c4a098aba2822419ca071949160e2c181810f2a20cab97c65d252d546634c95190b995cb633491dc99fb13540d98cfcae5712bc2ba438f8fae48e20f8c34703e20e3c93056f78b66210c42a96f70b9d4e569ca863aae53018c787543d896e50f2b93c73d0ac21be270ac2a51c2946d61b783630d5e0d9405195610cba19948da572584b209341cd5203836a028408b9202ae4706d40ca57218cca0b723d4c1b90f514a76034929c91eb028c04f829511e95c7e304938eae3b137cabb571b89a614ecabb571981460afc07b571789b20fac218420384c20974101865087930f4c1e4870ea66306c4998529f8c9a4a7ab8ac5b90ca55c16b8287f2ae27415418590aaae230404041570f8b7e4ff29f8c18d0d760d8a4c0c6b50d660634a0a836f27e1257e4c0838112bd5c3685885f1214d5c2e0c6836f06c55c2627081e5240d5c1e32684b0ae0b1f84b814e558d6639542ba570385d60d32b80c45321fd3d4e7a986e6adff01dc03a904f0a86415ab7ec07500e61ae43588330adf70bac3a756f985de0dec18656f7ad8e081c1218296a7f70db49fd53fd8cbe4ff2b7ac6132be91d4e0f2875311910e560d58394ad8702ec9e351618cca4582231c36d08c554ce32e95329f7f11bc7df50678e6e419aa5bc6632d850896036822487270ad41c9539d821a4e72994c2ab265148462f894b7242208b2903c5f1240e048ab79c45d00860202b78d30f24790b6616c82d701ed419e36b872d0592419ab77d1a3295d5bb636e86890e5d5bae3348698add3018420e56e7822e48c2b72c24d06c95b8e0ea96daadc3500c37356df894215d2b6ec2bd29495b6e1d183a101ed5136a26963eadb33e0c73a81711fbd5b5e02b808aa45b038491656d58ca63b6c30f56d1813e029426556cf8142))))) (q (q (q (ReplayFast.packedGroup 6 0x6f2bb6c8851d7e069c2338ebd00864a7404e976c910b2214c49578b80864a729b0c44f26c1221686a8ec309a607f4759820d036a06ec0dc8df31d5e3b1c75d81030a86221286ad46b2f16624c76480f301be4354c469896a1ab07f4759830b21aa1e348f681fd1d660c2c0d380f12bb223248f281011d623ad475b989d84ee4eb2c47c2b12f1561c69f38ebc837b625c0fe8eb300da069c8f180991d5e06f40df9870b10b08041325871a5663aeabc5c1b91d755db6ba08ec0adeb11b4bc154bb820251ae1068df2a1ab06dc0da8ead23ee3aba0fec1fd01e25db475c41fd841a07f21c9d8411d75091e304823a83fb07f47658ead1be6623c1c941fd9d5a03c40fe82392dea0c1c75f8eb9036a06ec0dc8eaf28d63b1c75d8247266107f60f981fb1d6a07f406f81b503723abc1b48ebb1d720d24bc58eb51d623adc14a826915bd091e3c3921730e2078c0f981fb1d623ad4123826704d252ec75b439383723aec0dd8ec7036a3abc07890d5047262741838ecb23ee138c15a878d310a1fb40808392a1ab06e475d81b51d5e07f40fd90d51d6905160a2808cb13b03c4c38d871047505868c48160b13706ec76358999c1a3af286ac36921a9623ec479897836e520ac47cec9311e3ae2bb6c31b2ed9625627084d709ba3afc7618ec108da45fac49c1b71d590e4e1c98eb6b123150c21b588f81e6037c07891631d6e1a5c761988d89064a6ac45c0111d6a10e42f694c8b1135d2404d8eb4b10f09dc16f5885824202640d380f10ef9620e1838238b0a3040c94e5837822a3adabbec457308d5db611c803302d555de08a92d8a72f13441f3849c8d1b0b1c27a868e841b3b24c418ebf2efa3b2cc1b868d1d8a083426f84d31d8e3b0c2439168841b043c8b28ebd30a23accbb693972aee08344068ead23da059c18392d11e7a3ac2c41c475203960de75c8fa31d6d53062f695a91d860afc75a82b91d6e0b1c765806b054203d407094c130ca20dc90998810cf618dc7648ec10c123afc21b8439089a0f94c1b8514b10303d407887110e263b1c2d18598ab530ae475b82c7309908be1a48182802706bc035830b001a202491387a7002608ba006c00d001e56a2c3fc29504d22b8ac3ecead30f70c9475d562582665892c3cc1e7055608a28f8d1f1010561de9a88ecaa6073b04ba08ebea4170a8c134920b26064982c3ac54322e961cec20912d30e3180c764586f8c9a15eac36c4751d9161ae31a8264b0d317b4349586788ae1164761859b1d89619604d82ad1011618e8f8822ca5830a941558eb725823ad2c30d47d30bf134c26884d71d7e3b04765982f2e8151861fa9460b0bb06bcc2dceb906363ab2c2cc13102d1615675698499f1a3abac14c4812dad5db615082a3054a0aa475a8eb32eda3b2abd8c1e5054a041427b84f11d8e3b0404e84d300de6114bd8880d242647b44048227036206b41839828af63612476454b5b08a01bc75b81050082020c3b091f52f623acc15281e53076089c765830709ee13c47638ec1296a60ae0d881ad305360ac75657b1b08a3adc082804101061d8440284cf30aa17b4c2b8ecb09ee13c47638ec1013a5c5c2a18ead2f623e341928eaf1d7606acc1458578d2e3adac2ad2a71d8213c4c265853821e51f46f998450082611ab8dc3cb1d7145d60b78eac8613462c071808c841b614475982a5021e01bc34691651d8a3af41f28eb925a245d40488eb10076121c0f28ec309a60414b8d8309100e203475792170f3a47b4113830706163aec10683cd28aa3ad2c28d77d1d960b1c301823b004245d2bbec6692efa3ab4c2898531d6d61469e18ebd09c24e5c3468ec52aee20348f691991d62615415c9850b0ab3acc15985f103ca08bc75c830b07b64dc475d5853821e0244243984aaefb043cbbe8ec3090e0242bbececb021e45940db8427309a3adc0bc919922ea3b14758801d2efa03d4c28d255309f0f6c75c577da5725df2c26c6971d95612e34b8ec2b0935c5c9cbd849272e3ab2c24c53b0a863b1476384890b3e1592c23c1030105611622b8455089e37cc76291711d79610e18d8eb8b0830c5c75c583f88d6024a16dc0e305820b6ab01c09b2c0548269048ec8b07b005c091583b820a0accc1cc4571d455d76259975cb06f12cc75e5835836606ac76385711d5d60ce76185ed054a4e943bc84d309ae3afcc18d82f1d954e96001800f274960be3008ec8b05b45fc76052b39d5a520c959582ba7963abab81c1a702d908360f38269041a4984a1097028bf317fc2fc475f88d21d7a7dccfb91d16115c87d4fb9889e114c74f4ed3a26a316a619cc33070e319a766cecd04da09a47694ecd9d9a09ac7dc4a0994122f3a4ebc9d7028229a2c14c2a72539609e68e97c11a414b5636092d4b04b159c6db58239be237642f88d90b043018c211581d8d7e6072c0fc6bf068634d2c0ec3431b5d5f0602e86c12f81606e410881509395f061f897c0a5af1b0401092d6b0331afc1a18d46b02f1afc2a78b74b02b37542968d4ab02713d42255811a992531c14e580f8d7e0d0c68c580d896e550ac05c6bf067636eabdbc05d2f6d005600a843093bf277c0a08a8e93cb279454a580986fe0e046164feb82e23faac03d6bb01ed601609b8194ac1b2be4b068b3cb0070bacac5580186e60522bffc457089e3a32bfed5310835) (ReplayFast.packedGroup 6 0x3ac434b92091d851ed6043844d23151ea601a87a909ae13847618ebf31463b223d4d4bb003e1ea46f986971d9245bc76147a98efe04c4757809901a20ca407a8035028a1ea475f85f1270a45b23d4c44b231617b422687788eff0ca407a80e102623abc09a813301a200d4013802d018e06b40d58ec71d7645e41068fbb058a3b2c6f98eb71d661dfc75f8ea330761134c3385191d851dfe6968ec9230a112a194c02d004e05143bf80f728fa0ca4765957730ad1c9e76085ed2e810ca6393877f0d2634b40a28131026604d43da8ebb25820ca476085ed0c161ea475f43298c92193419486bca5831c9c3bf86908f5300b401381450efe03dc07c87a91d66034426c820d28fa61147028df29f9f0d147e747278f6a3aec09881350e5615da194c72706521dd23bfc131026a1dfc75f84f309da15f23bfd2fd1d861ea4759973925823ad4267806d02623abc04c80d1023660f476584f71d8e06b4981877eb07b07ac26781311d5e034400f81230be21eb4b01880f035a61ac76383eb09de3b0297ed73925823ad426780e30f6a3aec3d48eb302623abc068802d09ce4bf42748ebf1d963b1c2f881ad2c055ce609881352eda3b0c27484e50af94b063da8ebb25823ae418c9702a583133c3d48eb300da04c4757809901a2007c3bf878110121e0c3cc91ed242620749608ecb2e7213b42728ebf1d8617c4c1e986b899e038c219886b30d55ce60988eaf0132034426787a91d6601b43bf87990f0620749608ecb1012484c071811b003e00cc760973904ca0d147e78ec709e613a475f8ec30be20fac953843330d737cc226808cae733b04267809901a201b43c1881d0c6a133c24d52c1899e046c01984f509ee13c475f8ec71d823f3c1f592c08f6b5ce43cc87b502623abc1bc8135026600ccc37986b1d6961be0d5811b045d61aec379842ae731ed440c81311d5e06ac3d48eb300da026409a813301a234b43bf973909a6134475f8ec10c165d02b9cc7b502623abc0d5809901a21ea4759806d10321dfc0168027028a133c42bd47d01ed1c9639286bc9033009c016814501f25db407b84eb1d851ed60988eaf03560de43d48eb30266034408d8027005a00cc0a28ecb0f6a03e4bb680f71d86139c27484e51d7e3b1c76085f10e264c0c42b88192e72221c31a98431d694c0e3cc81808f6b3b2c3da81311d5e026406881ab0f523acc03693030f0620743c0883723da00d4c358ec7315a17c475f8ec92e82111cc518ec108d23b0c43f8ebcb15b1c4c1bc87a91d6604cc09880d100660514b9c863530863ad49c28e00b0d74c0c01a935b1d7e5d643d48eb30be204c4757809901a206ac183916ca607138426e93028f6b05143da86e102d91ed62f68ecb02623abc0d583790f523acc09a813301a200cc69686bd0b7e610c75a81eb06921ed412586371d82580c01a8027005a051426784d709c212c47618ebf0a164d023dac11b0f6a1e640c1584384ca55ec12f47a9b0861ea2960c49d068a61aa4b1c14502d90346150803301a208e44b18ecb01a234b417a92c10a461832960c0d105424626019823a92c70344150803304720ad475d984101a11ea601982388c23058c8c497168c1b18343084277aaf61d241b440d1804e00b475982b1054a3aec75b80d11f75035e291986e81a33acc1528eb705623aec15082770f520acc76584f11d8213d475f83eb09ee3b1c01392c11d860aac75a82a51d6e0ac475d80d701a2033408d8035003e00b41a2966506ba0d547578fcf0f2e1e6c40e849d10fe18d475e89631d6207943a580411be64f0c764427785663b2c2788ec109ea3afc1f584f71d8e0aac75a82a51d6e0ac475d80d1019a0a8408d80330d06097c1328277068a0d747588eaf03ca3f3c3cb874b008251aa960c2b31d96051427592c0b15706ccb8183191d7561560d881ad30a9531e03480770a961354bb681451a5a20244098765103e5bcca639483014a0fdc276844b315605b42fd801f0a4658cac55c0692eda051441a8537315305a4756581b89ae3b04a63863707ce606ac53c0370896111c2678ec9089a11d42348df31d7a62960219040b14711bc9a058a185e65884b14589f89ae138426e8ec31d7e3b04052886eb13b0af407b82e309ee537ac4dc4d7056a2022c4bcebb309306bc75681ab3091623e0a28168af170adcc4e41fd8bda07f2b8dc4fb028a083408a848d0b3e613c0ef54c7aeda3b049b8c4d10a0148c615e92308e9b1d340d98ebb2e364dc23a6c4572eda138403782af0136204c3b0988f0e9a17c475994c72f151d3604d82af09c25db422b874cb11f5db422b85ed0e99604615c82df09de435476092a7100e2054c089871910e3ad2c08c4ef1d824a9c407876b08ae5db413b978ba5f23ac2b33c2af2ccd43562f690d51d660ae471c82e305be0dc4c0886630c560cdc75c50d58be23e8e76588859f463ae20fec5f129923aca0dec113012105160fe8df3037a11344428ebf01e6037c0a241fd837a435476188851d7e03cc230845d30e23b120ded0d51d8606f426a989a837b4354761976d037a07f475981a7041a06d40dc8df31d5e3aec04c82b10ef15db6081946a837b51ac2f688851d7e069c079976d037a1114a1d83ef1d823af404e978aaedb07f4c478eb2837b17b44428ebf01e65db40de8ebd31274e3c76441bd8086)) (q (ReplayFast.packedGroup 6 0x3b2c0988ead035202640648ebf00d6034426784f109ee13ac3c18ec11d8e3b0c407830881af005c76581311d5a06a404c80c91d7e01ac0688eb729761d443c1880f01ae13c427b84eb1d823b1c761830987d6150cc22843081af032475f81311d5a05140be80171d963adc0c18309060e08bc759830b1d763ae406b8ec70a8652ec0d480d1013201ac3a8878310721dec3ca811b078e1c442c443c7828a3f3c1de40d7805a009c07b8035003e1cac34a8f65077a0f1cb3280d706cd1d460988ead045e3acc184830b1d760c1c0c180171d9605f40648ebf006a007c013802d028a133c26f84d901ee3b1c760872b0d2a19341de96650ee90c260c180c91d7e009c016814506123adc0bf8ebb2976005c76581311d5a06a404c80c91d7e034408d92270a860ca69a88ec682ff060ca5d80171d9604c475681a90132032475f806b01a200cc194877b0ea205fc40a8eb5068a099431a864d1d820fac24e432981923afc013802d028a0c220c1c0171d9608bc75981311d5a06a4068811b05920b0c75d8eb506920ca40c14017845e3acc0988ead0352032475f80d10be2138400b87671d6e52ec3bc830b26ca3aea3b3c01701923afc1178eb302623ab40d4811b056e0aec75a8ebb06920c2c9048882802f032475f822f1d6617c40988ead0236009c01681450ece005c07c976d297610ac07b8ec31d6e0c2c27484e51d763ae47638ec107964c9c71f401781923afc270822f1d6617c40988ead0352026403580d10f021e0c8f6880f0ef21ed475b916f024637cc00b8007087205648f147b582623ab41178eb30ef23ae41858ebb01923afc27081a901a20264035877b0f2a1d9c08d81450796383a3bcc0c91d7e13840988ead0352034404c822f1d6617c48b6476781923afc270822f1d6617c40988ead03520264068830722da10ae0648ebf02623ab408d8027005a051407c976d01ee3b0c27484e51d8e3fcc760422f806608bc3b394bb08563ada3b3c7670ef20afc1628eb50ea23aea3bcc22f23111d9e0648ebf004e00b40a284e109a63b2c76182c72dcd08be019822f058a0e56c208238845f04c40be9369006608bcbb694bb1d863adc92382b927220bd41ed832e845f3aec7648603045e032475f8ecb09c204c40be93691d5a06a404c806b01a2046c013802d006605143c092270fda150c29d8ec71d8a0e543b38eb72532491c76182f5065e1bdc2b4847d2e351d9e0988ead0bda3aec76486031d9608bc03580c91d7e13840d480d101321e043f6811b244e0e5429d8ec50a863b1c41b80330ea23ad40bf834504ba436c32f86352f2619ec0a287110d2e16642cd8ec282ff04c475680990352046c068806b02fd1d460988ead013206a408d80d100d61d421cac2bf2b523ad47619881072908be0648ebf1d9613840988ead0352026403580d102360c1c3d48eb729765d243bd8eb50f2a08ba184c4cf09a6215a16dc4e71d8503261848df30ece17b4064830702623ab40688035266e3acc1858ebb1d720b6c06381b1035205547638eaf09e60f34a2a8eb503d608a48fa87610f690b6e99b8eb3006a00b40988ead01920c2c75d80d10ece17b498183091be64d9418381451d724e1475b83cb10de3b0cbb696031d6a51547578099231a1de40f2844d1d620b6c8c55385861237cc98187670bda034401a94bb270a13d48c5844d274a1de29c2cec91d9600d434b98a31d854d9615d82c11d6e3ad4a5d9602a66f1d9c3048ec8861361b401a801f06114c0e981985f1d854c0e01a84cf26054c9675d946f1d694b060988ead004e00b40a292c08ecf00d43b3844aa5834d9408c8ebb25720c2c75949638d2e61da3bfc35d1d691d9e0988ead01a2046c01a84cf09e613b42738ec71d823b0c0d8809d2eda1d9c8ff9385088d1d9e2738ec32eda04c4756806b099e13cc76381b101a213b4760809d10261d84064803502b214dc2238ec508ce11cc75e96f31be503260988ead01a2046c01a80c9099e13cc27684e71d8e3b0476181b1013a5db491385371d8a1d9c96084468ecf03242798ec702623ab426781b109ce3b0cbb6811b01a213b4760809d244e14dc762843f1d724cdc76440c9806a462c098844d2e72461c3b3820d1be60324759877f1d6e4c94a5d80868f1b5c7c764477f806605143bf82b912c503261068df32e72461c3b3878d23da1134068986b30de3adc064877eb0df1134068983db07a020ac35d711307b001c113573982623ab4b9c80d503523abc09b8139307a4bf4761583d8efe3adc01a8d2d0896182cc26573982623ab408d815b270b08346f99325a9064b062388ec88eff04c4756806b01a200d496082b905760adc7598ebb1d6a06bc04d877f10125db47619303a3164bf62378ec88f171e2c70052c1804e00b40a292c892c7627c765861304751ea615c803331051dfe3d393251c010ca63cb87a703d60c2c113413186521ea476582c71d6604c41618eb523ca0c1c4b1413186521ea476581311d5e0b2475d82c31d6a0d243bf811b241348243d247a986521ea475b82b705723ad475992c10f4a4bf42f691f8a5fb4b043d283290f523adc15c8eb3056e3ad40f592fd02463afa97ec32901ea00d422552c182623abc19487a91d6e0aec75d82b71d6a0d243bf811b24131e540c147a98f523acc75c831b12c545bea5d85f1085e) (q (ReplayFast.packedGroup 6 0x60ac116c1b1036661f20fecec9314e091a0eec2a5297600340a287650f4e021cc359483060e05ba0c1c4fb297660ca0bfcead035e4aca098c5b90bd1046602082a929763a8c0418eb30ec201d43d78145055251647518eb52e323aca064c8851d6e3b240648eb881a30b1c30195448193058c7628117297613ac06881311d6a1d843d781191d660b1c0644163822e13acc464131841a37cc275800d028a152c098808702d2520a098c45f08b23af475f8601271d0466006814523ea47e48f285ed060e05ac756830b1d760b241e6868f0c6a4ca2068c20d1be6045c275814501460b0c67692d900ee019c7568ebf02323b14a41853b010e4b1c0684119890624e2068d7171d82381c32685ed2eba6262064c14500ea180cb8c94bf0d1e3ad4758863528b1023e1f7875e805b0034c4740178ff661c41f584dd100a07f42194013823248c2008c00d005e007401880a51d823b2426c8ebf0c0211bcab6400d81923afc00b8eaf001a137c26c822f1d8d0036013802d028a0034763801302c63b2c27b80f728fa032475f817f1d666114016802702c63b2c0068ec72dba3adc1068df31c2a17b40988ead01a201ac04780130022060c99a81af26a23aea0b1c013001a3b1c0b18eb7011e04c4756817f1d66004406880c91d7e17c4184416381923afc0bf8eb3001a3b1c0098027005a08349498df330763b0a009c08f02fe3acc0068ec7002e3abc0988ead01a2046c2b88ec1013a058c0098ecb05923aec0d792ae8027058c00b8eaf001a3b1c2b88ec1011e05fc75980c91d7e04c475680d10be2004c95f8ebb0c6e0b0475a416381ea023c0068ec702623ab408d80c72eda52ec7618eb725820af415b81631d963ad43c388150725023e0bf8eb3001a3b1c0648ebf011e5db4a5d80111d863adc07a92c1057a0adc7658eb50be23804aee8392811f032475f81311d5a14ec762817f1d66003476380171d5e009c016808f035e3aec106859f085637cc76581dd25263b0cc1d8eb7294a0f3c8fe41dd8b3e038407a92eb0742062c0ee408f864e05fc759822d060e023c75d80c91d7e0034763824102fe3acc00b8eaf02623ab403580d10066580c8c68eb503ca0d74a2994551d62526413383bf0f8a3ada120c5ed0be261da116c08f1d760034763822d04823b2c0c184f70e5661a41ca408f81923afc0988ead0a763b140bf8eb300d60344185822d04823b2c0c188090eca1e9c1ca842d1d922324c1e808f1d610e56068817f22da3aca047c08f1be509060bf8eb301923afc06885f1064e45b2116c00d1d8e005c757824102fe3acc0988ead00d6034440487a7045a3b2c16191e51d6908b60648ebf01a217c4116417f801a3b1c0988ead00d603440bf82bf058a0ae41638eb51d763adc765809b035e52ec3c1881d0727005c75780c91d7e15c44438ec082ff0e540bf80c91d7e04c4756811b006608346f98457231217b421b880b230e08e4183955507250e560bf800d1d8e005c75780c91d7e04c475680d100660e540ab820d1be615c476083c70ea90e56a3581311d5a0034763801101a2046c01983270efa06bc75d8033072910ae27b872b25d50c9e0068ec7002e3abc120c09d045f15c4760417f801a3b1c013802d25263b0a008c027005a051407c976d01ee13a4761400d80660034759817f058a620c0068eb302fe0b140988ead0362032475f8543002e3abc09c813701a2046c0198d2d26621e3c407822f244e026c04e80111d6a3b0421c835d0bda436c120864f064e1af2117c033085505fe0068eb300663aec0bf822f29763adc15c842b88560f1e2f6823a845f3aec11780c91d7e046c0988ead02fe4cc43c7880f2402003475981b10a86005c757813700d60344019922730ca004475a8439057e17b40c182411d960cbc36f83bd8e2626e2117c0c91d7e046c0988ead02fe4cc43c7880f2402003475981b10a8601ac068822f244e6194c45422f802e3abc09c8d2d29763adc15c97790bda10aa0bfc00d1d661ea475b94bb060e04c475681b101923afc2a18033047a530411c400d82623ab4006830b078e3aea006c17f1d6e032475f822f1d9617c41de81311d5a06c42a180d1023610ac0069226878f05fc75b80c91d7e08bc76585f1077a15fc0a283071d720f2c1dd909906810ef60648ebf02623ab408d82b705763ad475d830b0f164cc2184c0131d763ae41e59254845f05fc75b81311d5a06c40648ebf0a86005c75780d10236051415e88190306489c183830b1d760f3c08a83b30312075a0c1c0171d5e00cc04d809d1d6a060c760417f82fe51aa0c9c5f101ad05fea5d81311d5a06c40648ebf0a86005c75780d10066035c2f88ecb1d9205fc04d809d1d6a3b0416181838c9a064c132417f82623ab406881b11d72032475f8543023647fc9139483060e0c2c75d83cd2519035e9f5973f0871005e0648ebf02623ab403580d1013206a41178eb3078e3adc06b94bb0bda005c763854309be1e0c407973d0871005e01683c71d6e060c013814529760c2407b80c91d7e005c269947c802f005c765817f1d761cac1e38eb703060514a5d81311d5a06a404c806b01a2046c3bd87950b120c1c70483bc8b1302641178eb302623ab40d483c71d6e52ec06b85ed01a245b20bfc3c702fe3ada1e3c0171d96009c0168145057a20649648309802e) (ReplayFast.packedGroup 6 0x340a2881310124cd43b087a7010e089c0ac98a88233005c75981eb0136134c1068df301a20a94a5d8069001a0514c2488090f4e1d14113401781a207f41638ecb309607f40688119089a0afc75a809b058a3aec1638ecb054252ec1068df31d9211bc23c8ebf1d7a13840218083253a1d840d981ab002e3b1c1178eae845b026c034804104d2079c04187610ed21ebc3e5945924c20b541be866f10250466764811925863afa08cc1fd057e3ad404d82c51d760b1c76582a101a252ec1068df300d2138411681191d825d741f884b30c6a5c5420f983500c61e0475887b728b104660fe82bf1d6a0b1c7658637045a03d4068820d1be608cc75883cb023108ce0f99464845b08346f98ebd08a608b40fe82bf1d6a034416682331c4a61fc7584233841a37cc75e8453008607f41638ecb09c20afc75a809b058a3aec150823301a1092e2d3856a846752ec1068df330ba4a72116c1fd058e3b2c27082bf01ea0344a5d820d1be617b42fe8233045a3b043538ebd00860f9422993de845b3b2c75a82cd041a37cc24b86370cb22d3c2298ebd28ca3ac414a826915dd07f603a814503fa3b0c9028ec1049608b475f424b83fa3b0c03a814509ce03dc0188ec90c1211bc9cd422d83fa3b0c03a80d1041a37cc0a2822d1d8e13a4b8c80f71d6a032476586370496113408c8eb1297e55a4490424b89d208346f9851930ce242a116c1fd1d860344006814501923b2c11682a907d6136404e94bb041a37cc034800d028a2024909824b10f60f1c21c424b855252ec04e820d1be601a43c1881d0cd61272116c22d036245d20fecec901a207f4120c603309907f60fe8ebf01a20b340a2985704760904aa240d19d6e3b24068824b1d860aec75982b903fb18240fe42bb84963b0cbb68eb701a201dc16d81451d720aec95e8393099e13cc27684f51d623b1c7608ecb03ca0274aba82b323da12f48c642bb9d72092c761976d1d6e034403b82db1d9208346f98069028a3ad404d82ab23f21e9c8f682bb07aa03dc26784f30f023b1c25ed8ab2abe3ab21eaceb5014a24741ea8ec085773ad404d976d041a37cc03482bd05763b2c75d989731350f562fd86010cb23b2c31b892087270e4c75b424b9d6e051476480d109ce0f54759824b00ee4af475a81eb08de14640648ecb1f7e0b6c16e972104ce12f43d292172cce60b225ec2dd30f238047588307050e3ae4a3d833a87ab0ae4304954484973b2406884e708de34b409180c91d96051403b92bd1d6a0abc7df82db03d60b7c15d83d51d7612d425e8ec11d7a137431b83e7093a205c40d87a70f6e20dc700824b070e19ea068d84f01a1048e28a91430a3103463a88ec901a2048c75f820d1be618e476086a71d7a114c75f8ec90246034431c8ec10d4e3af41f280c90b123b2a353c4790a8918e675f80d101923b2c270812305b60fac1e58433100e485c17182dd056e099c75a81eb2ccd162627092072e1207ac758978b1d690f2e1068df3089a116428c85a71d8903460918ebf05b6051476186391d82034475a80a3257a4ae475986a700e63ab41068df307961d541588588879706bc2c440d19d7e0b6c1068df31d8618e476092a7101a47b43a680d11d660aac70083cb0eaa0c1cb818eac81a33afc16d820d1be63b0c31c8ec1254e201c40a81231d92051406888871d951d3631c8ec11d7e3b0c3a68751a49a3aca3a6c2db041a37cc9538807242e07ac15587550f123b2cc4b966705764a0231cc6391d851d16183830b22e91a9e0a288db257918e60918145014a4ae47598ebf0c723e8a1e5c4d3041a37ccbb680691d720f2c75d9897061661943d38e008c730acc1068df32eda60e227cd74923be0a721eacd2d07a9048e16d8ebf041a37cc69686391d86048c9bc878909e23b04953880f0ed65df40208eb105160f52091c4cf1d7e08346f982db0c723b0cbb684570e8a56ec07a8d2d1d96048c75984f91d8213bc763874d1d6a559c17183d587aa3ae227cc4cf1d7e0b6c1068df30c723b0c22b976d2b761d1476581231d663b2424b981109f118e607a86388d2b18dc4334639b09e4e422c4c3cf1d750b6e16d8eb30bda3b24c2787891d9617c475f8589287618e47618fbf22b24f1c16e4639b09e43f4764984f0f123b2c16d8eb30be23afc2f6858928763b041068df31d6a18e48ed8ebc8c7318dc26e804308ba55bc2e5862c8b13113416d8eb31d92613c3c48ecb056611bc2348ec31d7a16240a28077257a3ad42f6974130363b0a2c4c4f309da3b1c760809d08d23af42388ec5089a08346f99855298d083e0f28041308e083c3d087688a8319ac5c442db8bda3b240a282b92a8a0b6c86a8ebe85b70ae40fe82da845708ac29ec04123e110ae407876b308d07fe0ff823a878f616cc3a439580ae45ca1c9c2b7310d0c9e23a860928ae11220dec48703790c26269844f2629091e75f8eb306123ac4123984c86130a94037976d099e038c00681450d2e3b2c27884f71d823b1c04e83eb308a61543c08813101247b43b092131d9210c4c3a8535060e3b14c1e93b91be5091e16680f5028a5ec4a5a8df284833b2c2788ec109ee3b1cc2283eb013a078c037976d099e00340a2822103e607ec7588eb5054609a41208781101210a43db921328b210c4219863930ea150429e85430d4e3ab41a3987a8483)))) (q (q (ReplayFast.packedGroup 6 0x2f4070810d2352097a0c1c65d0cca0e6a0bfc10d0179055e332959a82ab1ae4358832c828b13540d9881282330b24a55400989aa03fc0c0879b0f3220743b98499001202aa064c0c920e609b481a40c984de09ac8154011813e0dbc008402d821609e4a4e4017896e030a008c0b719dd003625180078cba4f5a002c0050022045475b82a71d760a8c75a82a91d960a94c398eb2800b0044c3080051d66005c75c83172625001600b8eb9079a08346f98145000a3ac40f2801101f2038400b80070ec247d41138307001a1ebc0648eb724163ad4114802d1d5a05fca2a822503523aba006c0051d620794003876123ea089c75c8017002203e41068df300d2055440983cd0305001e0028eb1041a37cc020802d002203e4071807f290651f406a977d02323af2002c01101ba08346f9800d000a51f40ee876101aa3af400387ad0f4e47b440781570136027475a97291d81055e1068df3002200b4756947d01aa3af4a4180f900d22024aaf81571d8e396475f845726665df2003c011005a08346f9800528fa07743b080d51d7a018c00380171d720f34a418227060e4a347644007841a37cc06a8ebd0022037406d800d03c6001c01c977d07de3afa0eec017041a37cc0168ead000a3ae41e6801101f201a469691f50306204c0aa81a90362089c8f28eaf1d8e078c75a945311360d74140932d2c3d060e04d8099001e3ad475783dd044d001600b8005079a3ae2002c0c91d6e005c0168ead002203841068df3028a05fc00281a903623abc763947d03061d848fa81dd1d7e60ec7658f650e560c1c1dc91e50efd0776008802d1d5a51f40d88ec7002e1a5cc188962830700440168ead28fa06c476380f9041a37ccb7980871d7a61142308ebf1cb23b12002c0c91d6e00b4756801101f2038c1068df300d2204c40491e3000a1d843d38007010e08a4226842d0bda112475f417f805a3ab400880f9041a37cc04d809901963ad475783dd23e504669f38ebe802f0044c1b801101f208346f98069005a3ab475d81af02fe20243d388130ec2038c0ee8ebd002e3acc18595d922da61ac0c185ed00f65df49958ebe802f005c0168ead1d7606bc1068df300d2004407c817f10261d840ee8ebd01c2391408c8eb083bb00441068df301aa51f20bfc017005a3ab475d817f1d660c2c47e417fb112005e75d801702fe3aca08cc01101c604620bfc011306e05fc04d8eb5002251f47648241299105fe0168ead035e004407c820d1be601a44098761030605fc06a8ebc830751f4008417f805a3ab40d7820d1be601a400880f910261d8407180dd01b600346968eb906260c740688eb10233614c3c68ebe81a307cca3040c9822a004200bc02d1d5a3aec0d7801101f208346f995d9060e00b47568ebb035e004407c80e3041a37cca41947d022a3adc00b8ebd27ce3afc22b822f0006003c9c99710802f010c06a845d253a1d8400791f5044d004600880c91d86046475f807701a200b475681af035206c475d8eaf1d8e02848bc984c80230324761801102323afc06880171d660a941068df3297605fc75e804308ba4a749d2809d0e4d05fe00881191d7e034400b8eb3054a08346f994bb00d20fbc0bf8809013a3b040c185ed274a064e226917e8307046475f809d1d8213b4c49417f82323afc0bf918b01923b0c08c8ebf01a213d4c26417f841a37cc06880171d660324761876501aa3af408c8ebf089a119c0ee40d580861174c2340c9819205fc08c8ebf046603547608ecb02323afc273814500ee05fc0c9818328de3ad431b80171d6600448fc87a5048f205424d419381aa3b0404e81191d7e139c008807701a2005c75982a529760514123960303264c92123c1191d7e05fc119c5ed2f05064e00880d1002e3acc15294bb001a05143a2916c83073aec0d9824682ff046497e8ebe81ab04640c98ebe802303540088ec281ab060c76380d1002e3acc15294bb041a37cc01680d502fe3aec08c8ebf00ee135c2688ecb1d8202948bc401182323afc0088ecb09ba3b040c9d2fd22fd00460c18ec701a2005c75982a5297608346f9802d01aa05fc75d81191d7e01dc00891788307034400b8eb3054a52ec1068df3005a03540bf8ebb02323afc03b814509aa138c26d8ec31d963b04164920481ab133c08c8ebf01aa3b1c26a92891d850356c4a8ecb02323afc72c8ebd01aa3b0c236982f293d03561068df301aa046475f80d1002e3acc268845d1d82060cba04119801a051408c80d503250556183800d028a05548ba41fd89ca1a9a0abc00d028a055cc544119802e3acc08c8ec303fa08346f980d1054a08cca5d8e05089a00340a281691d5a06c4123d1691d8d08ce0068145032705a40c941fd8be207f20c9c1191d86064c0fec0c91d95064e1068df301a2005c7598ead02323b0c15294bb1d4613840c9844d08b2150c7628ec70b36459a08cc42701a2005c75982a5041a37cca5d81453076091c22b84d31d9638142f681191d6a028c16180f700e63ab40fe8897045f01a44098809253a4cd43b087a7000e021c0ac822683fb06bc1178eba8233005c759820d1be6034415284d32976115c70285ed30763b2c2138247001a046475d82c903fa08bc756938b01423abc0d6927f1d8d08be0d8832883fb005c75981eb0136134c1068df308ae034415294bb00d2) (q (ReplayFast.packedGroup 6 0x3976bf98e6a9047020c847803f00090f461b6825525610a263118df4834f13c4b834087a2864f849de400381463972000cf851f02000400184751f0d000e0438f6f022a385c08184d500da11346a385012656208c40f8f5b0eca069c82080d5211e000c7bd800510264a54144921b05620acc1118f791f120f449bd41a7834e06c40d68f4530b23d52043ce1702061354036844d054a4ccc411881f0eca1e9cb88808701aa61ac0018f7b060e204c23381ad1eaa4f2c24d533389aa4cb6226850080033e0426a844d1efa4cb470b80011f0e11f4c528f7a8003385c08184d51f060004820532d9efa3e0426a844d265a484c411850101fe0224002532da65a3dec8158f8309123e1a996c4811f0d4cae0209040a65314dc0ae435b837e0d6cc02532788ae3852903c0df01e6146254bca97240e2aba8e6d1cd0dc94c961b58360a27744d489d9462a62f49fc19a5315ada62c2a50ec4ad25f9285e98a8a1d0a9e285a98ac5510aba3122317c62f21a53d667ac8004a6270ed4b329440a60703a425685790af645e435b8658a5fb162c2bc4d0b8e5e5b743984d099a12342a77fc09b012e3bfa97ac2552e293f9629a85371fc94b9e26483d709894b661ba8a64a593562ca3452c38dbe16346fc40078952001a960c7b50c3d4afe0be9280a577094c2e38204a567386c2098630861b0c341e147df86f61f7c1a652afad6e4e4294fc6a32b294a6633e93d6a51b188c2f9528986fe48aa940d705078549862098130a4bb16b4926c57f2a41492e0dc8798a48f0decb704f47846e0cd270cce1902ea3d1a918c2c9077148ae1e1924b248148261b6837124c64822913d5010fe548760db89e2a42f1a049eb5211a96e5a4a54bca97240f481c55d83871531482e226808293c75dfc0eb47f5af66278a09dc13b0fe94826a068294869b0dec1a6520786fe0dec55148978d72225a900c6b905ea5a4a8f9d5f50669478e9d884cca3bf17a423485e4a38b55342ba51bd8d6a1abc35d988498971b2c3628c4a9d2b045c74a4ec1910a3b028c6c2a528cd462626f9890a3071294bf4517583764e1a778c0331de145be330940e8a4b172c29240298b9600a28b3c4d92b891dfe355877ea287134c9b0468d8c261a32889c1b7244543b604f92baa1ab03ecbaf508f807a5e22839c4e5287940d6278929ea05714d4b8e4ff380ea5c62012c031004933263718cc89f9f1cf490e45918e72164205fc19f017d3f2632d937c9f7f025cbab4fb9821a5efa7dbd08f0c6533be1b78cee9f470bd4b164f118db24972783c2b324213bc600f9182804b00740124cc98d8a3322508ca2f14213b362cb95f09d970bccb144443a2fe110c26446f182121bc2749c05f238905760d4815c815b09ac056454589ca1512742c2c30c9a4fda708c6b31c21107e20f8fb908b211542288e88883f107c742845f08b63a4a742d0ed08c23a1220fc41f21dd3b26adf90bc8eff1ac435c877e9d8f0b1411f4ec5859a530a761c19d09913b061cd8ebf8cca558275ec5cb0c55206e39d881a9d7707d4bc24eb9892a4cac2494eb78c4a545a75ac1bb25cd3ace11a8204861f0bbc1874eb1a90a1b9a757c671076d3ab633294049d2b13ac08c441f883e444a686c58d21311456bbf85150b59342633686711a11342e685866b1a1938fe33084a50822132a707c7a50ede1eaa39ac5970af215d40df86b30e69382670480f70b2e565a704c5950d0650b2702c36f031a03026f9c29f052a0db4bc24a418aba2902696c66d271a54e267fc6570ca233a61618692878f19c41e34a2f8ab215742a78a2e948b026c915496380c210823f6c7ed1d9a3b4249cc11503bd248612d8204923b1afc39f954091fb0bac18148db86de0634b1148c9a95e179a44dd5eb2891225e1978331058a07fa443c5db0c59206e40d8730861b46f418648858cba5582098c65b026121b6177886c9107082c41f91cb2fa2173a43dc5af0d42540c329486f841a1adcb9b4857a39a50420eec5b9041a1984098953303ea016c13f81dc906f180cb9945918dba1644343872c903b104c2f5481b8e760f8cb6e872e9033239c5ac480d80c2525421047ed814e3b347db826f1f911f1607f803d2b6a4a9a3dbc0a704d6409a3dac3fb23151ebe07093768187042406147a98e8255023d0c66d2d8d1e6e36e87308f334c5c398478d80be016c0d2478b848a59e23c0c63d29ae0d2a05fc10900b202fa3bfc3fb088d12e630f866909711df62c796348ef31974ae547738d52450a3b3c03704ba098c16186448ebf171c106475580aa022a3a8c65f04aa0db414e474d8b6e188c67f4745ad5e1a6a395c2d12cba5a8434d46398aba18e2393c0a500ea0b1cad246a7814a13bca5140c981923c4477882691e0d19be382870d07c518e62a88ce88b13142426644dd9fba3e040b88e72897b284c522449badb2126c7a281771c55126e0ba81731c2d112635986bb065d107e7dc845d1d290f7636d83d59f1a0cba1e5c6650a290f1e2d8951881a301d40684393a5ea0bfa1bec66b0d310ca633185e8863b19a4b8a422786de089a16dc66d287d0aee32d825b2a464df2140c403092e5b0a120c2452f1d08ce32f97a9052e19a4a8f422f8cba1b743599737282e061c1174227a82a089c613422faf261662113cf032ce9089632f82550cad0836254937e83bb) (ReplayFast.packedGroup 6 0x2fee00086dd288a16445fd8df8979b0db493349b784aa587411249b186de4fc461349ad8d76309a4d4c99306ba5cda4c9c65d0952083432a85bf26a12646a0b97950d6e257a4c7c54f1975262e27b859892fb2184b31495f89520834bb8857892af18c42f2495380024e2cb9580388c93163435b86b10aea192448149499d3656ac3238e90924f0dbca154923950a082c561491980023e7a48ac0010b1a539c9b08902922714840d38902921f153c603490d8a8620d2484c2d115c5240e2c6945e91e7380c469d6a12cc50c76121831c91a33954b2a48cf8cfa54fa465c4a90cba505c2bc91510a460652462c65f0e1d2306b1a8798917b094405d88bd07e60ff49e348bd80020dbc677803906ba5b0245dc0011d225054128938a8c7b1b743cd872d06f219a41a586a50c7922ce33084cc916306d40cb81d691530c5cba44895a41a4632043c543010d21b608a90fc905b08d460245f5ac4a05a21ddc5b50be903be2d8953d10ee20fc43685272bb503b6a3c8ece8003244c46981d3000103ae0a094f881bb197c3294077848a2f3203acdf71dde05d43f640738cd6598a038c36f2bcd019e17383792e1500ae8fa87612e2100060338909122620b400085611245000600080670776246441689230c4a2422000c3bb00ce01dc03a807300e2225430c866900024f5436e958f0056037424988bb131626444c785570d922ef4800906d1d4e3ac40ac810104550376015807700ea225400086dd27aa563c30c866900ce01c427d80dd131626b44d484910d32100c430883f2a71037603b80710d92037445d88cb118a586c24840dd89f6384c89b402b912a000436e958f01d603740ef8ef500e201dc033899309261424015400180024f14076807700ea186407795f726a9225648c83bb912a22a477a88b3077622c2459c0eb01ba1b6c8e8972703bd0eee44a88a91dea03b42f680ef0d263bd403a8073292222cc1dd8fc70be240121ddc0ed01d60eec03881750a763a0c4af89b6916701dc03980711d3205d47fb48b181da03ac1dd85ed01de1a4c48188d1116619c41c090ea915320b44914895905a248c8e888a9000203ac06e86bf0de624542d8889511e624348a981d6912b240c03b80712046225443487f309f620fc24684030b9922a64168067115224243138922915320b449191d100ee01c424884130926037407785170bda03b40398ef52e4e1a4c36d88a9124e243cac885510ce2400a44ace03120520b6000855f8dc60d0a167d0e11fd104fe1ba80bb0cca0a7a013c3750cc651ea00dc0c701010006000813f1161000609f91d1059e240c0008913028604f4226807500e6006c2a588cf11821b242af851f11021fe4416857f117a254c01396ff1f81009e44a807700e6252426f8fd9004e0f0a4a9c10124d12526040876520260f0a45ec07700e601c471585431cdd20b62a5855f11021fe443a882d0d92151c1e180270b3e5bfa00dc8cf00362302013c07500e60de4185832b1165006e364854f0abe22043fc807500e601c493483c3059a0de4b3f4001827e4744013801b000222f4460814b0a9e3e0a45ec2cf027e233a000c075004e006c489814b117a3d8c284859f000104fe8e882cf120603ac03b807300e2009c00d814b09365704911859f027e255c4d881411e8a3df42a18f84827f01cc038801b004e052c24d859f00ea04fc4a4814100023d8a4a4c07300ea252209fc07300e2006c013814b09ba126c2a5844d00ee1b2c89a887710ea472c416948112a6147c0ac85471fb238ac7a284df027e41024a4c94912a60cac89b837928052576b898fde91f715a485b48598ad2126a167c06712120b3c03980751c225bf4b09897d22d61584ae042cfa3a20b3c8b5856112250b3e49388fb1206216431280ed01d60eec077869301ba0b8c226838100ee01d403890812162429c735904b059e0b4c751485990b203b407591a50776019ca43895c90b32164489549180ee01d4a48549d8b625962a4cc51f2bc9521e03a80732f454f5603b80750b7e19f49ea54858ef21adca0b4fe7a1c23f9aa41c4030a6551f635d938b04b60d9aa35c0612d29499e32f8255283e0d9435786b905e2071c387926727f90d7e35e835f2ee551a636a8cb8a8cf5b6c40d499993323a84b809114a8cb1b1c3658b18a8af1ae435a86bb0c365a8cbfa499993325ffc74c5453a05a1bdc819543daeb24c14a5c540fa2fe3c2a060c13901814fae2de81f30bc94f86be98b00a22f028488b53df8e0616b29dcd3b91e2e041478453b981fa03fc84351898842107433085f28ffb0f9418487fd081505860d8854302c24622774c097013a3ba221bc4e1086d494e1b68360a42b18dc9cb46118a861842625c6c9189543a6268850124a602a2780c09b012e027478050e385a2293231cc3e5242912f631c84bca1c3438c2a1853721c1438e871853b21d14e9629d8086a72719c42a0521580de138490a538f8e725bb29c6c6bd2717148c290803882771adc09d53878cca1622888c4d309ae1344888538595e20b445a1537d87e2104cb8a84b0a6f3015410d5287825e4a1a9bbc1bb0b594d962dc9217a42e33fa9b0c7391bf23a542d65337a50e051c2f453358dce21dc4288eb104d218f2999c6c7290d4a5611284f127f9486e02d821a849307ac15582489eab197c2e382530ca5))) (q (ReplayFast.packedGroup 6 0x18fa981c2f111b54b7e3a0914ea5b739fc2ba48c9a4a22322933c41117763a4c2db86e124cd4b2611a8e7ea58304bca574ccb8cc6332a95ec23b05720a5a950c2b927594a4e07080f50a2d390e72185e6a4d30f7c3874691846e1a42933d3eb2c9148c60df9230a48f0ae4bbc45938b924d9a1d8c6df0762164c3985223a82222043fc88770fc20dfc42b968124bd28ee2ae854f147548469ff807083ff11240ff520d8aba27e2101c2030ca930fe06f8c3e9c874b4424743d5874a0e9c07b427785e2390c1ea8276a40b0a5c90d829a9483153c5204e359f1a38d2704c7391c11480e7c68334a4030ea403851e9846a5b228e8c4f7138546361538144a2f30e04915515f895e1942075c55d01d5450612287a0a22f19b465d50fd8cfe1a0407b49db93b64f5a875c20104c54386bc3872ea1030b342314e099c121cb2836c0e1276d1a2e39981b90d15408e8618f1d21ae43347f180872171401607180f303ad400e39d83cf1a1540062c9868f0e653fe67fc8afa9d8b3b14ae4485fab72081c7e3466b848a19acb3c885f2cc53fe61058ae29fd30ebc9c74fdb8dae382484c4841895221027e3d473027d28e644c8a39160d384e1ba8e129f774b7c14b4ac1a7965d1246fc6b70d764b02308c26f15c5048e0d8811d0c2103be07788df158103be07788d102453eae0ea80f691a316344684f9f840e5122000c00128f9000e00080029e1f000488b4e958002519a749c001271939fe000938a8277000409d4e0980024d82686c0011d25342e0008d0a99df00049814ced80024c4a665c0012421331e00092009987000474a4cc18002382240dc00110350aee00082ba8d4f000435340118002004265fc001240932f60009460802700040094cb98002627208cc001023132d600097e4938700044e14cb380025f8a656c0012c6532ae000940899170004c034c89800233b2643c0012d050b6600082d8987b0004b6d4c3b80025b8a61ac0012405302600096dc97ef00046774beb80023c3a5e2c00117d51436000850c97770004b02450b8002142a5dcc0012cc92ece000966c97570004a094ba38002548a563c0012a6d2b1600092bc957f0004a524abd800251ba558c00129112a6e0008fba94e300049504a31800250024e0c0012525252600091789247000496d40f7800203da489c001228100e6000803890972144425418383063fe2091c913190e048c0778ab10e6e1afc4c08c829227237c56088df02461cdc35f80ef157a3ab45388a850b1a248c16894b92ab20de499f8a9a91bf048c46f86bf01de1cdc7608caa91bf048c077873711be244c2c6894892271afc39b89810b1a3a6cb3d8bb291bf03bc39b86bf195a1634a7f97951d9a3ab483386bb1381060e7fd86f71fb5048e46f8ac111be32d446f8cab197a578c077818306de33040c686c92d5a048c2928cbf2c32100c8e994bc8247048cb9b946b0a42108246fc0ef1462237c4898abf17562e8c39c851f158e2b142c6854f0b66556454d8bc515092eae1b68a71158e5e745424ba38cba1ce438786ad15871634a0b4913957a237e0008a310e7203bc1b7891313021abc354907113761c6c286856900021ce446f49819d5a2214292491381de0dbc2c68981031a53fc74d89131cfd28c6561873901de0dbc656858d1d9a26040c694ff2f2a39fc39686bb22aa0b0c4e0438f871e211a502c58d2e6a2e8c2bc49dba2fe187a091c65d0952597c8d440ef81de048c5a594e71f8d048e5a580ef1646281436b858d1bf20de455889db02462a12502cb2301de2d1c5028a3097275dac7a84a058dae16346fc83791a1a19a4a7387370d7e454c5d5872b172628125d5cbab17ee0bac10595af17f632225c9c72b02462e4a518c6d70b1a37e41bc87370d7e321c5188ac322a62ee416883c10fe6600c60447e3a77615e2091c2eb259103be5918c3b01de30d43f181230b1a3302091c12319812656332919282470004a6f8c3d05de1cec4ca81d51f3e3f7c6638cb30b621414b6d959702461ccc3598bbb0cd25cd4a0b817d29b2332a3f1c7e31981230600080bb2b925b0c90181a48fc72b1c6618c8b187a0dec4608bbb1f56332c3f1851f19713eae2c684a90c92505c2bc820d0d6651546fc47e38b6609143f148c18e7216348a991550d52230261bc3c104860b34a924c359696000461d80ef0b1a1ce4a738c3503aa32cc2828c372b2e5b6c43088630d661b0c399885110f2505c2ba86690dca125c4ce93c09967163439c85690b5930de00081d50e7213ec28286992db6541261acb23186a152c2a789150dbe32149238c36986b03bc39c858d0ad224542d686b322be5cd42ba93bf09663eac298910481df32ac7f4873b1fee152c2c694df29ce30ec5918cb3186a2af436580ef17f632ba7fbc58d122a145435991489fd332ac2c68b231966320c9238c350dbe24546fc854b06f2553a61dcc3b197a074c5614fdf80021b742c89596987732f45918c3b19871b7c2b489149877330c643924718753f1e00086d70b1a52e40ea83a32b2e59ec97e81d327753e7e00086a90d5a1634bf081d52db637e277ac2652f0a0b043974ecf8b7e5b52741c3732e5d395612186529c671994a7148418cba4a623f1c2ef06961f8ca3488409c5701747194e138cca02ec14e4cbb8eb65bdc34d4c078d460d2a602c13323d1) (q (ReplayFast.packedGroup 6 0x57ae24384ccabcf579c1c3838118c9579e615837f18615796a848e7f0aed577e0c695dd8a4212bc2bd550781ea541a3b3c5c50ece56ea63dcc7b19420dec62955d981c2038c3494401895e100221dc3f7087633faae8d7dd052d56fe01a95beab8b19749bf956d0ca155ae41982d1137d50aea1590aaa8771cf437e4203888a55aca1d80f50405194e3018652ab8320ec35285ceab7f12bcbf3501983624062683c99d1a0e18eaaddc4a726fd56deb468576893f127c20055b5852a0a7c32f9884ab6718ccad24e5d9cba3f5aad2c56b2b4956ae7ee90a90616414aaa6d5ab13fd3a9e753954d08be116c750554d9d1a118487f51238dd25532882c03508413a9e882912308ba3a9aa9bc9ff2a6e2c72ad5c9fd23ae2802acacf8d0655552eaa59594ab5345fca4f8f0aab4b578c8695591ab223922acdc2452665565e7198632aa431564a905519a0aa05d47e048ad915a5462acad0bf2c1e39d2ac8d04f08ae414aac7d17f0c023c2aab6c2c304b955a63298655014a2462ab3c5df2e6155861358086aabf421484184531cbd555e8568fe10616415a302c6050f69555607080f103b13aa601f803d00093a7672d8ea90c6e3a72743ce571d1e18dc743554d941a15545e3552193fe15545b54ec99d925484ae88e72aa97552c73984551cdd552e22c960aaa8b4d64a4f9098aa6f05645b55519aa3242daa8bc6212a2d548e33281ecaa4356dc2278e6caa3f56cc86555199cea114c85f4331acae0cc20a6c061029a258a654c54f0ab232a2a86c6df1229212642486e6a67b4ddc99e52fd831a4bf4518550187621b7ca7d858d12061f8c27884b1140a00d40ca54fb87524b0aa71c6df1205535641f88512a725a644ce54c785e2460c5dd54c1827e384c15b9884a977062c01c5467af3a29aa88bc665222d518662586e6a88b028c04f94d4a36f028c04f829c9e53081c9104ec58b66523ca5d94e89793153c5e447b3a7ea26749f782af0f65243e2ac890e9c8f0384c214a178dc618c22f5c58d2889054e33081530bd527de1c391d680cf019c3718a170d961b9c43b91cb00ce14b4a77948c93bb1b9c44087f91c05019e0338b1b00ce27f40338b070d961b9443b91cb2901217e33084112c6d019e42f89eb00ce217c58786eb11021fe47018adc80cf019c42f8a5080cf277433186c106ea217c58a92ff15ea1bac43b91cb163e53040a091d7161a019c18049dd90be1bac43e875b10ee20fc58b85b31e5254e410384031d8a2c4242fc9dd10be1b2c372887729f627a24eec85f0d961b9443b91cb2902293a42fc9dd10be391c4fb86cb0dca22043fc91359c06279a4fbc66306ea519c3608a0125fe27da723c85f13dd28a62ef95c890bf44d4514885f13ba1b2c37288770fc2472ca4094671616391c39c964328c144d6514946710be277436086cb0dca21dc8e583750cc64bfca408b0a94531b2c37288772396538a42fcb010d961b9444087f910ee1f848e58a292a02217c5ab4a298d961b9443b91cb14512ef609f886d1c2527765de9135236e277289acbbd226a293a5decbbd298e27e2a81c4830c65531e5de91b78d961b9443b91cb29022c0a5ded4c70d961b9443b87e12396540c5de8029236d540e89a8afca95b0a74a56829eaa030e6c8db4bbd8d961b9444087f910ee21448e5885f177a2c0aa7fc62b21a5531e36586e510ee20fca638851167a2ef459b54fba39652044ea51b7a36e5204723cadb1c8e2bda8dbc9ed236e279aa71c9ef29022be2a6cc6b31bf1535e0a089eea98f2cf4b0694e89d8b3b1409f54c18282495a67ec66d28fe475cb288cfd0d3128a65fe9481145144d689a88750d960ba4a3c4a85abbe2a12a5ec7af14e12ef65de85b32c3252ee1038403180152d621690c297f7539c5fd48bbaa1222ea056c0fb015952ae35b8576a8031134be44baba5ee2eaa9c5c6b5280120b62e1882c936f0db44db5175822e45d2778c0351de10ec639c83b0a5ef16ec9c54ee981323ba21eec33707b91d4e03687529d471cf497b422d854608b265ac09f1969160e0d685828577028c15d47b7859a1eda524c2a530d500260d68008947728ec52441c589de0712156c2b31d4507c615681f0a94b196cb0b45a18cbe1682659d2c51965321eb358c8687771b4c1dd4c019c263004b614a1f8cc217922aec54f0aba287aa51c6b311bd524687d90950d2e441aa00c6bb28025cd230cd7850c3152261fa9556a90f490488b887c9d2b1a1c74a547d816e0192a3cc5b3291e149c3a7498f8ab2263aa37c8810ff221f43ad82d12a1a598aa34c2d124bd2ac61bf91d6861f0e1c18743ad875a0eac558524b8e7216349258df881831af49b380c0a8cf19b489d546193e64e3c57e545f8e0a1c1c14b4bfb8b1a2feaa2bd2c72ec150ae7eb81751cd506260c4803898ab1b2c3638c54a8270644a0985790d763c0aa09c1910af550263579456a80716d4a6c4a198aba28628e2c6b1238950062c6835b1bf14ffe3628716a7e31b0433092fea7ab1b7448a53c78b1a07547ef53c5829200129dbd28b0e2d4eb673f818f0af546de12291b6a71f1b2c17481410aba53ea8e2c6b70b1a4714481538d86ea53da9add81326b61cb29c5c4112fd54af6a6492bca6c304d41975355998e3a4a99fc5b72b1a0fbcb2453138dbe438439782c7066918fe12297ad2a96) (ReplayFast.packedGroup 6 0xb8c1ba8a5885c759c437094ad00ba0fcc20e95d1052e0fbc05782e30f1208dc30f45bd8a9e31aa2b5c1550b6e03041948663251a468cb3896dd2d1a1b8c52c83750b4253dc12787430ad603cc518456b86ea44f492a829e8a3705542db80c10652198c94680010dc25b7436082f106da4e8402e829d10da0a7a17ec94712660dfc49a40c182aa030437196dd02aa0bf428d800116ae2fec564451bada619f42b585112bc632a217ec15505fa0306946874d0c465b04b6e86e300020b741a1908b2ad61b8c1a1870d0c461b842db90d308ce5b2411a80c114b10bf6b6e81550dc60bf44c780010d8216dc1a1851b16c216f446f451b931e1b84178979f0a3608d498142fd82aa5b74371865b02624a34b7782dd06860bf43748c8505a214b47b742fdadba055432d928d02621b8c37588770002386c37096ef0686296444087f9112e237c3f082dd2ce215a4ac7903d1f063b3cb6c8b2505fa1a04b51825d20ea2bca46fd5ad144a2fe40758c64912f0dbc0c696969067038c91688de8b7b16f4a3f8ab120ed16f65838bbf244631b228dcab32dc20b44539423197d64b6a0aacb5714b2055428d8739271a00041d886c10dc608c471a883284635b7452c81550e724e3436080010a360ec471a86eb10ee214496183792a9e32446328bad0f16323a0b2c2f124060d8a0aac51b2dba1b8c0aa8a17247e15744df8a410cda338a0aac51b14b25b7400086c10dc6285c649866306ea28ec19486b90d6216f41188343112e05549d781652ded28ee52c8c9306ea285cb6e86e31476146c000841711d23324bcb8cab2f2e1ac433186c10686225c11893ed02aa0594b794cc98cc6099c22685cb08fa120423c8343207a39d4864820f20aa08c611892bc99275b7428d8c9299530d0c16e8c1699271bac43e875b19b6324a50bca590a36000417896dd004a285c1788ef111b600840a58e04994b03fc8744a3b99525b7437185692dfd285e1ba818d194a4654194825128ba51ac73f498fa78232144c7968b0dd1146e00086e31c36146c31881311c3611f4a86451b8dc62964b6e8a171476146c2d08243137e157452093db291928ee50b86e314b25b744c68cc9137e290451d8a0705a219c47584a179c3604c452c81d122ca5b743718a17089a11f423c8469068642fc81e90c91cea4c4e269932a9c6b1b7c17883a92aca4c4c71a85f4adff18c41a190d2912f0d0c44b56a3a9660dfc12196a2adfb147cb7d56f7acd25bce9318296a3ab03d48ea40c191d2103c3608bbb01822e8ab76c23506695b9e58391d71615225e35b8896adc7074c52c5337a6ce4cdab70cacd28fe2d82a2ec57b2e7615da1f9c6e12ce210741f983ef28ba436cbc2861eadbb29640e98b56959354045644eb385e63acab6dc6e10e9209848a690eb01ea237a9f6d0db2f2e52dcb3481549fef0e5cb344cf199e249fc195481b873e1b7c40d400196222d5c52c961b0002296433186c106ea4bfc8c885a1049e26342dc97df0d961b9c43a913906ea4fb49db86690ca21df62568a3080032964b0d877d0a96386c09880010e723fdc2c68cec80032964360865b25be5f7c09880010efa1b8c28d928d14215b6657c8adb15ee51a458556d585de0d423beca590efa586e0e980668efb386c098961b0e72163467686e30ef9586e32d8a590d821b2c37288772fbe04c400087e1164a2d84a75831d2f1d33b623c847d0b591df639c961a80034b7c1b7818d2bbe4bfca358bb300021df467656d38cfa17aab60c6232d0d5abe2548779044a33fc27b80f30fc51c962548779041a094c01c8e7f0af6505c09b8724942f285c70d56ad89521de467f95d909d64b9a118d4c904623eea89ec0af016a43f489e53ed91021fe443b87e1163e2cccac98b4499b72b945ad93ed166d324e5e18c9319b601cc66f568fa9925a3ab51d72d2e295a862fc860b1332123c07756998a161332b41c0a32d055a566558e92ad07027cb4151e3a2e2478ab49c0db01ce0b8cbfc568d8146027c06d80e72fd95a0e06488f4ad0329c4b16567b8cfa5c528f1c70d0112478a90cc59b0a1a0ebc6fc51998112466414d51e5a3ca092690c8248a047544481149db8b7e276ab3ad1fb0c6159b612c80f6accb10440a9565f8d0a1a0c07b565985de5eaa100c2011de90e8639d83a12dd904ee35c813aac6b188cac7563389525cdc2bc86b70e3e1de2ad2c6b70ca14ace9598130ab370d04ad24833906628ec2ae959b247d41de1688ade9fd741dc7c38fe320b239e47f590ae87470e8c0ca50018e7603c407983a3200158b628684c8a75710642f44eb9a7561cca51aca351d7158a6833868eac4b2664077561f89e21cb2200c4010071587632b86510d0a525ab0dc5691fed56562cb9634aad30104bbe4f579eb23d5a8afd59506c5100673f8400a27b55a4051891922be00e228dc6e3148215744df8833147625ac338851a86fb0df489e8e1eac3316c42fb561789ee33faa6ac40309f646a29f6c6712cc531ee34c84fb29a931ce96183b10b1a538c1d793ed0fc50d361a69613225d21be121886e9587153c639495f8b1a1924561895f29b130ce63d98091865584e121817d10dd583ebb78e268a37146cb31560b8afe19a4a424619a1b61862b02c5bf28da3b6c30b560386c206fc1b34df78fda05c46fb55f782ee39aaaf8d37703ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x423a536c6332b35262e51b898a942f284c00880670cba12a45369299142d29b600886e30b96085c19d862b27c240fa50bc01105c6019c4c58a171866269a4c5c36f151e1adc4c54a378cba0dbc51b95a7151d28de0c69632944339944a34a0b8b2a5b7a4ddc65d094613ac262443b887a10ea4c7c6a72c3d17169a38f6e80230b8cb6e83730dc6172c53680110e76263c332899529ba4c1c357871b0b8a282a38dc73b06e60e744dd871b2caa47443974a0b86e61cec332930729ba400c504d525146e04fa4c7c2e30b965b740088a6d15161b8c19f95b306e623a40e781c90ace434c31586dd0742263c801850b182d1a1e34390191f651a1e0d481ad1fc1193e2ca86872a7d004617183732dba23a40e480110cca02ec53686e30b96171419f95b3141221dc32783e105ae13e416c91af0026142c0ab84ed2b3a454c3158dba8c9f02ec2e59525027e090c1038e3724a206940be8fb50c9d282692086e70d96314a327c83f0fc253a4583861d27f228822e2c37311d2072419f95b304120b5c16c850b0946055a104c6650176549409f8253049e086c20a969880274a3c00992a302ad00460088a6d05c60e6c1df85c50c9e285c5cb820913ee2e82327c6e31586282450c967305de5ad22e2c2e307362c1c630979d141603ac5d3401194da0b8cb6e83730dc6172c32e864f067e23a4ad98a770d5617142e383c917ee10540084a7786e6262a327ca6d2dba0b8c45281c9151229da008c5c70b8a1ae432e93250022193c2654a8f8952309a545c6e314125e74b39498b89521de4bca941313152a2635b865d0952505cb9b81990c1e132253bc2e3039e0724b6e865d09521de410695c521fa000c644802119fe232c2bc955d2a5529d625481870af129b60e982e294d700dc9854a69976e2f1250bca1718451dce3b98bf6946f07d477a49a7a3ba582c444473588061742171ca5905c6019c4d38a6b146e29a436586e72f3a488443b887d040e20fc3ad83ad0cba12a439a92990806576c53b4a69934e0b8c0338a6b14b21b2c37388770fc2257c55a834d15511cd6254865d235254ccb6884fb021a1a6433494850e6a19542ca966c946f29b453586cb05c61b9c44087f910fa1d6c4d38a5900ce2a0c32e84a9126a4a645348a37226253540924a6d94d61b2c171806714b22a0c54089918dce21dc3f0834c875b19741b682550ea202e40598991013e2ee46439603075a597c251865494d7269c1718a5900ce257c54f49a785c6019c5368a6b134e0b8c0338a592442081c53a810b86da095423187511322027c05c8bb9190e541c0854a75af3a29d453749a78d961b9c44087f910ea44e45418a9529b6518c4d382d10cd22a3cb878a6894d729b4171806714b229fcbce8a6b126a2e92535ca5905c629b453f979d1512019c92088810ff229ac44c820721020f12544c067126a2e72536ca8905c61b2c37388770fc229640338a9714da0d348bc8aae94db1b2c373887522722aec5528a6d156d2a26a3088810ff22a241718a9707852a261718a9894eb45e453e4a6d8b7e2f424dbc0b908411dce12d8c8685c7297417188d10ee629b44db8a8915451dce4db82e311a22a52171ca6d05c62a2454f8a5914ea1dcc1b8866514da26dc52886cb14ce1b9c43e8cbb0cd2240a544c6cb2be614c4a4742e394da16cc1714a7594da2a24545946705d25ad453a4a8b95162a26569874114b2229453685b30c6a172c50386eb10ee163442881d51fbe40043f18497094218ec61e950485c759dc5408a7f15120bbc1714ad394da26dc569979d14f92b4e2d9904317da2fd417782e3183129b65368a6318d6303452c866509522efc94c8403024a2b4a635ca5912be30364db8a66977f1cec1b8866509524c34a9994dd0d521aac0598657049e33025c7c17d04860d42536ca6d0b9617bc44c4a6d951626dc52c8a6d2f3a29f44af8a7894db26dc52c8b0712be2a524dbd24114da26dc1b8887d222e2962536ca6d14c508269208877107e53a42d9887d0eb621445c7866d2d3a5b141048c0d0d312e5e9208877107e58c458385b329d21b143369334936f29b49208877107e172c2f794e9160e5e7453c4935895208944db86b7126929b652e8a590cba29b48c886ab0e820dc48a28bea94db29645cb85bf18d629645df8bd114d931ae32e87a90d5a2fae3bc94170cd256c2536ca6d2c622a025e8d24110ee1f84a75978f0cd2090ca364b9794b22e5c32e87110f521aacb564b97977e172c5e8979d172d2f46547905d15012efe535963114fd2e5e5358a690bde4882490c2f712412b2644087f92c7d1ece24b87b2947716fc6564a379c062e5a512c2432965285ebce8bd0940f281c906979d291924862e3892092a7007c4a948c186ea230246fc65b11bd26a62e18eb293231714add498f8dba3a524a9c0e5275922f605188bc928f54244a9493593522642499c4d3264d237e07a9364912f038c67746e985e6331a116c1010459042e0858cb48ad7491c19a451b91d2270a20ed59f28590fce17482eb16190b8e2a7949882ab3c0c2cc40578c6636ea000c1550b6e030419496dd0cc64a3400086c10dc6146c1f9805705c60dd456440578cc64a342db83292ce2468cb69929907e22facb7480570ac60d0c51b927909350fce28d81550b6e03041948663251a5b7400086c10ad6) (ReplayFast.packedGroup 6 0x30d48dc42b186d64c1cbe5839707ba18ac10b96dd056235ec81f930d0e76486435986b115a50ac6b6e83dd260e18ac1b5944b04b60bc46dc839705624c341c883df06550e467c695a285633ad4b6e836b2896096c17893071b720e5c1838dc51b220ac41c887e90f4e3cf21c8c3971b8a1aac3568345077e0c1c5f583909d6b4c1cbe583dd1d6a1b0431582172c4e35ea75ac36b2896096c17893071b72457c9348397260e0daca25825b05e236e48af92450dbe1accad182592fee191c60f8fab1d6a15d27d5c1b50aea162c7d5515f872e0dac178915ea60f307c98384a914b14c1e9838c1f0d5a0dac985874114b94c2e9868a58a60f568c0c886e105e216fc60f944b04b215d435e870927ae5e4c3848c8914e2132452c530385d60bbc57a52db86961f943f3885511261e04b6386a10e2e2dfa95ec6e32cca0002956c3730d821cec97d5299838e2af2945c6d92c9d491e9f9923c9eb31b647ac4e458b6e188436c96491c8a03d4163918b26d549161b59218a45b0914aa4923ca4330bc4b47816492fb220c4be51938cc61b048c952038dc216dc97b97eb08325924a669188943f287c00051fba81e4daa781cf031679478e35d86b32dd93fa62c883b11fd203da8eec1a106ed47461098cb2a39f084c1088038a39b0ce436d83428ad71ac435c856b2d95433e4ff89ed239a27a27c5d053217a3e2c867460d858e5de43068603062650228ddc2a51e793af622787710ffe484c1f28309081617b475e51b98e0a1332707c1e51c1e5f0a14ec7070e0a0b7492d8ac50539468e1cd8260a28f0044033510b813e029426450dfa212437c389910aa27b0e6cb4f4cb5848a09c4a1296c6946f28dc25496c319692a3e32e96af2d592896a0f86b9044921ee3528a2510f529b61b7865d09522a3cbca94130d5a1adc8ad8a6c91bf4d5c46f94969377104c2dc93a90cc233fc4dd8f0aa26719848fd4a758e82502a465ca75119544c607080df0765445e300949e90ff1fec43f40158f0a20142a184df002a0b827f2c1b9037652e21fdc3fb26b50b3e7f282cea20b12342d684f32d4d3f2e127829c85170a2c16e4f6da51657e272dcf6d1cb605c47e550e995ce0b4459c4e81a95a4e2414b4e2d81ea4ab270cce811c3205dc0b98e2ca1af496c49c4e39ae9238e414a4c95992a55ea840c01f220930f661e8b3ca0eb47f49d3504393ce23cc4f750199d8e5ccc3c85001961e056459c4ff78db650ea6ffcf151bfe115c78b4fe1836e2efa73bd51f1ced3f7e38381a5036a5d0a7d9c4eb0d2533c636f839f19e2537a5d2c6b317493e0e27b92449ed3413c26f90568aa71b242a949d1814633344e84f598c421bea781c2d115d510ee0e984bc880310ec2004ef593ce0b444f74eb384a226a2155c1eb0556291274ad629213138d6b2b95f50f2136e6a64965706c123f68dc88fc893f52dc01c821317551106220849e99df19c4366857f234d336e2758cfe99931afc6644cd9a6c21af2664c73722a5331e25494a499831b6c39e86fa98df0fe42ba4c0fae825e0c8ed84c49783303c6378cd91782337417594029977196c96f4cb58cc216e409884a92c390df6372887d0eb60df2654c4a92fcd18fea08887710a21f8431f49a7934e2e5c10683791db6560231fd66f0cda15fc31f4c938b721de23bfc77f23b6178a329c5bf1db6194a643c41108322eea642d821091d31ee1b6963a98d719f476742819a5a0a049ca4c619c2604fc20182b72722572261fc6cd0d9e2d9a61ec407166930ce2e593e090cb4ebc43294bf065e03c40b44c27960e082c57741ff8db61afc0ff832a983300147ac826f1ed12b0e56189e6982f090c8cd45c98bea17240b443dd85e20e5c1ee95a2981b0a6c14f81f51fed2fde1b9832b0cde436c0cc829a97eb165ca6f4bd18b1612843f14bbf9f1a56da20ac415016e54ca5dbc65d0952008405b95c509921adc8b49416974f0dfc8a34ba58d6e1aecbcf40b181c219744af80b1095258b2253c4a72d852e8620d8998973b0bc49fd4443a2fe110c2654b97a82e1de41069737187e07040014ad38cba505c2548a189587082c4f4417f895246a4a9995c5004205fa55dd0fd0c2d2ade87e946c956b19b45834aa98cca2962510c25314412a96051809f05352a8e08984cc953f0ec436f9218953302e420a9386951759a486d832c942f19b463d4031803a00c421096d08b135b3cbf080f689471c1cb3042098022019c32e82e30dc6172c50b858906ea08242848633301616aa104cbbd06ea5a4c32e95c902ae281c25184a71c6e246432e9607039628c4b5b8208940f02dc8e745898b12172c5034589942e004403382e30dc6162454c834115161424254815695330b8c00880670b12285c2d4859f22aa505a2c4c6e300220d0416e8a1700ce0b8c2e594fd0b122a2c28481cb03a253fc87e8c1695171b8c2e5863321a5162650b801100ce1b8c1718a990ad2167c2d483410cba11342c48dbb219a435c986822309aa478c0d09133208239e22c4c59f0b520d0432e847d0b122a2c1114a998dc646ec50b4a9784a6384a545c44d1b6a36e46dd84d508fa1224bda98a51a3129b632e84c90ca24dfc05880029433585c3284a178022019c17186e30b96285c5de820714da2a2cb39922114312a2e05d833d095254cc0ab8a8988ee11e48694a77a4ca)) (q (ReplayFast.packedGroup 6 0x28e422480f501e61284285856308861b845d7444994ba089c5748b570cca08bc1b9870f07be0bec2e384490cca307c0e483c907b23f845fb95b6889319941b9870f017615cc0d283c907be49dc22445c7ad762ba45ab822714ba171c35986bb0a46192c09f8ccf05b1192e5ab8ae914ba5b0c1138cbd03ea333c16c95248b8f15d4a11859885f729741178227183e2d5c57480bb0cca3f9c1b988bd2a662224b5d88fd0e361c3c2e3820d05f6192a38dc6ad0d562e5a17dc253262108be5ab8ae90cca297411383730e3612a44c5815711125aec47e84eb045e1ab43559423242e270a117c4a902ae0dcc4c588892d7623f427580bb2a6622f4332870f0b8e083467f8253045e192c17d8cbc8c970f8409f45c78d721ac42e3864b197a384a47ec0bb2a6622f425486650ef23d5432a86b70d721aac358824f2e6e127c65e95b4911319944ca94dd039e0724355965f0ef11c6e5ab8ae90cca089c52e8889132a1ceca6e86ad0d5e1aa450595950e360b645044889844e29745ab8ae91fce28e44448cf900223412444d6bb1472089c444801118a21b44680895d18f20e1c64d88fd02fa48d43f38c9d9126510a64dca390979257651c8a5d031a12f447eca3918a25aec52e8b5715d202ec1138373039e069409e924312ba26c416b9525027e090c126820718f2308447e978e93631a9c4e081569113089c52e8b5715d23f9c51c8cf7189a1b1490686e510ee21d43f09139111231d45ab8a5d15d23ed40c6822706e6073c921895d0afe47041bc836513620934353495d844e29740e481cf16ae2ba43328a390aee15e435691510942159c1ec83c907be03dc4ae82bf2a4922263328387111215fcbc79235048605f4a9285770d5a0f6261bc37311d2206a51ccae916ae38cc113c22716ad20460d28243293517260c682551f55089e2e48ae9186e089c1048a5d193e31447238c51193e30dc52e898b1f6a3084680813d2d7253bc10391cb027e1fcca3942278b922dd42e48ae9044e28e46338c3714ba02ec5fe8ca11936327440885310a56495a408d1b12a7214b44084c9baa66210420181251935328652e8c370cca2ff444c8207027e0b341ba8ca10e86521cb269153193a19a43558778844f29741788f110e8645541134f11a402297251ccb290b922ba47888a5d186e3d5c5de82072bda3074420967314713d5e44c820717793c4652e92892bfe3c446114c3794ba04bc64c8cf7186e40fc63a8f57183540fe52e812f240201c467c837924553d5e52e812f241a3c4617586eb27463d5c4404c3794ba04bc67b8c9900ce31344c58c75186e306a75dc13f059a5bc2723cc79184230de1bd8c369c7f39fcaea8038999f2974b6181871c7e165c2bc45c98b922ba2503c6f7213522f60c585232e6d1f7e4c5839a8b931afc52e837516ae04bc66496bb0b9206347da8e470db60bc45de836714d638dc3c688bd1a19172652e8b5719925aec332812f06ea2ef45358e370b9200e43c68a07030e045c0ef45c994ba2d5c0978cc92d762ef453587df0d7e07d40fc81f303ee54943af8e2d24b6498c0098f11162a1b6c2e483348fbf29745ab8cc9177a0c1c52e96bb1c8e04bc1ba8a6b1c6e2ca466780390f1a05f43ef8b3a999f2974b5d83071c8e081c59481f52a4a0b3459d8ccf1601391e0978375031a2ef464a8a6b0f1a2ee2630c5cf0b9a081c6304e3f94ba02ec1ba8187034a4ba473294ae9443197c1ba829f053202d45104ca38b66466c3518780802731fc15e801298ff04fc75d9524952f1b441c38717111a1f84bc796132469251eabc81dd0b72083412d8419128d230e33086db0d7e230c9d485b70832499a491c6d90ad1129e36c86f8893f055c4918574825f31fc24f84a7032e04bcb9b44a7894e16e48b097df239e2a5c01c44a78822129a63fcca3207e31fa651c49f2fbe1b041ba930d1fce02ec33192ff0b561684a95824f146131fe1ba80bb034a127cbef818b237128a60338ca318be0dec63f449f817638fc24f83750cc61b042d580bb0cc6132424f910d221612840e881cb06ea198c360870f0b4a399445d91cf2549127e7f380bb06ea1b046fe8a2925f640fc8af910d22ea52dc24f8e7f03163994aca81a50e4624e40ef812d1c8e54928bad5c91fce177c5de515f9fce37f48ba8e6522bd40fe7f38663006a008c20891d303be03c40a588c094533f9c3608a290e86454a514cfe723fa28a497b8dfd207e46e2514cfe70c4e4e9c5148bbca3733f9c8afd1cf177940fe7f391fd25d239927f3c0bb06ea3f9c81f82130422457c0d291b9006a052a8dcc37501763f9c81f8213042207248af81a503a61b044ca8039025e56da8afce3f297540fe09f86630d820f627f3c0a501b603a40e981572d86104c28c4fab979a3a427abc2070ff23f1a61bcf57027a48f43e691cb244a1fcc61b934a9eaf02ec1ba92bf0349142e285815699771b0465d4f3d951a08243fa4eb5a7525e926fbc603058e52fa167c2cf1fcd36e64af858d0cca1ce4356870b0d5215dc4818731037e0b242c480b320fa045414d4a358ac23f3c2848a3498331b1ca4e95c28fd337dc317cc191ead158eaf185630c5d0f7632e92e6872328642ba42b18562196c2dc930707ba5b741c896751c350e46b6e944b04b60ac41b5865b0d821c3c12c97cb2b4649bc10a80630996) (q (ReplayFast.packedGroup 6 0x408482380630432177c82c42fbaa3205dc17d463d821e392430290552a3205dc7b180df241d181608781091de6045c8298605209e0dec1a680e301c2036c7248abf20b2192c327863d2099193e10380db01c6038455f9049022e414c01e834d07ca193c3b892130ffe450c184840b0d2e1b4cb0c94472891193e01e80f90155192e8249021078249943d5463d88fa177c07792ea8c0b0dec6c180e320b211c430293588c1f0d342e3ca771e91158e3fd849886f7415c0848ef3021e0dea28dc765211d127e93b8fc088931a5c82d43c19c9255a4810438f82123bca1bdce49007a045c82984d520820d3608b905301c611341a6905508b61154826933b209d0d3682c834d089a445c1a680e320b60dec9f3904c86f7045c829845d1c9204441a8c69720910d36226811720a65644827844f2dae41321a5c5df26850bee9078f6285b3401c7c68fc085034facb4442279aa61c3a093c5b3017654a427d82808027004c52e826705b20e6c59482271676004c16c812705a25e041228b7285b3004c1338b5714ba1f7c17d812705b22ca217dc22716750b66168837b24760d32093c127162908be254865d0ef22b4c50c8cff0d5a15e42758ec32619049e1178b7705b2049c52e8b570026099c3ef822716522cec1a582fb16e60b441bf8621048a19b41a892da85b329745ab801304ce1f7c1138b7716522cec168925f0fee1fc43ad91392cc625ac334800716e1049e52e8b570026099c3ef8127165109061208e1a824f29745ab801304ce1f7c1138b7716760dfc16883c10fe61fdc3f887bd0fc221443ad913912d62dc4370838f16e6091433696bf2c820b64139944f0d3a049c004438f86fe58142df8669041a56641218c0686a31a8cacc434b94ba2d5c00982670fbe089c5bb8b7516524a2459d422f869608bc3608b5714ba2dd439b8ec116521b0452e8b570e6e3b0436f82270026099c6fe83510b722cec1688a37192622f41068c870cd23b6c46983c106f252e419a859702d10d465ab8dfd04e20bee113801316762dc43358b7284e31884461422f802609c4580822f19ee0bec105838f289108be35f8a5d16ae1cdc760835118ea08bc0098227193248e41efd1cb0fe6380a1a8c6bf14ba2d5c39b8ec1044e004c1059449108e1f5c91c8ceb18cd09c61a88c1d1842306c5ab801304ce297435f8737130209c46198bf110821f0c583435186a22dba0ced30d2a66029c0ce886f1ca10d4600988830fe6089c0098e0316750d2e1a58a130dd50d2e1138b3b11021fe4701801284e32ff4113c22716ad08be009826727c1089e117822700262c04bce8b6e845f0d445bb8227045e09c49d48a5d06e6502c2db86610d821b841a896bb0026099c3ef86e316022ca493882070bd210646438e932bc626a4b6d83df134d090625488de845f0d4413882270dc61124382822f095216fc32b8243189609049d495e30dca21dc3f08b1514ba004c13387df16525e3c5bb424184e208bc0038669044e00441a88240845f089c00883510a3608bc120cc4d069633e2117c22706a209c452e801304ce1f7c37193a9045e09046168be5187218fc629424194ba004c13387df044e1b2c37388770fc22ca4120849e845f146c1138351045e340ca758c4e8a372dcc1a88a5d0026099c3ef866d18a62ca424fc22706a2308c36580eb14011126113801106a209c452e83732816313467c834b0cd2001c3368cf486a309c452e801304ce1f7c11392ad0e76127c1d0864f06a222940088c75189a33d4365824527321cec32783a10fc2214431e859713850d461b98bf50a3509c652e801304ce1f7c1138271255a1cec24f83510d661aec291844900220e7c71d94df262e0b1c8704449802631d467a8245266633ca1a8c227002611240088c75189a315467a82ef0dce091443b87e110a20d440be857b092e19042da8cf28893089c71d8b2916e219a4224449f8e76197425481cf119646bc8a886510cae508c001444980261b1c373887710a253940098cf52bde2c1a138c2272d76297400982670fbe2ca45b884490d8e197425488bd04e2246410686e71432090c43b85790fc205f49fc8b008893004c5948b710d8e1b9c43b88510f162dca1f1c24505b10d2e52e801304ce1f7c63a8387044e4ffc54b888d19ea1f841204227844e2c0217dc01304ce297466a87df18f1089e1138b7514ba1b041b9873f25f62d5a113c22716dd0b66336834b0f021f9c3508c9c844f29741b98227252e2dd2138c415176d089e5ba8b570026082c1338a5d0fbe197459482eb16e6091411383792691089e009824505d6297413387df041609c4166866f044e07245e592750fa6100c0be87c110aa09d49f796c7014e125c33484c70af21e44307427185d6004c105839304e10b5e13894ed0f7d08be52e801304ce0e6c63b42278026082c19b92392b7a30b2009c22f15d22d5c1138a5d183e0bec0098e3b186e0f6c63f401385f629741178227183e2d5c57480bb0cca3f9c1b996bb00261ab438186af0d520b5c1ed9525027e303486d8e370392551a16bc0bb0cca0dcc0e483e305ae0b64250849f2b6d0f8e60683e280270bec52e822f044e307c5ab8ae90cca0dcc38783df00261adc35c86b12982460454583e12a49004e52e822715d22d5c33280bb045e0dcc38783df2d76307c17d80131fce) (ReplayFast.packedGroup 6 0x127c0cb9007024206a402480ab269e1db205bd0d501f64e0202cc46920b1002e27485168013016472482df00163bcc02c8e490012414c09685a7016e076497681b720ae3f04069844d08da11dc8278f69209a150c1f28431101e1dac84740d3825a002482985a7016e481c0ec40b78012414c2d3800b1de60164724803d01f604b40a390750a32144407a84cf09ce1394275904f20a202ac1f5876d0ff6127482c86352a36468c7f3959680b3002482980c70645002e004905300b2067c7b180d3016e12fc826800b1c9245ec035c52f20a9002e004905301a612dc82884c100d601640cc9007033e3d8c08f8d8302e205dc7e0905522260d7c1bd83c907b2415c825904909b60a9c080800a81a701ac00490530a2201640cf8f6301a639240bb9055028f0024829848320b1034e00490532aa6031e243905880d701640cf8f630012414c2d3905502ee031a02cc00920a604b40448e4900d607642d390552a3205dc02c8f6280d702240358e48818f0224724406b836e051c7e0400983c200240968d83071e1124724851b025a07841cf838f03ae0d6c06380d30e820efc6c18009089201ac827826703da0a441479049250a0f021c7c00901120e3a1adc39f03c200240968d83039a1124724835b0a37478476c8f63003e05c40b48fc086b7360c096800903c20e7c0e684491c92040c3a083bf00d6413c269806f052207b48108285051e0d6a224c1072a461d5a1cfc009011204b40f081d9071f06dc7e080091c92051e0b8814686f706dc93f9759026a33c45df435f825a06dc0ef81ad0356415c825927f2eb20e7c09a8bbe86b74124baa904683c300240cf8f6303c2392401f806b09f6564482784d320810d26278867320b50786044800880d70024044806a80b301640f0406b801201ac0a3d2ef1ec501ae724817102ee3f0482a81b700d60516238905880d73e346c1816d174a45fc9af84f30af900267798009036a401c0a283491f8239240b88f63024206e4825814701ca0d7c03580ff02920724817886d208d05160a2904d025a0e52004c349028a413409680092a3239248b29058829f484c21b4009828a41340a383491f8201ac77980ff025a360c8b88e4902e23d8c03093732096053c0eb8939116206842cf85a9200e1c3c82b812109aa00248179051208e0fc432382b704f62ecc130414f828a41341a48fc122e239240b88f6300c20d6c0e9814e86b7051c1f083491f82360c0968145209a45c472481711ec64dcc82581af00d63bcc07f81d9032e453c803812106b6415c26a8009205e41448238647056e09ec8d1435b81fe025c0968e59209e134c81790470006416c15a87a328e10d260a2904d1b0649dc7b1835b1c9205dc1a4905520b215a40db8169006a007c0b686ed1f46175c210435b836e05a400f835a869349dc7b18145209a05dc82a814d88fa41620a3c145209a04b41ca8e4905be04b40a2904d072a13ec6c181471f8206dc0a6844d2b2241641f7837b088e05b45d29184829b3bcc0968145209a0e54724803d2092053481087ab24ca611a0a6cef3025a051482683951c9200f482480ff00c6423c3b1876f015a0d240544147828e04b40a2904d072a39240b88f630342053482c4349a08e099c936414d829a41240478448829b11f47248ef309f6413cac8814d12c618b41f885ed0f8a41420a6d0491de6177c2ed9021053e18420a3c12d028a41341ca8e4920923bcc27d869720b64164047904f2b22051c23e83491f8205c47b1814d0bbe192a1a4c47d24e62a147b14147825a0e5472490552a3205dc7b18129028d0b7e82a951902ee49dc7b14145825a0514226845d012239220a2cef3080613ec1c7851b028a039c9b9834924a905161af8e49028a099c9de8777104a222a0a2d37320960d7c724806901fe025c096888b1042207c40a82df05420adc15e8813028a411c82d81ab20ae4854803857120a10d2682580a101460294bf79007208e131c1a489708a370e3c72490491de6146c3b888171e921eac34b826704d6408482d904703ea3a14161825f20a218d49cb451b8a3639221c7cef320b204b4048848908ea4154199904e86bf135c26a905b1812415a1adc12d22e50d360448ef2864704b404842fba4ca4ef2096c11720a604b482b82fb069a03e40848ef3012e043c08a8e49209201a401e832306f63f041c79775200e0d7c1ad80a9209646343b6438f8a361e5a1adc1152092043c72482fb069a0d6c1af819710e605c47b1437b826649e2191c12d20ae0bec0d681b10366401c7e0904b06464f2a10ccc131f8504b617d86b90d6a038c06f8d83021e3924096904d043217d4a8c92eb0b3e159c2b2847d23490866096904d01b6038c0708abf2092037c5388ef3021e39241a68218825b038c07080df14e23bcc0878e49022e414c7d480df01c2038c5388ef3021e392406d8abf20920bec35c86b50d76360c2fa8fc12a3205c42cf8f63025a183c133826f04d6408482381f71a1a465c12e95df22790d7e17d86b90d6a1aec0708d8304ce09ac1af904685f70e3c0878e490c0a415406f82fb0c7a413406d80e306f6038455f9049021e39241a6811720a64354439876104ce09bc13587fb2042411c34b93f720b618d4326939720a118f606d80e306f6038455f9049021e39241a6863d043321cc133826f04d6)))) (q (q (ReplayFast.packedGroup 6 0x3d4c75884d705ba0d0c845862b091211f423885ed1cbe420c842804107ca10ac21940a185ba18cc05040ad86862b0c2ab908881030b747818081015a18ac31985ed042e0d0c4fc80b71cbe05d40bb8fcd24ee3dba05bc44d090206f423a902d2106421c842804f0ff902b678182dd01430d0c84540819e06024c37588810ff202041e2960c81033c0c10b808081274e1410b962701030b7403fc343205901ae51880598b1a240c1648df880a3159c25e8dea80971cec71e4049995a558a022c09f0146532c0648942803313d4275848a801719c43368b8080130024826800b00b200b2004c0491ec601ac01680191c92002c0229051001211b4233905300fe4132016c08120a600b402881fc805b0204829804b005a413400c8e49025a117c94d905480a30204829800b0096462c01180491ec600647248009025a360c049962f21aa0404779904900a24e741468ed88127011482884db005a41341f385630ec102060229051005a413400c80931c91012e016904d00323924005804520a20024273807f20a500b600583ef231613ccb2380451b0600b47c687c7174a15f2016c00b09e6415cbb1905320b6133c7e0804b005a0d42025c1b100323924081905b00d20114828809d208e546c15782470ef500b682d800b09e6415c7e081b1003239240248f63007e01a4025904b056a4ad4016826711423bca025c0f526d90066005828f04c2064a005c00b036e360c0b68ba5008a3e342bd400ba09e3f0400580190a76098482a4019808a414482780190f0e20548b3401b86ba59a200cc04520a2413c7e0801b2e2e11341f584d9001601247b1811d00de0274004812d02be0b840ae97bb060e415c803904b25a640840258019093a205c3a581e7208e2b1c2ca9236803304b40508949008a360c31a8018803701247b1811d008a41441f584d9001204b46c18807101620548c3849d02be0b840ae97bb0c6a0c1c82b9007209602844a48019aa3615bca2a923706ba0f4c394820080173f04827804520a201247b180091c9200fc005801900365c5a00cc00b00923d8c724803f1f8204740229051209e0fac26c806f013a0024226959108b2415482c816320b645a482b81b105c200643c3878f03c62054407849d087218d4a8d867923fe040407d90491de609e4b2d400b815a39247e0904f0a8614ec82b9055001611348b49590801701247b1803f008a414482780090016414c08180810ec21fec8b3400ba09e01148288009001612fc8b38ef3102e1d9486a40ad80923d8c724803f008a414482780092a3a459c40b87650109024e004807faf7221fc3b0400b8b3e04b4005401b9016203c8c3876b003659f2028c4c1079650da022c051025a0114779807f09ca12dc0ec407f80a2414c03f8121209d01fe004807f209a024c72497b90ec220143b2810300d201440968309015a3f047c681b702da401c04c80b7035a06ac82b904b09de1a9c1d792ea816f134c052812d10120a841a480f6815b134c0f0800900fe41340498e492f721d843c28765020601a409682e120ae15c43539007054202640d4880881270d34022c07f00a201149d88093089a45fca8e40938092014403f8f63008a4ec4724904d009a002405b407f80fe3bcc049804480ff01440a6943480a302b4779807f00a2031c0c0904d097611aca1940c7820e415c82a904f0a6a3da40248f63018e401c08f858280ff041c82b80c7200e415424b807f20a603fc0a3904e820f02b477981070976064a083c107032741340c0c04900d63d8a083c4ef015a3bcc052812d1b06531402e83f12e764f941ba88c508461a9c0dd85a51f32597c2cc40c7852202b47798199015a3bcc24b80c720a601fc82a80491ec6041c25d852f209901fe724810300fd031e0568ef3096e296405681991de502b682a80a50012031c7248181209e116486a80ad018e125c0f682908303125c06381ed20ae39240c98180852315c482b428f825a60fa063c0c7064507f68b49056818f031c02241ed9c9203ec03fd05520a201247b18e49007e002403f905308c2135404082d90ed501fe82a80491ec6392401f800900fe1d844028093209a40ac82780ff87ee628c82c4093825a07f482c4045a0a601247b1804500120a3c82a8093052203fc05b8e4881ff07b4096983f20a6413c269828f20aa024c14880ff00923d8c0228c1301550b664128500852311540c9904e81270a3c82a81ed20a601247b18045001204b41488e4905b2113404942d980923d8c022905320a203fc0558777104a4dc2148c461016d0a3e82980ff00923d8c022800904c23924980947084c345c40f6c0491ec614c482641e180923d8c08e811f05b10606052800921aa15c4056d00700923d8c08f87610ec61e4c3b780ad030107662d38516815b04b40d681ab20ae412c2778ac7153602b20a3c0491ec6047c26f85350b0505160e981bf06ba0984bc2872106ea008401b94f7084504860a2917e80930524024819f1de502b682380ad209101260298049209a004c0cb81cb03a6401c24f8009035204842d185a720ae415499487870f2a5dd2090ce4901f601a404b905320b2051c09084d309a2413c828846922fd051e72480fb0eda51c2090c1a900121e143c9881323ee51dc1508385060e0d141d9904a8093012407d80531c91034e27391be8093) (q (ReplayFast.packedGroup 6 0x19c2ba872727965d0424b866905560364077862904320cf4bd1421997062c6c62483bb1096341a06cc7390b1a1ccc6fc86b30aea13c416c82a1056a5cd40da94e72cbe019c39393cb092e19a4a5c844d03ae0b0c19e818d2772036478d90cb218242b4aab84d31452316410c943881b3002403693b90e220b7c7ee8ed51fae135404b81b301b10b7e004806d27720b7c85e97531e2a135410c8b1b2872316216fc1b109be150c4d98834823303742c68df90d665cd49e587390e6615d470394b9005a0ad4070810f067a04620b7c7f505c62a3208cc23f05c1037601682ab056a163439c81b901ba038407180f903a25dfc08b810f021244c4abc816f02321584aa28e9501de257c20d862d1331046615a858d067a0b7c48186b30d6215d4b9a974128aa38c419193fd00ce0462191c2b5005104660a687f5012e3e047b58f6f1e8a3e147be8f8909ae046216fc2b50d1e0f440144119854606c448640dd83720ad4a73858d01ba046416484f107663a6c0eb40dd837200b415582b50b1a240c35986b10aea5cd4a2a82df01ea075c161832301ba549414a8a6b09610c8e2c682b5213200a216fc58d12061accb9a82b529ce1ce416f80f685570ad4a7382ab1c5a2a6a155c1150b1a1ce46fc87330d660af42ba84f105b100b615a858d0e7200b408a82ab29ee0db4a498733057a4e3480282d885574dec75c402d856a163439c802d0af215d40da86b30e621e6402c890328aa06349ab90050d1d00b62c6802d056a1ce439989030d665cd4a2a971503720b7c155810f03ae066ca0595fd09610aae15a858d0e7200b439981b912061accb9a82df0586426419e94552e2a019c5c193cb0556169c61a89e309360eac9c68a0d145a288c3358a4a85870664a5e42ab8b1a00b484c87390b5a1ccc15a89030d665cd4a2a97150ad20cf403393cb2e820b0c9c682aa85bf03d4802818d0d150b0e15a858d005a426419e93b90e7216b439989030d665cd4a2a971500ce4f2cba08569089a0aac0c6868b01ea0b149be93851f16420c784909f04310aae80287f5029a4df47c08f6b1ede3d147c28f7d2ac23dea016c6c1056a539c2c687390cd213c470382c314621a3c31a895f0b7212bc321844b0e1e1f1c16c80df01f25dfc08b810f02120aac36b856129721e64a988357280a1bdc7188687005a0c8c4eb88f3055f535c54142ab8d8216e43e38e310e721634bbf854b01f2257c31a8669056a539c388833d05be519400082070b0e00241a6834904ce049489889df2a7a21dc8e582af09ba568472e84d50366161415588391dfa3f4c8374349856a0d221a6cf451f0a06c4191434993ae3ac447994d701590c8e0028f811ed63dbc7c284d504d60aaa16fc2b5067a1f1c16f42f98fea4e147b742df8fea54dc7a242d9a9ce1634787811929b25cd2161c2b50e72038407882c3271a075a161c0590d665cd49e5858d20ce1a1416382c9056a019c19e93852a262c7215ad4e70b1a1ce446894df056a0b640e981cd18764f1c0ea87e301ee52e46fc8733092e1a1415e82c30d665cd49df97230066007c01a80bd09620b7c2d6856922de152c10e8f3d0c5e29ec0088bd51c3e2f4a170c62b1fd50b7e16c858d03a623440e687e30e72539c61d873303aa03dc3428df90d665cd4b9180350962007c9df86a9057a1c9ca5c94df0f8e169c28484b52c2a2844046967e85b303cc46881d317a2296215ac58d11a21ce41b894f7056a074c16c82e10aea0b7c07984ad09e206543998033003e1bc41e796691c6e0a5216fc58d0e72074ca7382e106e20b7c46286a918761cc2170c8d11b72265216fc58d0e72234415a82d90aea12c401a972285b31acc29183a30e610ad61b8858d0e725cd42bc841d0d5a14848a284f109620dc446242af93d248e491082ff142a0b9c36f979e805b0ce480c802c845f08bc54742918c42129a03bc66d00ed0a3e2b08012851b290c009427793de2ce457c8b3f028210b47cd426185ba27c45718b3515f60b440a08f76848f00846f94215805e0074a7a8214844b2f141ea806684035a942f241fd8b7617a20f6cba917b60dfc5d841e187aa58420eccaf515ba082c58b41ada62a2dfa0d5cac313f1064e38786af06c106061b6829f28be02e4128803882c7063433687a1133a090c24b89ad06cd049e3368665024d057e2df8e5482bb43f4b87414d8fea4f12083c73b0d8219f41d088cf0dba041a0a3c6e325660002096d261000104962dc82250422084c17c84af007104861b5824d07320d9208fc6610d8204bc3ef92df1466019a083c5b70cb659ec76797931db65dcca4b91df294503fe3708276818f215ca08820710ee1f8405bc3750176204470940a18d8e21242fb40938202516402092aa81030dfc67d407f88d2476a014c2dd042e024c040802901425e7403f80ad85a22be2050c0290102024c44c8ada8053583405082d10052152c0568ae68053024c9f0960d01420b4404080b710ee20fc57280c7080e3fe4284840315b614c429585ef24ae46a40148ade818f082456d81252a7217345768c270b5e1b842f7820d122a29b4121931527b62b7a05bc6e70d922b9a056d60d01420b44572808101261b249f0960d01420b4456d85ef158603ac56f8a6d00510286050808101262bfcbce8ae68143020404982dd015a028422680930d92) (ReplayFast.packedGroup 6 0x98636c8621267e179a123c6e710ee21f43de875b043f44ac18e9662820f0e1c1f1404b8cfa1b740258106843b103ca8742198f821fdc7014165ad2205920f7c5b9041a07d4663976924de54ca0dfc2d1168906c62d39074832b3f5473481711eed060e4848b34829b002c2a041459c5a4dd2091d55301225b5c55141199f021bdc7d040b19cbe1bdc73440ab9c8a17ca035c6712c990166622923c805b02c42c68739005a1e6c1bc93d50a960ad408c954f055e00b415a805900ca4f5403597350ad24ea40148065056a0d0c055406b82320ad42c68739005a233c03393d50a961bac43b91cb107e1e6c1bc80b129ce0164aa783b10b2217ac3448a711fd20454aac87e3153e4e2c03586dd0ae606549e4907d28b600cc00f81230cca36e414a84cd0d7a17e43058207080616bc5c983050ba23052091c21d0c5e29ba08cc0590162019401685eb0cd2163439c88cf056a04643fa814502460ad403294e7005a17ac2c687390f36164434480592e6a06fc28680f7021e15d4058938b00d653ec1ab833d2816351ca5496a0828b02c4032873900b21fd415a806b028a53ec756833d1a8d051602c858d02321ce401688cf0bd61a24a73879b2e6a06fc2c88a710cca02c403280f7022a41f496c829a8233019401693d5023205142b480ab8e7201643568ead0a4600b436e82b529ce2a6492592790155051608c80b100d6019401685eb0d121ce42c882b529ce051476680f7022a0be20a2c0b100ca0ad402c858d0e7200b42f58669119e048e1bb940b155a2ae45498ad715aa29ec168820b1969046603282b506850166032858d0e7200b43cd93d50bd61a24467859129ce28140df80590232539c01685910bd61a242c687390f36233c50281bf01ee045415a80b12a02019ca2a806b00ca4f54538810f0fea0cf40a685691efe385c7b58f6f1f021134754826b1949046601685910b1a1ce44678a050f361b740589501056a06fc3cc835700ce51548e2938b00d60194af087f5263a351a060d6b1168502c65fd802c81574b24708406b805a2fec0a44065805a164436e94e700d6052401686dd0bd616442c68739119e1afc9ea856129ce1a247f280f7022a1e6c6618a7100d64e2c055950104e2019433284cd26ba522c1234065815600b4a7386dd0b2201ac2c68739119e54041388fe52ab21f8c9c585eb0d1203dc0878a710f36330c35f82b5043e0ddc10b89a929525a840328e7e815700b49ea8739056a16342f588cf0ac2539c2c886891fca03dc08a86dd00d61e6c6618a71021e4e2c35f87b50292492ca1e83390d7e19a434491a51eb217e407785211d92108420d960700423ab4526904304be1fa202cc9130ad101366948dd908a6373a016d4e70b1a1ce4016804d03a2065cb9a85790d6601644c7806a809b0524016c58d0e7200b4aac83b129ce1b7c058806b27164b0c02c8a711536013405582b502324f24b918033018104662c687392ab20ec49c592c30dbe0ad4b9a94ab0d5a148c2fa834301824ebc43281fb052a0ddc3878c730cb618aa060c343066102c6016804d0156538c334950d0b4e163439c95590dbe0ad42788683200a15e42ba8e650ad205f40cc86bb19da131c1a1862b10ca4e340608bc0809b02ac016950d0b4e538c2c686df0762539c058806b03a2133c278868309ea15e40cd819919720132043c0fb28ea208a026c58d0aea1ab439c870f0af205f47c692c329c619a4aac82b5009a4e34a05821f178200042f0834320450136a868569089a16342bc8f8d060e1c4408c84c70cce099c09180871f36443c88a8f2f009a3292043c145000a3d447d780871f4905160268183028a3fec7ff8ca51db9051608e81448307448479f8ca5224d05162a1933103de1602091d0f922123e4c7f8812321e504662c685790aea1b7c961805929c61ce4aac82b50232453463f8144823314840148c7f30420a5206cd0e50a6502c6055802d2a1a169ca71858d0e7255641d882b503ae1f8c08a810f021202c406c864d0c864ac438786c1005103662c687392ab231ca058c58d0e7255641d887e32716538c36f950d056a539c385837707f6556c6398e07052a192405886bd0ad2148c6658c84815700b436f80592a1a169c96194e30b1a1ce4aac83b1056a539c35f85612a8a02ac32486832cbe02c40358a9b14e2043c9c587e30d7a381c321852328f60364bfe95312c49036637b93af297e0a541bb40aba9ce00b4a8686df00b2169ca71858d0e7255641d88c730d1e074427885790336066465c858d29c61b7c02c868f09e215e40be950d0e72556463985612a8a19a496182b50156407406c8cc927e2087c10b80ef0192410cb0780dd82822b6a06cd54501b22e8407740d986f24e341308277164a4a0457e40aba8f61634a7186df00b21a3c27885750d760ec4a8687392ab231cc7328169099e1584aa282b50dee4ebc9dc90db297e0a5405586670bb640747648c69176a320c657866b196102ae2c685750d76158435f854b0e224fc426380ef22e24d7473b8dff007602ac3b687fb106216140d8818322ce3f62016c02d056a539c2c6873901ba52e46fc87330d6619a42ba9735092e4f2c0da81192cbe1c9c06c821909f6019c5c182ab0c565e8a155cb1b1e964e5210cd4b9067503662c694b9056a1ce43998df90d665cd40da94e72cbe))) (q (ReplayFast.packedGroup 6 0x436c77084690b3e000cb9d8eeb1dda5dec7724469ae9e1afc39e915307ff0ffcab985210aed10960e881cb0e7a09343538cbf07fd03b60c680ec87ff08bc2d640ed805a061c2b98571281a3e34ba786bf0e7a454c016903521b6009c0769149045f158421240edaa86025cb2984b107fe549c48d822f133611a40768ede88d3025c29b85431e563c8c7988f1f0ac233143898407139908be77d8f410be23cb210cc4b704320dbc117894f125a253404c8097013609cc3dd9225069e00b44ad422f8e7a027404b809b093e0504234893112d200b4268897b04e61eec4b7884f045e50744bb449f812e026c45c88af116a39c43f287c104e5086639e86bf11ee086426d88af117e502c986849e89b70504234893112de502c268449f893e134604b809b02824ce4234897484331cf435f809701361344a058981130a086449e44d1812e026c4bf89370433086413944b78026074c25b4425ae9e1afc0139153013a026c4c4899f084a268225bc013124a12dc46c8e3311c912de47b84b703a6228a24fc8cd093e231a25bc0970136050499c814108d2074c47088eb11ca0dac53a44b5a52a129e32f825514d1127e04b809b27ea5094728449d97c61abc9fd448b9ce22562234d4211ce1112630195f48883172c3718028887344bc43396f8885735346a286971aa90ece9e583b280f701ec032441d8146029407380e926c5104e93d829e87f700e45dc979a87ef018c02a848c87e3050c0d543d99a8e1c3a1eacebd27790f460f9921a8797150c7f743c98c5e3bbc0b987ec878b0524928915327d10dce8e38373073e0f140a480ab0286294405581590f8e3d3a1e2c0ab0aa20dca149c29304450dce39f8b5514b60dcc1e2940b16c90f165aa8a5b1d062da457f91c716260ba42d98e3315ce082ca79423faaaa08fa1e0d4f12bb501b60369764877727640a08a7e87670dac1b38c0506c90ec642d91db1d4d006600c8ce8875f022498c829e875738dc92843a180260e841d1c1d3149d0e860a080aa873f074c00943999536342a1c7c6e113b50e16009802d070a1b8c91f8a410d8a490443a91390cda510c0e9837900ce26fc0388ce30ab90e162a78a5a86fb065c0a4437b95ca0b4459b4361a9d22c1a1afd2f714d50b0e16181992009090636c89c4845f16e41208621045d0d761ba88c484e31a8c37342618b6e09820cec3872aa1050e0a08a4e8157050c05580c700261cf44ea89f30d7e454c0d589e713d227e44c089ed05d60bfc3e987cd10861f0489c922504e227f432e8e83033a27bc201837f10f6174a138c9e913e602ac4fc89d5018e1afc009873d130227b4175915303565aca063c9ff13d202ac4fc80c713fa16cc44c8207035603fc50086c52482523c43b840310a2275460089f2818f031c0a1ca0101ff00b400940c793fe27a405589f913aa27cc17089ed2c6227d492c89e70a9e031a055c9f5015627fc2a789f313ea02ac4ff86c9002603fc33093a9082614244fd837d235227f207fc013005a27a44fa8013015627fc032855310ea44e443e875b2a421b0445588a7140203fc1df8741028627f467e89f30c7e1984aa089ec8287004c65d89d481ff2804055806513ea0d0c07f814313f618c4ad494b4828727d405589ff00ca154c44087f92a4209c40a189ea84e327bc89d917d29b619a44f6970f1de9050e31a80ab13de27fc032952102860d741bc889f076e09c477a414393d202ac4ff80652a4227d436485cb13da433ca7c922327b6338c0a1879e86bb27bc4fa855311021fe45ce913481ff27bc50089f513fe154c43e884d2a4227f4aa6806707762ac41bc89fb01fe27b2055c013015600b450040ab93e6198400989f50d9e1cf436080ab0c4227ec338835f13ce2754b21914f06b90d7e1af801286bb27bc5d389ec8157004c1ab873d06ba1984009835725ee02ac901835f804e27521aec9f500ca198438889fb0efe10b4338911f0a2616e411743578c4e2074968835686b71ab4a5142c3836a0b0a08fc2e1023d0d5e5218a34850320dc1404351a5a24a321a6c65f1f950d262e08440867b389471c43318a4256fa191c2b12ba5005e0868016863b170c8f442f983525dd2170ca6d13150b7e0198952801b19fc00642b5ada25a62155c6c12d2908c6a84823084ef1134891418380c6559a077c6212d0d0196009818316a60194077418384ee2bec4f88a5701de1cf40c18b230d7e050491e87d3168e2154986940b22a62d3c5a6914115c509de57d89f114ae060c59182eb06e60dd459a958b0fe609da0c1c0ef0d7e295c5a5873d168e0dbc4c0940b1699058e0a0944c81df2d1c00980ef0569031e09e80c681df03bc0978a5681df2b8c00980ef15f62d44bce8b4d0d8219843a0914f14ad03be52b8b4b16a22cd44f8816316a603bc39c812f0686060c16e8ae3211618c436e946f226e2d220b1cb4b02c604bc15a416396962d440c18163169a2cd4362890b24823d4cb26969d0556220427d8669169e2c8c3fc910d0c8a0dbcabf877285b31b2c1c08758856b2d340b1c5cb01de2d4c5a8924110ee21f43ad81630e822becb188ae30cca0dc450b9145169e23143558bea82c72d442e580ef16a6490443b885114ae0aac591836f14da058c5a742aba5122cd213bc18324bd06261b790710312588a015c041005646ea138c66925e9) (q (ReplayFast.packedGroup 6 0x172c37090d90c2e37d441692d1087e10f40a98e79219a135c0d890d308ce5d447e490b90e9212c40218ccd2ade431a0d8c6c10a960e1424a81898cb65f7c20b935482a711b423290d31f920e12060c6e10b6e0302076c1bf15e5030617886c12f3d026603280ed0c66026400093450c6602640008153083217f495e82f10dc25f3c35e860300ca182411a803902723364c1483a706f2000420c866101821b8419182dd046e08d417881b10e920e140c496230dd621dc43a88512272004c715850d2c5a37fc24b81dd14f2590453e41b18cc25c54785835509661c3c970954a81db1824be786e106460bc49f494e125a2034476481b111590306178945b075203b204cc0650dc20c8c9c282dd15e202641bc8609210a1b8419180c108ae113c72f98292105026631982f128b6180c37080ed211a18241b8931b06de02621b8c6e11b3e16dc1788cd9046a5f7c78583712ab604c401c84192e162b3a076c2f1283603b4ab287490e0e3c2c2b8836286e34fa496880d12abd0da637096c90d2218521a9d22904750d3eaec85131f6613ac2a2921684f75e9c5c142759eb21c14ba54273940e427205bc0b723863f1a138c393225509b6147837284d75c9c00940b18162399a117c36f28f5086610c826d04de365210ccd6704d635a20eed0270f6e09b481641c1836e32220c2d30924a1057622691f081af0854b4140cd8c5644cc31840c5a266000204dcd4f1a2205d469f409995ae19b456c409784aa16fc0ae84b50309025609e80b6809716fc106400f801e012c43b86e70d922442025c09b012e035c02583bf012a033404d80950fc2031204ac097012a026204dc09b012d027613882fe8133081c06b89350132035c49a84a90fc2472c41f82ff0432027435287352d8503362e488e481371f8406b804b077e026c52c85c9018b25bc73889508137035c02583bf095224d404c8219017604fc1ba8157069a4e4204cc7e10096026404d894d069e033204ac12f0422084c06b85b90d82025449a827323061c9473f81dd190e516c5694097812e24dc49687e101ae39c449882e111b1025e04b80c50095035e48f80ff01ae24a2076c2f12c720da4383856f0f35033e18996908097003c067804b0d961b244b0404b801e012c37340cf81da003c0258905019e5e6437386c7123503b6007804b248224a204ec9551ce225d2025c8770fc2241400780ed0022012c04e81c1232608ba139c7e10132026c10c894b2daa2532117c73b04ce39341b889c912aa39c44ba839d04aa064a0e0c87700960274007801110ea44e43f081c112ca27244e686cb04e625d412a822f06f212744de422f8e2e446411742738132026c1a9422f8cd25ea448d42198fc239c447041c180965fc4009409d86e2003c0088851013a026ca0e80ff139a53dc3a089c68097003c008887710a21f8404c809d0136012ca0e9679280e246c33481c112ca24f44e696590e761b7471e897483832144a038669013659e448d809d0c821a94a0e81c1043224a43f0873b255a1b743978379073a5aa44704219928a4ab446c41c1801e00041038851280e19a404d967912360274a0e87e103822514496873b0dba39c4397839d126107063de8097013609d2025c00f002221dc3de80970136012c4e4893f04ea081c00087e1001e070408f88ec8097003c00888770fc2012c49e892f043200044968e711262047c46c421990ee472c10395b91259012e47b800f002221dc3f087bd012e026c7388275040e086432e84a9122e23fc0a386c106d6047ca09800d00961ea42cc894684331ef404d809704ea081c00780110002267a0fdca75002503b6076890483832c1c738897681db21dc07688f710ee1f8473888ff0562247a076c8510fc2035ca0386691c76256c738897b072e01c447840d7801e027404d90f12481033e1c286ea801f003c46a40cd81fe256a007c0cd0f76213c91284b7001e261c0098099013a026c01689d3069e25e4a0e89cf14da268a066c00f019a250425b942f130d0336009800f096e026404b809b019a00b40c685c913a6273c0678ee31dd240d43368eec819f003c06684b70b92273c06788551122004c01689d325b2261c04a80b5015e22ec2bf858b0b1e3dc407b8967049a3aaa067c00f25b2004c04e809b27ea272c3608663283a4bfc4e940cd801e4b6400984b7130e025404e809712f2122c3f28855005a274c1bf89a3017604bc4e593f5139e12a447e8f2124623ba2007c00f0025032e36d9218818b026c3de8272801f12dc04c809d013608641ba947b001e0a14062819920190316ba786bf0e7a454caa1837528f60a1404c809b1de203142b8973b0b1e05a47d8900b0136026480480cb0ac2404429d899a8197026404d9767201e113c4c440c58e7a5d3c35f915303320ffa007c6bf0e7a5d3c8a98027012e026c0078fbf1e02550c77f802d031a15c47828f8d1da2150c4c189ab12e626e44d7837f0cda328a007c73d045e003c774809d012e5d3c35f873d22a6025479a80ed1e6e16b4bbf8fdb0396322479d81c11e4e14d40628ef703f6006c1de8f20818b027404b8f27018a033c06580cd279e035a0e0c09d012e034c79c40ed812e02740078ee906ea51ec13d8f0d038207442d180031e661a5c79d400fae9e1afc39e9153001e026404b954301da3b9c0e581d1084a) (ReplayFast.packedGroup 6 0x19a4076869a84031b84b6d8200851308740bf812f00262b7c10e866102fe1b040d888810ff24b7c7018b20843b02340d88877239600041039239164905fe04681b110ee472c0bf8001040e48e4553420193523a4a0bfc17f002600b4533417f8362198443e875b02fe5f7c47782db221505fe0bf820714a6080433085b702fe081c2f48c870026023420c8045257a1b040d888770fc232b4bf886e11d26148c11a89a904865b6c9a593f909520de40be93170af1080633085b70bd210643608c87011a06c443b91cb247a1b8474989a904864f6ca6b417f811a06c443b91cb24721b842db817f041a0bfc17386c1040208444718e92840305fc2db820d011a1b040d88877239648e4370885105fe0c1435282e711c63a4c11a92bb1352278412196c5002600b4557417f811a06c443b91cb24720bfc173817f11c619842db85e90832011490185bd0d821b8474986bd046a26a4b6d96350952210455784b9227e15fc1bc85792792478a0bfc08d036221dc8e59239008a0c1417f86a5240619842db887d0eb621442ef817f13c203fc55796850cda13ecb4d863a808b087410085b7018a011431193a9011a1b8414482f102ca4fa419082bb233e063455942bb8d82529415d95e08643023410e85b7018a011437093a904020a240b2836f1565059617882b1072e0dac0b24289836221dc8e58207247215740d888772396081c17f80ab0d464c8210ec08d036221dc8e585b7018a081c91c93a9043a37ec4b8421d8cc616dc10e80c5042208343608e7f1959080602283bf0abd04963aa96d70bd1023600985b70dc21b8c016828906f20804311890f011a00042ee83212c6a04941a883170132194a092c02d05120de41008623121e023400083212fbe04941d1408d805a0a241bc82010c46243c04685b70dc25b9cb1a8351a27e2c2a046c289062e198401682010c46243c37183790b6e1b8404680990ca65b9a046c317064a198436086e3041a04bc8c8815b06a24b44aa9808d2e8e0a7c06f920886a321644f44201851216dc37086e3143e0d44487820106be592418b856921a50806016828906a2243c1bc820106432c1c8eb8c10840316dc36086e10cb63f24100933f06424e821a8c02d05120de42db86e12752011418b86170cd20edc6084289805a0d446088351073a000401686e30b6e2a1c03883a90cb6237c65d82891f925ff41a1804485130d440d8839d150e0ea465d865b00e216dc370887d0eb6188c329963517de0e3c89f837f0cd20a245c843a986a206c41ce887d0eb62c1c336828917290e762db820d06a21b04370839d11f20e8ebf88001042216dc1068663005a1b0437081b110ee1f847498e7f05ce2eec10e890f17de2a1c1d18b0718222ac45fc43a3895e16845c7857a86a30d4409785b7041a1b0437088dd298e3a4cbf886e10dc608d41a1832c873b0bc46fd8cb3006e3a4a1a8cadb005a06c443e875b051219a40038b070cda2c2a144c69b074602b20d8c393005a1b9c36386c919ca0e74375920d0dd60e141c9867d0b7e1b9c36186e30cb659ecaf18289025a188c1a8950f2ec607d40d8439d873a1bac1c9802d2ce50e7637586e70d461a841ce852d06010e763e988430a5617321c9d241202e1b9a106c21322c2000204ec0ff040e02743df8863043e081c32d86c1013a223c009839d2e2a19a410692df168a0e4c9ff82f106de573a106c5b9041a29621cec267040e004c32d86c124da49bc02f8063073a54cc52c439da5be249c1c9cb4524e22c8204ed1b310f202720adc6c1266d01b60ad893a801f003c0364371801e18e21aac00f30a109d6007875283bb003c94e41bf801e10ba0d4c00f2025056e007874682a7003c3c14049801e45b2022c6230b6e1b040a981bf063a012413a96c10e9a5e5c20780451746148c656404983ba188c0df90c30092054c9d4844d0bda4b4473c81a909d60d5423b8a892ca645dc8639761101e1dac0ad809f136a3c742a890d482b7188c0df90c3089a17b402481a909d607749d4815306aa594c86397611016461c20b840f0b6e4b4473c831d0d821b845d1815b19590d562db96c92ea2178c1b492a10e1a4694845821510364e120d4c623037e4b440ee90c30092124c0d4848e83bb07740dfc62302a64ea42db81bf08ce178c3828f5916bd06fe311815321a645dc5b58551015501260a98623275216dc37086171bea20b411b80492a8606fc236846522ee5a1cba892a12f221d24a888ccd17ad012621e85b70c46185c360865b2fbe080473f8048837f188c21e85b70c2e4ea4aa1835508ce11ac0df43558c464ea42db97510bc61d243828ccd1eb233720dfc5b70c46185c3609177092a105c4e88049174604d49b38189893602aa0a9c153037e19a42db80c50c46430c0c490d303ba06a472184fb1e9906a631184770bc243340d490c709e23ad20d4c4d3089a17b4bb083eb100e205424c415b860e046c09a813926ce3f8c80d8f87035205c40ad41dd8c4616dc18e86c10dc2196cbef820126a9062631185b7018a4b4418e86c10dc2152c1c28189092106fe31181530cd216dc9d486c10dc210fc21e8613001206fc1c2865b2fbe1ba4bcf41bf889a172c18390d308ce11cc7e490b91cf212c402190c707ce1bac205887d1002200c3ad91ed0ed6292434d41538b6e031431193a9089a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c35483a30e620054360870b0d7e1c240c281a7032633a407c827f889a18ac101c16f1a5236ac6bd8dc51bde37c40808041054e07060d984e303b903e61d1801502de1b0435f85190c5203e40868d291b5635ec6e28def1a7637c40348041054e06cc1379064834f061438186a907461cc436086ab0d7e1c240d38cff0ece12cc0e080650c52080c02641c18d561c0c35483a30e62061438481a719fe41cc00a816f089a05846948dab1af634ec53b87aa837b05bc08080fb1a65069e38186a907461cc400a86c10d7e144c31587030d521cc43608d7b1b8a37c41448dee830b0e8c00a816f0d821afc26784e70a06019431482b91a5236ac6bd8dc51bde00f407e826f00d20a9c0d991e682c31b0435f862a809f0cb468e804f1a2500560de801482531aac3848cdb0ca1026e0e781c901ed00561cb870b0e061c2400a846f08da34a46f5809b044e49440948d6302ea02aa04dc397002a11bc2368deb1a5201460bb80aa802b0e5c22681a702de1c2c3818709073a026c2488dab1b9e376402183e500a2089c00a8d63030a05843b19710830b05bc360870b0e1207cc18d974902e3481410b416182de36ac0808dd91b220ab46f881c11b3a4c8c1f48307023605aa028c16f1b56040436093e3030a364492882672e22046c3b183e90ede3674054827f1a7500560b78dab020237640b8962f0ec200546f7859b00a1026e1cb844d034e1b0435f848329a238dc31585ed0752054419f834324a20c1c04d86a90d5e0f347a389c081370544c0a83bd013605846a843bd82e205842968de887531b041d586bf0d82069c31585ed072e11341d48d491a7e010c19f816f1a8a0c1c18d83931a850ea63608e37072e120c93c8d610a5e356a1d1c5a300250e761cb8d2909063494360852d075634421cbc0652f9e013436084e714d6462a0d3c1a71b5e06f6031816f0d821c2c384821714d64f6421184bf0825069e0b786c10d561aa435f8a6b1b3e34640218dbb0c6618ac2378483089a17b46d88db7037a002430f97111c2a1d8426c91f51b6647e46cb84bd0a12069a0dec16f1b3e040438587030e1237dc0de8dbd07b213840bb93d287270a94c31971082df05bc1c943518c663792197c45f1b9d0cb602180411add0ae669d92cd009905bebe7816f003a028c017809f203e532a0dec05f25a905e635f84bc82df0e4c16686a90d5e1c2c38186bf0e1204540bc814906be0d441ed83cf200605bc1ec832d065e1fd44f281bd05724ae40b480332dba08ec006839728fe2a421afc115250505e61c9835f02f2045422686bf0686603c3c48dbd072e36dc23884831b6236d408182ad249e00221cbc0ab0e161c0c384817502ee356493b83d886bf1afc1ed835e82f31afc9e1817908ea121c04480ab072e0f6c21d8db6872f1afc1a1981d303e5f346db41bd8e1234640888089072a06f42668a5880a31afc02843938d7e49ac6dd435f83a610ecc12435181e603c435486af07b60f3cabb81c9065e05ba191c6bf16bd054e4078152856b0ad4b6e416f8d821c2c38186bf0e1205240b74321ac4e35020b7c16f07b10aae6f28d290556019216dc6bf0d82085c19f8d6b2c4e07640d58011271e2c0a15dc6c116050aaebec931f08ba373a144c7130359095e12796b72561092633280bb094a103426540b7827a02da11ac6710d9a33420a3c045028d08c6429888f28a21e8210ec4ef25d1083607e826f05a908068d68edb0fd507be05180a526fd00c60188509221507560a480ab028617120e6c1d5039a1434b1686a7285106a6a688aa9236d05fe27592e482fb1b4cb7e4165960a48e459640c18492380205ec3812551028633887110b620c1c1c980a1270601acaf683b710fa46ec426875b0f4e3574b2584d3020a06a204cc6bb288102369d58000808b06c443b91cb011a05f40608267008a00041038305027a29641b7818d0f1a3812022c0ff0dc205f4060826702ca011416e866102fe1b042db82f10d7a02642f48419017a26a42918e93299e442c118809f0b363bba0f0c2f10e92097c1d297ae817b028c04c817d0182099c022811f043a004a04cc04502fa030413392030132198436085b70dc20bc435e94e10bbe07bc08f80bd1d26016c22184cb094215cc0f087491d0a187a0f0c6e103c2584418b88328183080410680c0817b1b84010823503ea20cc05e84cd099613942b981e0843b1b042db86e105e21af4291802d0cc217a420c82ab046a26a412b892110660f5c2219621251e4a8cb16420d808a480c370817d02ca1b8c1a1809881830804370817d02ca06c444087f9175a484453940998dc60264060416582ca0c8a100c6e10b6e08340be8dfb0d820bc474982111d6505fe0228a2e82fb0114517817f008a02342db86c10dc206c444087f910ee1f848e5821d0cc204bc90182892472081c2f484190026074c1008e03120e00b46438b451d2618fc11a89a91682090c0be420182fe0874097808d036221dc14491cb2472081c00981d305ba23d40bf801303a6087433085b7011a06c443b91cb051248e410385e9190e1f840bf8045025e106490186c10dc2080474982351352090cb6d817da7f258d4254817d19ce12e2100c21d0cc216dc04681b110ee472c1449239040e17a4643817f008a04bc20c92030d821b8443e875b040258d432989db18d6) (q (ReplayFast.packedGroup 6 0x13400a804700df34a469186030d2e34aa023c04d002a011c6e98dd90c061a5c6ed4047809a17b400a816f0e161c2404286031bca5f64032848f008e0a7c6bd97c100825c440378dde810b01342f680150d821aac35486bf0c2a18cc22680850126028c6e88043014f0c24407876b2e21028e34b804c812705bcbea86bf1bce372415483711b6a0cfc18b831b1b8606bc6af408582de1c2c3848047053e5f040428d751bba0104a2b9710810b1a5c6be8de100825c44037d2c7254d01360b780150bda345c6d586091b46180c6d68da700de34cc0268d6902de345c02080151b4e368c22b8065020617b4042847d1b424f741844085802a05bc6d38d171b46115c032848d1b525f046d283eb037901be0b78dab1b4e040c0268d690082115c03286c10e161afc38480a7053e00a4b1396dd2216133423e8da900de086415f81cd002501be05488730ee2155c0a7404d82de1b0435f804725aa0f4410b8da1007634cc13383d4808f018c96a401982de08646998d2f04d234c200ac047089a01342418d29002a11dc027816f1b565c443b0880500321afc037859b0acd01be23684831bb211dc6e783e5089a37bc26f8433086217b42a18d6300de13ac07f932e80df070c2f686a90d5e1c0cc11872d058a0c949e5912d0ee9013602680470a0e004a026c047002a1b0435f804d1bd635dc23780fd0c5501360268047089a006400a80a3017e03e423c804f0252035c0378761089a5c44042406f82de1c2c3848297100a47d40a9806f0d7e5f140868d851afe40ac04982691b1e18d42d18385179d054e6b291f91acd01be6d18d811b420f940374129802a011c00c804d014602fc07c80d7058a11e40b7870b0e120a5c36086bf0e1206e453882b5005103e6226816f1b5635ec2488dd9020201040418761100a5d846ef975d01ae03e205fc0a3009a011c2268019002a05bc23784651b5635ec027810101061d843b191f50ede5f146c880d71b3a024c31a868d017e37c431b8dde81af045c56340bf82de11bc6d5980d0251028e023870b0e061c242f680a308de5ef422594950325028e02380a3092217b400c816f0d521c2c0bc850925ae595c06b9823265e4d4470440a38bda0582026c6bf0d8234a4beb80471a5211bc68f84791a3a00546898d2502de345c00c86c10d561aa435f804d1a2a3edc164889d089a3834bb0902b302e3484693850f038e32fa026c04700321afc02685091a320c5cb6e833a809b05e46924047802a1b0435f80bf0c6634a46bd8deb009a077200cc047003234a424197ce8033011c00c85ed02de1aac35480a302a6113423684770906186c6ec8ea51b9e36ac16383e502024be43b0880508665d8426f8ddf1bde02944e04153817e011a086c16f1b465f146c340bf8d7e092a051c047002a1b0435f95031af5011e00c85ed002a05bc35f80bf008e11340518d691a2635ec6b88d6d1aee04040348479054e013c6b783e5021a35e40a98761100a47d4bb08e0d086635cc29d84e11aae35f43018d65072647e425e83071ace142432681c482a705bcb888d68821b06cc26f81532055028e05180471a5211e468e8019017e347c0b78d1701fa11342f6810d1a2a5f143d6880f205638341018d26821b347c68d86a90e06180c3978d2b021a349c389853516d904362d181788147011c22680bf003217b40b78041021a368c6ec8dc102020a9c041876123ea5f146c386031bb608b40e08d991bae028c15f89c0821b010400c80bf008e03f422685ed02de1aac35481a708f236ac6e2861b1d4a040415382c70106043408b87611bde201435397611bbd069e0208019017e011c07e844d0bda05bc24881a71b7e3684153810101061d8440291f5021a3734be28d850c06374421b82038b46605a086c1b30219069e1f281a7037b010422685ed02de02143b0880523ea10cc03784e11b02180c6d64085889a05bc0418085037a05dc9778d44834f0f94020844d0bda13ec35487030d7e04040418761100a47d48158433086a138429c9817234e01bc0d386030e5e153c5c541a78b46363a07ec44d0bda05bc6f58d251b52375423c80410202372c04183e50ec220148fa843309c237b43018d8d00df0794ab84047817e005436086bf00ca069c02386331bd5011e032801502de1b040ee8d171a36347c153806f08a2347420d84b3097e348468784d9008e03f413791e7036645a469341dd80ca05bc360870b0d7e1c2422f84591b8e368c20d84bf053e34dc1378276834f344c6b884591aed02fe00a80bf0d821afc2378632817f34a46f5804d02f235ec020816f1b56040422680830ec61dbc28480be832714bc11340bf8e161c0c384852d044e02fc0c2cd7b02de36ac094c7ab1a750136273806526760cba00cc01502de0e8c02681611a5236ac6bd8dc51bde040415380410366006428480650b4e37ac086832f22b2376200cc04d0b4e0e8c00a87030d521cc402681611bde37140d98d291af601040b78dab054e04046f5810d1bb2139c8ac8515065e080c00c851301f303e46ce410d88b2137c0ee40f98c6a024a026c7030d520e8c3988015009a1444949844d1f660584101404d8e061aa41d18731002a05bc360870b0d7e1c2407c829f021a12fc8398129030a019428c862909ce01320c2c7030d520e8c3988513002a1b0435f827e81f3) (ReplayFast.packedGroup 6 0xe4202bc029036221f43ad88770f7a087c1038056809f490443b87e129d6013cbc740938cd219c413d4087816e3aea042c40700c9020e31386db2e4d01be231836d075a09543a8810b1d564b72031c0151d59015e02292b2809f19a40af404d8cda53a441d8230808f0c1c1718a5e80335d24bd34015802a013402386bf0d8205bc384848725a200643858089099a0a7cb6e8028808f011c00a870b0e061c24029852d044d00660268019002a05bc240847b1be236ac34b8de4808f005402393b11bd600540238113090e024400a4047808e37ac35f8567002a011c0b787030e121b04385810f1b764b440298063075e089c1f88d7a808f005436086bf008e12243194047803205bc6f68da90d2e378a00cc0150d821c2c384801900aa085c9ec81f5233100660268019002a1c24023848508fe02242668322808f013c02b8019008e1afc3fa84bd00c71afc29f4057803200540b786c10e161afc3848d772c4e022414f404f802a014c384816f0e16013c14f80190d821afc190404f8112005200cc015021e024400a8047021e4b4400c80ff002a05bc360870b0d7e1c241d78089072a0d0c0d696dd2bd635ea00cc047002a043c35f870900320134044839506865b742668487090a37aa026d01d0029006600c8669248221f43ad81790a9650fc9ef40198cd215fc88e816f0e161c2400a92d1021e06ec0018297009a013c0448018809f03fc5e4404d809a005402780531a9d013e27b80ff25d5013600a92d1021e06ec00184f70afe03fc02792eb0099013e334911c809b05bc3858709052e03fc2968da91aee366c1348a0f02822e6a023c047009a36d400a8dbb08ea12242408db11b6e36bc0558333011234d2026c015008e121c6dd40478d821afc02b402b88b6019200ac047002a05bc36086bf005617b4026804f1a2e36546c097d523f247d43b08063089a18cc6d5406382de1b0497c80831ad200ec01f8e3702963512027c6bf009a00ac2f68047002a05bc360870b0e12013c10b8e3704ce481401081e300c65f540428d8b054a5f0c3d391f50f921d8416a83bf00de11341a8408582de5f54384870b0d82085c90281e30042099c71b85ed0e06021404383bf0126020c01f814b1a86089c21589330c02352a049c7610ed247d43e597c305aa0a8c6bf4087810a1afc384816f0e161b0410b920503c6008471b85ed00de1d848fa97c306860022042c6c10d7e1134319940080df020c01f814b3031018e026870902de1c2c360804f042e48140f1829b0d7e00ac2f68047002a348c68a86972f8634a469587ad0c661804407844d01090136026926f002a07d49ec806300be00ec360821704ce00ac02386bf00de021c6918d0f1a3a1a5c9de8d291a563af43008d1e810f1c2426686c1012634e46e48819089a021a049c5ed0d2e024c6e78d851ba224cc3008dc6812717b406a87610ec620143b78309277a34ec69e86011a6d01be0b78da71a2e34cc6d082fb01a901360b7804f1b5605bc0278d69008e36040f28d1700820054bea8da70d7e00ac2f686c10c660134226826725f208ac10787610ec620148fa879d04523f14be382e90c02368c7fa830910d61b5428f83ed23dd013e35f8047005617b400a816f0d821c2c384804f00de348c68a86972f8a34a469587ad0c660134300880f089a0a7c042cd1f2ec20c24c13406f80561afc023804f0bda00540b786c10e161c24bea806f1b161a5c6c88d930c660134300844d053e361c97c8761100a4a9c1848d892f823612037c02b0d7e013c02085ed002a1b04be287a523ea1dbc3b09711089a028c3198de5030a0354bdb8dce809f17b402380151a2635946ba89330d2e35c46bd86011af9013601585ed0d821afc319844d009a011c00a816f009e345c6b48d812faa08ac97c96270d961d8475891f52ae9013e2f68697009e344c6b28d7d126618046b8404f820a1b0435f962701fe06b41db911d054e13540d981bf1a2a01041aa404d808e00540b78d231b16369c6ba97d50a7a5f12015c047002a05bc36086bf0c5634a46d58de51b225f5415286971be20aac226804d009e35ec01592f9060e1da4c0587cb077e0b5413382da809f1b0410b926f04ce171c69d404d8d7e1b043158de502de36ac34b8df12faa1c2c38187091b3a01340f5804f040e01bc5c18b7d2892211c3eb8085060e4c8c01f83ab044d021635f8b0902de36acc0583bf24721ec2037c6bf0d8218ac6ce804d01fe144c31a886723ca57b491082ba809f01340b78dab0d821c2c35f87091af60a5c1079627005600a41838010808f00540b786c10e161afc3848221008e18aca648dab1bca01340278d7b052e589c5768aeb0d2e3062027c16f0d821c2c38481f302e101363608267042e05bc6d58d7b04d23672023c04d002a01bc04280a3008e013400a8093009d028e00a86c10d7e113431997d881271b0410b80930c0637946ec93131af5024e03286bf0d8200a41df82170bda1aac354861508fa024c34b8d7d1bda0104b138ddb0a9e3fd2049cde71ba635d415480412e221d843b488050f965d841068ddd2f8234e2027c6bf0d8202140238217009a17b400a80a30c0618cc027844d0126374a051d7d9091e0192027c04f0bda1b0435586a90d7e1854319844d0d2e376c0538dd0810b013400a86090c26379434b8df0808f))) (q (ReplayFast.packedGroup 6 0x4c05382091132081c178836d1bf601bc0d8887d0eb619940e18251049a08c414f80b9016639fcbf08589044a03f2118c0eb0cca0b3413c94c30999070e33280958026070c1564031812a08240d88877107e00c4a9d8064812b029c10481b110ee01bc3f091cb01d6298c04a8b2e80df029c10481b110ee03ac2e5806f040e1f3c20182772a6602e410d406f85b603ac5de80eb05b601bc16d80ff14ce29549448a5283e3199426489b7098906ce91e8a52827f03fc10481b110fa1d6c43b80eb0cca298c50b8a668063029c10481b110ee03ac018837511d206cc7da813d0c3a081c709813f049a0634abe83a71536128428541b3814e08240d88877015606cc0a0861c836708240d8887710a203ac01880a70fc2472c04a883f03661b14762837511d2081c7098b2f082a092412988bd007106ce0538209036221dc3f091cb01d600c404a80ab01fe0dd44748851107e050494f8ec51902105412484a904ee38fa018c143002614240758a99041206c443b91cb014e0c04352923d01d619942e58013006220fc2e68403099a4bcc0598231036612a40f8423181fe12a455781f18cca58dc65984a1044906ce10481b110fa1d6c43b80eb0cca12a450b8aaa814f029c00941a9a9a25a32053c25705a6082407585cb03520db40d994d104fa1d7c05341b385b603ac0d4836d04ae0b4c104968d04ee029e8c180eb0cca0ac400f82f50a46029c2549737282e08c412793c913260b248f986548353095c16d82d3041206c443e875b01d6172c0d981f1017209dc10d81a884ef094c3af41a981d606c443e875b0b9606a40d981f1017212a41988665034e0ac473f82df014e5cdcbf082310532093c90b93c904ee48120f8c5cb01d606a433281f1006638dc1a680a684af0b6c1698209036221dc41f80eb0cca172c1ba80bb177a081c63085d50b5e100c12b95c911824e4402f927c85b70aac07542d3841206c443b883f160e54e42018361040e214407585b3180221f43ad866501fe285c54a42c98d621b7c54742b18362460c43e875b0cca00e405c81f1895232a426486b709f65bac3bc40a7803e19942548e7f014e58b40598588836724d4075c441002206c443a913910ee214441f830701fe0efc16480eb0b6653a498a86c50cda50643d09443133a15fc0d981f1092e1d3c28e857481d70b245778441002206c443b883f01d6175420185cf0b5e5b7443e875b0ef246a4334943e81d7309c1648441002203fc98a86c515860ac456f80eb15b50b26220801303a600440d888771106293a15fc6c52d3a5064b4294430f420b4c0d984d5085109661838067057e096416a83811d5e0bbc36595e905910b563659233225d0b2631a886706190b1e365888d111e224c3f087dd0ff2597421c4259860e019c07f8013057e09641c083b7070219a4afd857f290a2c9212cc025249a063450e8e9104b228c215fc01301fe0c1c03386cb057e29b42e489dd17850afe1838067057e0b1c07f8b60858f1b2c4c842bf81fe31c410484a918fa04bc4dd88df00310a66931940d05323a0215dc56106e50ae62a68064856b063412a85c91ca6073c44b8bc4855b0db47558fba8557004c154c66502bd0a9e2fe860702150a8e0168b608537258ca5785b902e10a5eb068b0f167a2be4b558b3e8287050c4ea4293883e12340324095a47248f41038094802b00542c94289802a0f12140c015052509fe00a835c84f700543064277802a15aa12dc01517bd092e00a9104848f0054a454231802a28ea116c015118908ae00a96da84530054a444227802a556a111c0152309088600a930c843f005496f4219802a43aa107c0150be9083600a89808407005444241e3802a3b020eec0151d7d073600a831e838b00543da41c3802a1ea20e0c0153141034600a80d0837f005465e41bd802a32b20d3c01525fd064e00a9776832300548a94185802a088a0bcc01526b905c600a936682df00547654161802a50120afc0152321054e00a83f4829f00545f94129802a456a089c0150b55043600a870e8217005435e410582822a0207ec191308502f61898e1c811b560c30c404ba5ea2bda00cc04b0032586c009404b81fe312c37380bd0b7203fc0008019025e0b8462587790cd2004c65d80ff10ea44e443e875b0d364edc0764019817a03f42dc80ff000204c42088661011a386cbef801917720054547804b0ef2096c73f85f8803302f407e8105145e16e407f81311c36000454787790032023c2ff87790cd212a4375887d0eb603fc34c84fb07ba037c3f1857f0972299a082c0bd01fa16e407f800102621044330808d1c365f7c00a8a8f00961de412985ff007239fc74981372e6d03f652880bd00ca298c0098015000203fc2ac80670cc21ea453389f714a503e6587824715b902fe1238af2817b02f403280bf0dc6082420d8559080e0d0447d40bd81fe02fc0328559017a309405f80650ab202f45f380bf00ca156405e8bff00ca1564a5840bd81fe03e443b91cb00ce03f408286c5021603e44408a1b017a28aa085c0ff01f221dc8e580eb290230bc1708c40820b03fc08540bf80ca041405f410b98b64e3c52341058022156407f80f910ee472c1cf80fd951a53bc55040f9a8223b4a05fc011160502de36d86fa814f163c0c795e48033196c14080188147196c2dc94272a62) (q (ReplayFast.packedGroup 6 0xdbc0c681dd29ee0ab4277857b0d760f4c1b142ad83ba074c97441a7834e004a09ec09d131a01c4097836f031a31eca7b81dd0b2a165c391871f0e3a4b141b283630486093435d82e70d7203dc2bd80af092e550cb9d81a52f420ca409e814d040e0c0c2da958883bb06341b78e9b1cca15dc05286b707fa198c1fd91cf28d617a2089c1dd01760dd4332818d034a1694089857725825722154ce7b217608cc86242998b6228f213ece1704663df2082c105015509e611890cc80af15a449186fa800f031c33480570ce2001c0a64277895215e2138c44d08650196227806484b313f4032425788aa0192124c4ff00c908ce22980648463115c032422588b20192109c45d00c901f603e80648423117c03242098ab601920fec45100c907ee230806483df155403241ed885a01920f4d44b0765070e1b68c94836703d490b41b18b6e1b84018419d974e0dfc35183e28303082c4be86692f4e090c89582712b821efa0bec3b100c905960a481431ef500060008b7c81270004049415f800207b20a6c0011705051e0008d04827f0004684412d8002299208fc0011805041e0008b8a81fb00045d840f980022f6a075c001194d03360008ce0818f000461440c580022cc205fc00116bd02e60008bc6814f00045b540a380022e62050c00115e102760008b0880e700045a1407180022e1a037c0010a4a590c5be406badca03da033c00118be19b4631405780022ad461440478cc210440fe40458cba0e3a018c2f10215006632f85bf049e5adc34082ca802316fc0f780e101e2093c55b40018002293c0088019036221dc8e58001008e011443a86e314a600c452d8a61247205f410385af019a287a027c1b3149d011e0238011000200640d88875227221f43ad80ff14aa299c46b86c50062198402b8a6328865a14b4e965106f213ec166804f21c5015e0088001149e00c400c8935028e0274526404f8afe217c031957923a20602023c01106d607ec018c00114b100460088a5f000300640d8887522720044371801300020e7c59e8029005a2dfc3629289165617240388a3f16f5000600981d3002600c4331812f0002084c02381610b4a22ea023c03106ea004c33181a7025e00041098211040e511400c81b110ee472c0228165008e013c8e78cab174610040a68b2524722be46718b0a809f4e342d28e64808f04bc0008211042639fc9c683750cc6069c3718631008e473c0518ef0808f1b8c31893d1145e028c2ba8513029a167489440318032011400980470002013c0008207003206c443b91cb02ca00b401893cc809f0634025c36f0f1a4682023c0ff023e00640d888810ff25b6400c81b110ee472c023804b040e027491c8b2f16422ccc83b969c809700640d8804711021fe40258e031689012e3308019036221d437186c500962c8492c85292df616bc02280c512ad012e00c86e325120b44b4e8057165d011e5708af325122b7a00cc047073e019c07f806b0096006457a8b0b15b62bdc981905d020e2c14583865b009d006602580ff07e600640378a588033006410382ff24421f5c9248b1e80df03fc9d48c5d028622da025c0110dc6012a033c04700ce004cbf882a900222b2a035c04700221b8c033801300d6012e0258b0280d70dac53a8a5880cf0e7c023404b962e4e3c0634047808e01bc0358067008e196c0398375025e263400082070026069c2d08f6d04862d840258af5192e2c32025ceaf0c6a488457b804b058e0672039ca5101fe45e4533404b8cd20b54025406b80e601ac52880ff149a0b4416c8a6680e72954035c04700d601be57c8b0f00de3ca400c406f80ce04b41038a272a5d01ae023806704b22b7416880ff163e1b140358b1900de006410380f880df4ea4588404780ce00443718b6f162e00a40088b3d008e09fc39c917916fd00c60d88875227221f43ad803112d619c4b318ade80631b1c0d8887d0eb62bcc05f807317110046018806f00222cdc03782e301d6451c07f865f083a0dd431a803104ce028462186cb0dce21dc43a8881107e1f843ec87f9056a31c421c8f9f2b250286037914705c603ac07f865f083a0ad492088810ff221d43ec88770fc201bc01880a12c7e30aa050c06f002200c4af38eaf0d8a03ac8a3863504ce10e4592406f814203fc03780eb0cbe107405380311649029e0758031056a2962050c1b110ee20fc01880ff00de028405385cd0a4e14c400980eb0b9e29641ba8405081221d489c887d0eb621448e5826711d202e4362874f05ce07a407e8c6d12da0afc63240fd81d60dd40d888810ff221dc4288031031a01c41b38379074a090c97e849727de0f0c64840b984ce31c466f89a5182201c418083a505da1ecc97e40a7806206c444087f90b6631b464892111599028601896dc80df03ac037865f0142057c00940a181fe00c45b080ff00de03ac32f841d036221d489c887d0eb621dc8e580310026029c55983750142323c07e82330172093cae686690efa4f5a07ec20724722fe205cc57f01d60dd40d8887d0eb608cc510824f24a9029e56481b080df00c40378b5d036221dc362887522722144a3c9443068e1e82037c03101fe337c01880ff036221dc41f91cb2a7214c491e8c108063029c1048031036221dc8e5883f01d602e420185cd0d4a0c0409e8fb500de04fa05cc0eb0062) (ReplayFast.packedGroup 6 0x432c78b88e9202a001c05490871c5a495454d82bd2b8d02a616880a90eda1e4c17c40db800243247fb80db1f02490c7ee817500a639ca06dc17702e639cc0b38fdc81ab00dc5dc825124a502fe5bb80b396c2001c000873d161603e406a80ab028202cc5c48a6701b606445998af301da0b5c91e82070fa65d2c42a878b170902ce0038001161602ac05f814101aa03dc39e8221016603b416e80a514ce12a406d94a51fa21bdc376813105363dba05fc0070002035405f80b315e616e439e8b4501f223cc33495ca8167000406a873d01f224ac0138063016502fe000873d01aa0a445c280f701f202ac2899393170a2db460781ef017d035658580d516fd03e60038b450cca19743308af3035a2e245bf87c314ce036c59940f7800203dc1ab8b7e81ef035458540db841a590c5bf40d594ce004c000873d041a06440038b3305d62d1498a82ff0fa6210c57996b528922e245c2865d030102fe0f6911a817745fc637918a812f06ec00390050f5e075c06d84a92d01001e1d080010026001c71996e2800f004c04b8217000e074c2f7400780020dcc00386f71ebe074c0a44097802603fc04b86612dc5025e000947b123a087cc0080ab0002001c19b80bf14a629445338097070e0482003c3a1073e05247c38001017603dc15d811f001203f41cf814901f203fc1b98483091211c423e8f811c2e3df40b284d3000e0f9406a8761100a09c42f88f89231e1a4a07bc00101fa0e7c0a480f906e601947c38e17020e3df40f68a60817700041cf814901f20dcca8a80bb00ca03dc70b8f81020e02e2003c0f1000e05b47c285431e89047e07c839f047d041e03f96f51ef6084c7c04065adae4ec4048808b1ef63e04071802300ca11147be40fd873e296a07cc001073e02fc75b83a101f20214b008a4d0556296207cc0012a2e0e7c52f40f780020dcc075c5a70025031e000854b08fa120c4cb40c583da3df205fc00106e6293c05d81d30ac902ee13680008173385c1188f7c814705c446440a180c2462204ec0fb2415025e00083730dee152c19b8a5114ba293c174802d14ce296c36881590a3e562c3ed882f061e15242a38a53084e15fc0f48b92810f021c74680651d31024e88a82331d41021e109823121e501ce07b90c280e305c4a5740678a762d9a014c00b27262e12008ce6b2156089410890a723b64292006ce75216e08cc85f400781e24722000c12d073e04b405f80ff012e0004006811f018e028c00391ab174d00360008071012e03fc03382eb001a004401480fd02be12a49ab8f0b0172090c33486cf20c652ca014c01100e2197404b807306fe0b44a3487450fe6024c3f0950a802301c4006800101fe03ac07c84a91e1619a4479400d8052000603880ff0cba107404b809d025e09fc17580010e86021c10395af029a00340088a30810f02ec09783750cba0d3425481572c5a14240c3812880e3025c07f80710142027409782eb00025acc1038087024e03aa050c071012e03fc0398107014219b40ce4097818a019e0338096827b12a432e82770af61adc50c4129895209dcaee812903e102ce2dc9161095206cc785865704a604f4059975b0a4200e2059c523031e15d4b1680b3000504f6aee857b0a4600e2090c243248d044e90281f328bd043620d917f2ec60fbc0f840f784f239e2074c27d1ef5039e7ee90c902ea487c73940e583f63902066c1fb1cdd02be79582311c15029e85a8e73046642f2037cbbb0215019e38280670cba01ba052d1d9008d026e168836706c6090c1bc963c812f063404b809b01b6039407380e9004a087c645409b86de043404d80a518161aec1b18367058228c2052c21f06de025c03380f30b1615dc74d86bb092e12b427684f106c65104038962306f207040a6813f0cee03e439580ea81370dbc086809700ce0e6c052809b095a3a6c2bd84f72b4902961b7972506ce0d9435c97da8137026c3a1406781fe019a04bc36f034d01ae0c683630d7615da033c18d00ce074c012836f012e01ac0d280af06f2029474d8e650aee125c92886bb0ea246540388243019a467436780a6814b019c0e98025015e074405240af86de0d941b1824d0d7628c42c5857680d7019c0e9802506de02d405780f70b16044c2c7806a8227019c0e98025016a03dc05780a481ef39942bb852107f5029603381d3012e2f342c59299038e033204bc11300cf0dbc033866503c61d0c1f08aa501ed019e09e800102aa01c42d9818d028e070cad18e9703920de404b8e9b0af615fc28e86bb0e324654121919b013a0ba4033409783920de40c681c30242073cad1815500e2051c24b80a52a864a8c33b8bc5029a12ac27780971cca1acc35b83fb2b0a187a0e4c1c302aa01c40c6814706de4b141b186bb0af615dc04b84970afe1c540a641c3831a0dbc0e183630d7615ec10e8576838705540c6814706f2071c1ac81c30372072466b8e9a839301c424b8677029a1b8411391fd0961071e1bc8071031a0dbc1b386bb0d6a1ae4178857b0aee125caa181c71eca19dc162861f029905560c6836f04aa289413f8365014a12b42538742812f04840e7836f012e568c2bd85772a864a8c64684ef006e1704b04815481ef07240c68121039e26c407b84a11d35071e1b7836706ca071c172413d827a0ab41b781dd29ee16943a142ad827a)))) (q (q (ReplayFast.packedGroup 6 0x1c17e41f7800e5a320fac007177907ce003950683df001caf841e9800e40120f3c007196d0796003886c83bf514c00041dd800e4aba0edc00713c5075e003921c83a7001c3d741cf800e3a8c00041c9800e4b2a0e3c0072c19070e003915c83835d3c00041b7a2d600020d9d727000100960038024835f001c5ec41ad800e47f20d3ca430001067600394408327549c000418f800e50320c3d47b000106067e7800082ef001c92a41758e0200020b9d177000105c6003837682cb1584000415f8df200020aec6f30001056e39e800082af1bbc00041558db600020a8c6d9000105360038b0e828f001c618413f800e2cf209ec007120d04d60038b36825b001c52a412b800e29ba094c0070771048600383b4823f001c0ef411d800e075a08cc00716810406310800081fb189400040fb800e2f72073c00705b902de0038b3e814f189c000409d8dee000204cc6ff0001023e37e800080f3001c5c84061800e2b8202fc0071405016e37a80008087001c59040158002005402f80a68083017c0004015800e00043138015008221a459e40418002189401e86f30dde1bdc00a80790082004c34f886110c6472ca96830108060b9c1254041816e00ee07f80be802b001c00a804100760c1c04c4041800a029c05580130002158404183ab208a05d493b8fbc80770404020815d23750056002934d000200140218061007600f402d86ef0c4e18940478e351c52054c1148353025604f400a408f8202023a02dc0050076040402d808fa04a0104047405b8002016c11e805f8db609aa02dc28d0001010e000807900860a3c24a4043800200ec02d8101000a189402f905f204a010c047d20b0ec61dbc3d592ef1df1017e000803d0dee04040348e350892595ca64823b047a02fc150831b00be3ff4873904520fe44940d781e704d219d202fc0ab02ea14ac7f6405ba69a001201dc00500760eac000803d00f2189c24a86f502924d349c6885c8077001401e82cd007641ac00086ef0de6575c313819303ee039c943403b800207cc9f1922f0cc61764207803b0db2056c0b88375042a2e8a01dc00103e6017c71283530db605c2002c001007a023c07d86f70c4e189408d803b1f3a001410d974107ed001608d800525a23882002c001006e008401d8f9d01fa099c04780fb0c4e04642958f8f084612ec0028ea91e92499404e403b800203fc08d808f01f618943138119092e29ac01d802103f207d405f852b1f1e108c9bf851300163e9a01dc001011e03ec313811b023e388408e8f73020203f4133821b0076016c0028f490ee21d94905411fa5a2046a08ec0070002046c07e8287051651ec86b411b8002001c08e8f73011e03ec07e968d0c4a189c08f80bf22ba046c7d3867116f1047e003800101f63dcc716803d0de61bbc1cc411d81fe02fc1668001000e02dc07e808f01f61894313811b167a2de43388fa70a26118c5958cd32479046e000808f01f603f43128119023614ac1e3411b800e2d6c5de8a6081fb001c000808f01f6189431382dd1ee63c0c10b8f5d2c1a0b445768adb15ca58ac0168fcf19de02fa07dc001000e023c01e8013239a5c9a047c0011f4a04640478f95044a3884c1480fa811f03ec8ed8001000e3e943048f670c4217b407d80fd1c42023c7d383ef0842581c02e8f5d000a383caba8f730f4a0b743b782671e9103f68b280e3267503ee0008fa502323e3c1088e210116000407d8f731f4a04647c782111c42554c00281fd1f2a0c9c7b3802300aa3d749cf8e0e81f700040038f8f1f4a04641088e2103fa3e5443880231c5a462a07cc00706bd009e013800081ef001c19c40ed800e2ce2073c5df0452455410b40dba1ce42848348fa11d3e4b8c7fe40c7800e4eca05bc007000200f400989e9015202dc10480db160602145278d2d160e5d3c06340db816e02a4003800113d2082401e8a4f004e031e16e8adb05a2428437b90a2816f000439e8561048216b42bf978d160902a60038af8814f001c04cc339007901f6000873d24b901ae1b7806a80f7001c1da859f06de06342bb81cb013101ce0428fa5101a43fa01ec03d015501b62618184807f52bc03e880c807b01ec01e803f09ba039c036917f014e52bc406807300fb000437685d702e101b601e803f00f61374073806d0b3e0df42bc406d807a00fc03d84dd0aca039a01fc1b700f639cc7c6927702d23e0409a8177219200f42b2859f0aed00f6000800700fa06dc03d8e731f1a49dc0b48f8102ee43242b081db2522435c843803d217a11c4866403d8002001c03d8e731f0205dc8648561007e00f403684a3016d01b6000811b006601ec739803d060e01a43128627018e08ec71b83e5001240ec15281e500d901f6000807b1ce63f740ba828f219101ee000807b203a01f42b080da80fb001c000901d00a602240ed92912e865d347ef81b9016e18940ff407b8002001c087805302ce40749689173072a3e047ee903b004200ec85a8173023a43242b0847325225d0c85e823903720f9400490a92b5609d201ec07900f601f401e8f1680fb001c0ed819f03462b0426e407b80f61f1c26e403d807a1f1c7ee403d800e076c01e80fb00f2054426e8197202a001c86b90870152400203dc0070002036c2b0802d2486487c0a48fdd1ce601f403d80bf2002167c0cf81a106fa) (q (ReplayFast.packedGroup 6 0x5940ad81ff005a003c01a80391ef6021458b403980060594016815b08364d0c7ad81d900c6089a01ac15901da0e04568400f8046000c006816502b6015c0048149005a3de400781af2b0d008e0048142801f00240a4802d001e3972006c009028600240a4800d1ef200b4007c1af050d0036001800902920594016800d1f0e003c70b8107005a000c004800d0292059400780b90b4e00f2007c065000500364f283bb0702001a004c00302ca4074004803d001a000c0558165005a003c1138e6b1cba084c857803f2149003e00680030b3e01aa006c02d00f6000a004c5a7000706dc004800d0026056c0ba82150a12023c24386b514b21f1c05580030396126c09081a1032e0672001c273002605d400680090422029c2848b5500060854147846f09f6168c43482cf05a20e0456e400d802600242d1800301ce09cc006800f004607b4015caed05a202da011c00304f9003e0fe9088801b000c00480e704e65e0c006827d2109003600482732f06430485f815b011e1acc058853702523f62004c27300060024058803d042201fcaa9800f0026039c0068f1915ba01f4030400d807a0024006807f002605d4aa9802b3052000c07388b304e2420a006c03d001201fc0098003001e0034058821103b201f40e3400fa5a653848ec93e900aa00bc01c400da07a095c015903923b640da004c211000602c40098175014e085c147807d03b22bd456e8b19162e40f42968298800702c4004800301e605b2001c00d00124f2c0018273042206dcbac816b02da490c09980f12af61a4c05590d12296089cafb400da60a002600181b7001207cc0d7812106da06e40558abd023a047c24d819702b60d9c35a808e8013004c00481b704e6144c001815b011e1ad49fd81b70156089ca154009800609cc004800d089600d4011814b0311003600480e301e6047c27984e703b5002600780d504e60034004836d2cd6004c0ad808f0d6a494c1b1824d036a244cb8581d4801f03541398009043e08a408a8ac524a61ad41124003801a09cc06a81b70006087c11481c3022209a4562808902ce003c00492530d6a0bdc047809904a6029c9bc400f801a11d40be4009801206dc1138fd72e1a429c03390aa8007003406a92d103ee05f424384810026056c04786b50d62000c0c08665030e2a64266816700a613141418571040a4da425280388007004c0ad800d02fa121c01e848108ea4b4413381b701124ee414a93770b5a043c0018125001e059c089400f836e049401e800d01aa002410881390d4e4444996800f103d04e6139824f049a04e2092c1f32531003e0078383071a051a089d0ab214e3c4c85293a51fad004633284cc801b09cc006801302b605d4047862d0d62198c092400d84e605f403f803d2f0600340db80130c5a221c0ad85d7069e004410f814503ba09a40318138802309cc03f803d2f060034009815b02fa18b49c68fb90bbe221c0db829f06da0484008407f89f601fa06ac11301625d2414480d502a2087404783d128bd035608980b1013e08f4763973300423d5406a8139842206dc00581388513087c11490ec822702c4ba4833d02a2087404787050e0e13e40894139844e42c2006c139001909ce0a8822580de023a108c1b7017d07f612b81fd044a00f484191571cbd05f60ba801280ff01fc0be4129a79615da066c2f1025101fe139821100fe033485f427384e600ac0fd8e6c84e742dc1098e748423095c1188e74827304e47378211216504e60fe82251cd904de09c81370215076e0ad85ac82e70544080958c81630854009406f82b6004a01bc03700de02c4119827280df07f41088e62806f39848488225212900be01b80e3231600ba019c209292100be0878117005e05f40178173063a03da017c013051203fc07180e1022e043c14997fb0d26176c010802f006632acb388109022a037c0ad81d10992076c01b802f004215b4148815500dd0a4607b81d48023089c0084289822e043c148829284eb056c9cd829c81270c4c1534073812643fa00ac013000b00f400a8005243e056c13a809d029252540398447012643fcb77880d0342502a039c03d002a09d404e800502b6028403940ef96b2082c57240a1a92a5bbc14480a080e700149a6814900e603bc013885c80e700f400a8275013a00140a4807305362064ae480e70496428a14dc275007a027487f4275802a001413a803d04a2487c14d829302b6525414ed6450b590a6e0ad815f00e320342eb807084eb056c13a921f101a0a4c2d6949526a50a5e27986bb03890a4608097fa802b00f400a8291052e056c02d8e9f015615445b142978522005407f80bf002605940d38e9f015615442d6857f2f1a2d9a148c0530009020e13581ab2061001e00382ae8003020c000428f800e0a5a0d4c00703510a36003933c845f08bc00040b181620002065c0cb00010a2e00391d4850f001c9b7427d800e43a213cc00729a509de00392f084e709cc000427585220002138c00706f50986130800084db001c16140ef81de00020a2c007028909ae0038ef4815b001c0564269800e20f2129c0070539094600391cc8497001c7814243800e4772120c00720e908fe8fd80008473001c61e4229800e38b2113c0071ed9087e003925a843b4a2c000421b9982000210acff7000107fe7ac800083f3) (ReplayFast.packedGroup 6 0xc2019c7e9015500c610b8031038e01247af4031805a008e05f80310155008600e801702a206cc005917f0b3e00142bc81b504da131c01093bb0336199c0c340218366073c17881c503d2199c117401d802e05440d9800b22fe167c0e795090af2007417881c51d3607a200ec5bf02a204dcb9185bf0396074401090fd1db61962005c00302a206cc80e81cf002e001402d80bd001605e420d801d008a072c0e880230066000c00b805b000a05440d9901d00160114011908124f2073c18e803503c208aa01ac00302a2005c0d9901d000a016c00580450046039c05081cf017a091c01a817900ba032406e80aa809301e40a0805e808b000c0a881b3002e016c80e800b014200140e780bd048e00d40bc805d0836054c18e81d30002275c03181f1011a05dc14a40358236389c1188f9a806743f4012c2032c09008e0c8841a800b004c00180250b6e005c02d8151039e06cc2cf81cb03a2169c80e8033271a00141b780cf03625b241fc9648800b000c02d938d005a00d40a881cf060e06cc01685b70bda02fc0558023027a0184021811902820bac12280051cca04d41f18259049208ac46497eb190e2eac1c58389009203447b040238156008c073820f01460b440ca4035960e4e3405f8adb15ee2bfc05480ad010100cebef90fd047d009600185b7002e054452e827703d200b40e781b30b3e407405d80bd063a05cc1b48615001609ecbef8e1b0a4606fa010c1510b7e2aea00bc1510069001e0038017003700045264017808a000c00b801b0202001c10b80e702ba03fc0aa86bb004a386419a91e300660804010403380060dbc10180ce804b000c35d80530d6e006c00b815d000e040410b80e701fe055418b81b9006600940f183a50b5a3e0c51840538006005c0ae80070036040410b80e701fa09040e5850500a6035c03a8033041a2baa029c003003603f412085050396045c00b8101000e085c073815d01fe055470c8335046e3fcc5188f0f236a01d40fc40458006005c0ae80070036040410b80e701fa03fc0aa809302de014c70c833505e2072403a822b2ada0112029c00302de085c0738155062206e408585bf00660784106807515d500ce07f80bf031e01d4030803195b6008e0b18ade802f000c080815d000e006c10b80e701fa055404f826d0212008c00b947d0346061409d82210982002c3048601006605bc1118031037a098c1888349059628c40094033801605543f582970b5a031a00bc003021209b40ae8a5d023a06ec9bb80170af1008e084806d07ad006e00180fd0202106c03380070036004c0e880e70046034c1388036804703f408080568037040410b80e701fa05540f492e50046106c0e2800a800f000c07e815d020200cc00d81e925ca055420d800b0c12014c00340578412015620d88192921001e0e980f901fe079c70c8209000e036c71182131f2100ce07f819103a6018c0f38e19017e04b41bf8a52800f03fc4f2810506fe001a00dc0030026057413f837501fa04040aa841b00aa00cc178822f012605bc111833526e600dc02b801b050a069202bc2f1068a0d9c0cc841b060e20641048e5b1e4a225483040338006004c07e81010836019c02a815d04fe099c07f81550066019402b86b90bf60cd4005828b25c9019e07e860102fe002a032c0930005015e0c9954300ad00ce20d81cb01fe05540f2818f21b60cd417991bd2f0a41b440c803280af015c7a18b5c80af03f42f683070412396c74e80c11c9d01561ba8055034a06340018375002601540d280fd0202106c0ae80ff0ade16b428a817f0516386405f881904125af202ac00300260dd40c3810102ba06a414080b5050a26a473f405385e2071201fc0f7000500f61688ada8003000c0a480f7028604b40558013149e00f40d3800114c20a6452f403d8006099c07382d104123dd404e8f768073069c00080b7038e226c09f403580de057a011c00305e205c418a831105e629740e9825d0046061c001814902aa1c14178831506221aec38686610cba085c10c80ab1c32297401681c90792053c14640238292386452e80c3005a008603a81c8801b000c1b38365062203da005c003052602740438072800703fc001400985e2080c46d40038012004c10d800302ca02ac05f800d0c5a002c0a1802702822c140548adb003f19c4479400b8012004c0018165017e003400f821b0c5a0084011803f269a525442e8131088e144c00582a88047039c004821b0006059470b8f6f020e00ac062827c80430024009821b000605940ad938d0292385c08380b9294200f2006c0ab02b607fc006802116060504011819116b1008e004821b00060594073824b1ede487c01f94951cbe420c1098233007a4d04842402182b607fc00680210006059428f8085004602a457e8191041a039c56d8af705a201dc8418b072ff616fc25495c48047000c0b280850156152c0a08533104e20ac42187d72861008600180ab02ca056c5b28aff02820214b008b5503222b9a006ca5b000600240a1814902ca086c0068f5b02b6152c28f8a5f010a14cc52c85ef1056018c3eb804e803f00240aa80910116038406f8021003e08ec0b493af019a0caa004c7c70011003e0a08be88013004c00480aa801b1d54535834b01d2385c7bd9341042600f2004c0030012052400680231e8a))) (q (ReplayFast.packedGroup 6 0x5040098a59008a2d5200dc0ab002a006c09782090292050c006810101fe02fc0038a6103a607a433886931f59006e00a800d000b00143164015807e03fc05f800d002203f405380150052006c00e802300420464093812c80471b345c0812714c10086006801101fa03fc014806301fe02fc007820703ea3344529401d96f21b34031801c803703fc05f801116b61b3409a8b5916ba29641ba823500360bc40c6970b06ce0de460b4015802a0034008827f14b100560078207007e00bc00680a701fa03fc05f81f5028600545308a53009e1b342d882eb0f9a008c3a74015827e5134595400f804203fc05f800f002a2b6c00cc0a9000a23cc3388b04802b004c05f800f001a00440038015029a04d409680ab02820c1401c87d30faa08243ad875d000a05ec31680b7014a590ca05867104ea090c34c82311f2d005600780e7001a004400a82d121c601241384015800e4c3c182852d0a6240cc9679094801f004c01680b3001a004400a80170032006c1b68063045a2c445ac8b5d16aa0bc4007401b80622c9200bc017149d0066009802d016600443e88032802b004c01680b3001a00440808663004e0584527812d14a6298461f86712769003600680aa801f1b3c026400d801a0504009803f015200ec0078379001a0dfc0028019002a2bda00cc15b004a04140318a86802b0dbc00c400f8042004c07f800d002a2bfc00d8b8d17da03ec1dd96cd05a2566433486710cda2f840078b0700a60544b02401b801a009407f80bf0d9e006a012c00113ad006e0aa815b015200f4acc8afd0cd219c43368b05004a2c1a00ac00d15fa056c0c88142801b00540068afd0026056c0c88a4e802f064457e4015802a005c0094015802a00340738adb160602b40429097101a3dda00ac03f001a02a4020801302b6003407f803d017e2b6c57f800115fa0054b218b0701022bda00bc01703650036009815b001a006c019c135032204b200dc013007e05540d9800d01da154428f8033003600040954033838e08e406c401b801a004c01f8155036603b42a8851f02b600ec00a81352c86198408c8061008619b491e922d0faa16bc41494830bc50056a52865b198e16e4a98400d802600ec01b80510066055400d81b304e22d5457286cf006a2c94117836f05e20634006970b0136012c00a8379041656645ac86710cda196c1308b808067014401b803b004203fc0198035173d00ce54e815b185606341b781cb00660672028c051003700dc00d4051806e056c01d805105a200fc02a82f104061494b21970b16f647ac5b24055806a03fc4808b270d9e0f7c18083051dae1a941038b2b1756198470d85231cca062c2f98b2f0afe15ec01484972a69014e0ad82030a4a590c62b8c470cda56641bc80332e15014601b815b01fe012600482030a4a590c575403782b600dc0c8803716aa005c0d980458aa2147c0e0802716b2239c5ae8533108a54e201bc15b00762964031944d14a500d6913946880671aec35a94150b3e057a018c19114a500be32f82550129008e294852707820c02010c307007d007609f8cd11655000e01b80028033032c001401784a2000a00ac8a9000500460ae80028017055c0014007813a000a002c003000e005c00280fd203a040404e85ed0836019c14986090016004400e80150042039c8b1827904522a6c15b821f04ce0064aa180231cfa395c74380c1060e0c2c0b68e2e804707ec88090790d2a43d2010ce6103f6424a00ed05f03f6392a00ac00b000a03f480e80170202001c20d8067002a3a2434b8e8e802b004400280fd002e07ec02880148023000c002809d01fa407400b8101000e106c03380550006001407e901d000e040420d80670016027488380170526182483082b321f63a2c081806909ae17b416680e722c609e41148a9b20f6099c00c90dd03d6550c87b96670c6e1ee40608a450fde0e3433d400b800a040407e8819000f004c0168007001600040048003000a027407e80070026057400b81ef005e0a340e980f90b5a002c080866500224d0c14a809704c9002e001800502ba00040318a4c800f00fc001800501fa0404005908102ba06440c18017203a02740a88071003a49e4003401d81ce09ac0d5808301ca077a005c003000a027407e901d002e0a4c8bf84c7033e03dc001800501fa027480e8017052600740e6800a803b000c00b800501fa057404e9353231616b40d64017800a040407e8017022e034c20d881925ca1394288817f22d2000c07e809d000603dc183802d015602cc10490ef205243dc88383170632418400e8f06802f005c00280fd22d21804273860922fe0d6c2ba401d857243bc1e59102802f000c00280fd22d2057400b801d0342065c12d8578803b000c00280fd0482005c00e94a7039603dc8b4901d013a008401b826b1cca05a400340218006001407e8241002e072c07b901d02020274840816900150076001800502ba064200bc003000a03f412080f722d240740ae809d03ae0524005c0070155001600b80eb000900260118060800b004c002801702a206cc2cf800b22fe002408692f30546000c0a881b322fe073c2ba86b70a425924b2383171032437a004c003002e05440d9800b203a073c002805b042e007401080a108365fec84093e7256e039c93c80f503d2017412f80330012) (q (ReplayFast.packedGroup 3 0x8240a08207000a011c330810101ce02fc00880070026048c13a80030056000452696430392016456f400181fe02fc006800502020054073800f003600240558141041219840918013040e011c0038275000600ac338801128160004b2182d104de010c91e87d30eb61a640d180ae8007002c0038f7500e2000a002c00d001e03fc00a801b000a002605f801101fa029c00e820b001208342f7401d838e2bac00f8b7880370054006801b014e03bc007401b802a039c01f80ff017e02ac0078207001a002c00381410412296409a8ae504e2082c01a8f7516b22c94038934d05e206341b781312c45005600a801b0156) (ReplayFast.packedGroup 1 0x680110002000c00b8ada8007000407f8019017d0006055800d001e03fc00a801b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39245 : (runProg 6 (evenMask 217) (s39245,get4 s39245 0) p39245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h42 h46 h52 h56 h64 h76 h80 h84 h90 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R Z7288 u52 52),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5348 u90 90),Z1706,Z1706⟩,⟨Z2645,Z6722,Z2645,Z2645⟩⟩,⟨⟨Z163,Z3864,(R Z7688 u28 28),Z163⟩,⟨Z1109,(R (R Z4938 u14 14) u90 90),Z1109,Z1109⟩,⟨Z1860,Z5583,Z1860,Z1860⟩,⟨Z2864,Z6852,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4136 u20 20) u84 84),Z7811,(R u7 Z340 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5848 u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3123,Z6976,Z3123,Z3123⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4434 u107 107),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1560,(R (R Z5183 u20 20) u84 84),Z1560,Z1560⟩,⟨(R (R Z2422 u45 45) u48 48),Z6406,(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3388,(R Z7132 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3690,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z917,(R Z4822 u76 76),Z917,Z917⟩,⟨(R Z1762 u106 106),(R (R Z5401 u48 48) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2694,Z6743,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3974 u14 14) u76 76),Z7723,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z4960 u14 14),Z1129,Z1129⟩,⟨(R u109 Z1899 109),(R Z5637 u48 48),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2939 57),(R Z6876 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4176 u20 20) u84 84),(R Z7840 u52 52),(R u1 Z398 1)⟩,⟨Z1378,(R (R Z5102 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6006,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3246,Z7003,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z690 80),(R Z4539 u38 38),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1588,(R Z5215 u48 48),Z1588,Z1588⟩,⟨Z2488,Z6502,Z2488,Z2488⟩,⟨Z3495,Z7163,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,Z7547,(R u1 Z38 1)⟩,⟨Z969,(R (R Z4875 u76 76) u107 107),Z969,Z969⟩,⟨Z1803,(R Z5458 u38 38),Z1803,Z1803⟩,⟨(R (R Z2744 u54 54) u61 61),Z6795,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R (R Z4014 u76 76) u107 107),(R Z7751 u28 28),Z296⟩,⟨(R u71 Z1169 71),(R (R Z4995 u14 14) u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1966,(R Z5691 u48 48),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6895,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u42 Z456 42),Z4247,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5123 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2206,Z6114,Z2206,Z2206⟩,⟨(R u126 Z3306 126),Z7035,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4658 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5266 u38 38),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6574,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,(R Z7217 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,Z7608,(R u65 Z70 65)⟩,⟨Z1073,(R (R (R Z4916 u14 14) u20 20) u84 84),Z1073,Z1073⟩,⟨Z1836,Z5505,Z1836,Z1836⟩,⟨(R u126 Z2815 126),Z6831,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4067 u14 14),Z7778,(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),(R (R Z5060 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1996 7),(R Z5752 u38 38),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6919,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z518,(R Z4335 u107 107),Z518,Z518⟩,⟨(R Z1495 u125 125),(R (R (R Z5147 u20 20) u38 38) u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2285,Z6218,Z2285,Z2285⟩,⟨Z3351,Z7095,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4747 u14 14) u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u80 Z1652 80),(R (R Z5316 u38 38) u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2605,Z6670,Z2605,Z2605⟩,⟨Z3591,(R Z7254 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7335,(R u1 Z7 1)⟩,⟨Z873,(R (R Z4777 u48 48) u76 76),Z873,Z873⟩,⟨(R u42 Z1732 42),(R Z5357 u90 90),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2649,Z6726,Z2649,Z2649⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3880,(R Z7693 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R (R (R Z4943 u14 14) u90 90) u107 107),Z1114,Z1114⟩,⟨Z1864,Z5593,Z1864,Z1864⟩,⟨Z2869,Z6858,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4142 u20 20) u84 84),(R Z7815 u52 52),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1355,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1355,Z1355⟩,⟨Z2067,Z5864,Z2067,Z2067⟩,⟨(R u126 Z3204 126),(R Z6982 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z631,(R Z4471 u38 38),Z631,Z631⟩,⟨Z1568,(R (R Z5189 u20 20) u84 84),Z1568,Z1568⟩,⟨(R Z2427 u45 45),Z6426,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3425,(R Z7136 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,Z7508,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R (R Z4831 u48 48) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1768,(R Z5417 u90 90),Z1768,Z1768⟩,⟨(R Z2713 u120 120),Z6747,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7736 u28 28),(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),(R (R Z4972 u14 14) u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u109 Z1905 109),(R (R Z5654 u38 38) u107 107),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u121 Z2949 121),Z6880,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4187 u20 20) u84 84),(R Z7851 u52 52),(R u65 Z415 65)⟩,⟨Z1386,(R (R (R Z5108 u20 20) u48 48) u84 84),Z1386,Z1386⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6022 u52 52),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3256,Z7017,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z716 7),(R Z4598 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1592,Z5233,Z1592,Z1592⟩,⟨(R u80 Z2499 80),Z6518,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3503,Z7167,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨Z1046,(R Z4896 u76 76),Z1046,Z1046⟩,⟨(R Z1816 u107 107),(R Z5479 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2757,(R Z6808 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z306 7),(R Z4030 u76 76),(R Z7759 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5005 u14 14) u38 38) u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1974 u110 110),Z5701,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3021 57),(R Z6899 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4254 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1461,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1461,Z1461⟩,⟨Z2213,Z6138,Z2213,Z2213⟩,⟨Z3320,Z7046,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z787 80),Z4679,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1635 80),(R Z5284 u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2556,Z6610,Z2556,Z2556⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,Z7623,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z4921 u14 14) u90 90),Z1077,Z1077⟩,⟨Z1847,(R Z5521 u38 38),Z1847,Z1847⟩,⟨Z2825,(R Z6837 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4088 u14 14) u107 107),Z7791,(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2012 71),(R (R Z5800 u48 48) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6926,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4371,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R (R (R Z5161 u20 20) u84 84) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6358,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1669 1),(R Z5322 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2611,Z6690,Z2611,Z2611⟩,⟨Z3609,Z7262,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,Z7339,(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z4790 u76 76) u90 90) u107 107),Z897,Z897⟩,⟨Z1744,(R (R Z5372 u38 38) u90 90),Z1744,Z1744⟩,⟨Z2657,Z6734,Z2657,Z2657⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3884,Z7705,(R (R Z192 u76 76) u84 84)⟩,⟨Z1119,(R (R Z4948 u14 14) u90 90),Z1119,Z1119⟩,⟨Z1868,(R Z5604 u38 38),Z1868,Z1868⟩,⟨(R Z2875 u120 120),Z6863,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7822,(R u71 Z366 71)⟩,⟨Z1368,(R (R (R Z5091 u20 20) u38 38) u84 84),Z1368,Z1368⟩,⟨(R Z2077 u120 120),Z5958,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3211,(R Z6990 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z641 109),Z4498,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1575,(R Z5195 u90 90),Z1575,Z1575⟩,⟨Z2435,(R Z6442 u52 52),Z2435,Z2435⟩,⟨Z3437,Z7148,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,Z7517,(R u65 Z30 65)⟩,⟨Z954,(R Z4843 u76 76),Z954,Z954⟩,⟨Z1787,(R Z5432 u38 38),Z1787,Z1787⟩,⟨(R (R Z2717 u84 84) u120 120),Z6757,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z288,(R (R Z3986 u76 76) u90 90),(R Z7740 u28 28),Z288⟩,⟨(R u7 Z1146 7),(R Z4979 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1920,(R Z5659 u38 38),Z1920,Z1920⟩,⟨(R u121 Z2955 121),Z6887,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4199,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5113 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6054,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R Z3260 u125 125),Z7021,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4614 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,Z5245,Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R Z6542 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7176,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R Z7591 u28 28),(R u65 Z62 65)⟩,⟨Z1054,(R (R (R Z4906 u14 14) u20 20) u84 84),Z1054,Z1054⟩,⟨Z1820,(R Z5492 u48 48),Z1820,Z1820⟩,⟨(R Z2766 u125 125),(R Z6816 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4046 u76 76),(R Z7763 u28 28),(R u7 Z312 7)⟩,⟨(R u56 Z1197 56),(R (R Z5028 u14 14) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1981 7),(R (R Z5732 u38 38) u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z6905,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,(R (R Z4271 u38 38) u90 90),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5136 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u42 Z2246 42),Z6158,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3324,(R Z7051 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z799 80),Z4716,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1641,(R Z5297 u48 48),Z1641,Z1641⟩,⟨(R (R Z2584 u52 52) u58 58),Z6626,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3566,Z7243,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,Z7639,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4925 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1852,(R Z5541 u38 38),Z1852,Z1852⟩,⟨(R u56 Z2830 56),(R Z6842 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4119 u14 14),Z7800,(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R (R Z5071 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),(R Z5813 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,(R Z6957 u52 52),Z3107,Z3107⟩⟩,⟨⟨Z548,(R Z4380 u38 38),Z548,Z548⟩,⟨(R u126 Z1541 126),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u109 Z2336 109),Z6374,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3375,Z7121,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1692 65),(R (R Z5333 u48 48) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6710 u52 52),Z2632,Z2632⟩,⟨Z3614,(R Z7270 u52 52),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R Z7359 u28 28),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z4806 u48 48) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1757,(R (R Z5389 u90 90) u107 107),Z1757,Z1757⟩,⟨Z2662,Z6739,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3907,Z7713,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R Z4953 u14 14),Z1125,Z1125⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5632 u48 48),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6867 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4170 u20 20) u84 84),(R Z7828 u52 52),(R u71 Z370 71)⟩,⟨Z1373,(R (R Z5097 u20 20) u84 84),Z1373,Z1373⟩,⟨(R Z2081 u120 120),(R Z5990 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6997 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4518 u38 38) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1581,(R Z5206 u90 90),Z1581,Z1581⟩,⟨(R Z2452 u107 107),Z6466,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3446,Z7155,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R Z7524 u28 28),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4869 u48 48) u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,(R Z5447 u48 48),Z1791,Z1791⟩,⟨Z2738,(R Z6762 u52 52),Z2738,Z2738⟩⟩,⟨⟨Z292,(R Z3999 u76 76),(R (R Z7746 u28 28) u52 52),Z292⟩,⟨(R u71 Z1161 71),(R Z4989 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1956,(R Z5678 u107 107),Z1956,Z1956⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4218 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2197,Z6082,Z2197,Z2197⟩,⟨(R u126 Z3293 126),(R Z7025 u52 52),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4619 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1603,Z5252,Z1603,Z1603⟩,⟨(R u121 Z2538 121),(R Z6558 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3525,Z7204,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z7595 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z1064,(R (R (R (R Z4910 u14 14) u20 20) u38 38) u84 84),Z1064,Z1064⟩,⟨Z1827,Z5497,Z1827,Z1827⟩,⟨(R Z2771 u125 125),Z6822,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4055 u14 14),(R (R Z7768 u28 28) u52 52),(R u7 Z317 7)⟩,⟨Z1222,(R Z5056 u14 14),Z1222,Z1222⟩,⟨(R u7 Z1990 7),(R Z5745 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6912,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,(R Z4307 u90 90),Z503,Z503⟩,⟨Z1484,(R (R (R Z5142 u20 20) u38 38) u84 84),Z1484,Z1484⟩,⟨(R u42 Z2256 42),(R Z6194 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3333,Z7084,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4736 u14 14) u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u80 Z1646 80),Z5309,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2596,(R Z6646 u52 52),Z2596,Z2596⟩,⟨Z3572,(R Z7250 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7662,Z141⟩,⟨Z1105,(R Z4933 u14 14),Z1105,Z1105⟩,⟨Z1856,(R Z5570 u48 48),Z1856,Z1856⟩,⟨Z2838,(R (R Z6846 u28 28) u52 52),Z2838,Z2838⟩⟩,⟨⟨Z334,(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7806 u52 52),Z334⟩,⟨(R u121 Z1280 121),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2024,(R Z5842 u48 48),Z2024,Z2024⟩,⟨Z3118,Z6966,Z3118,Z3118⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4415,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1553,(R (R Z5178 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6390,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3382,(R Z7128 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R (R Z5341 u38 38) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z6718,Z2640,Z2640⟩,⟨Z3619,Z7279,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7289,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4771 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5350 u90 90),Z1712,Z1712⟩,⟨Z2646,Z6723,Z2646,Z2646⟩⟩,⟨⟨(R Z164 u20 20),Z3866,(R Z7689 u28 28),(R Z164 u20 20)⟩,⟨Z1110,(R (R Z4939 u14 14) u90 90),Z1110,Z1110⟩,⟨Z1861,(R Z5587 u38 38),Z1861,Z1861⟩,⟨Z2865,(R Z6854 u52 52),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4138 u20 20) u84 84),Z7812,(R u7 Z341 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2057,(R Z5849 u48 48),Z2057,Z2057⟩,⟨(R u126 Z3200 126),Z6978,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4435 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1563,(R (R Z5185 u20 20) u84 84),Z1563,Z1563⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6410 u28 28),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3390,(R Z7133 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,Z7494,(R u65 Z23 65)⟩,⟨Z932,(R Z4824 u76 76),Z932,Z932⟩,⟨(R Z1763 u106 106),(R (R Z5402 u48 48) u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2695,Z6744,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3975 u14 14) u76 76),(R Z7725 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4965 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1900,Z5648,Z1900,Z1900⟩,⟨(R u57 Z2941 57),Z6877,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4182 u20 20) u84 84),(R Z7844 u52 52),(R u1 Z401 1)⟩,⟨Z1379,(R (R Z5103 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6010,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3247,Z7009,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z692 80),(R Z4547 u38 38),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1589,Z5220,Z1589,Z1589⟩,⟨(R u80 Z2489 80),Z6506,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3498,Z7164,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,Z7548,(R u1 Z39 1)⟩,⟨Z1023,(R (R Z4883 u48 48) u76 76),Z1023,Z1023⟩,⟨(R Z1813 u107 107),(R Z5463 u38 38),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2748,(R Z6796 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z297,(R (R Z4022 u48 48) u76 76),(R (R Z7752 u28 28) u52 52),Z297⟩,⟨(R u71 Z1171 71),(R Z4996 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1969,Z5696,Z1969,Z1969⟩,⟨Z3018,Z6896,Z3018,Z3018⟩⟩,⟨⟨(R u42 Z460 42),Z4248,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5125 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2207,Z6118,Z2207,Z2207⟩,⟨(R Z3315 u120 120),Z7041,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4660 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5267 u38 38),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6582,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,Z7220,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,Z7613,(R u65 Z71 65)⟩,⟨Z1074,(R (R (R Z4917 u14 14) u20 20) u84 84),Z1074,Z1074⟩,⟨(R Z1842 u52 52),Z5508,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2816 126),Z6832,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4068 u14 14),Z7779,(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5061 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),(R (R Z5796 u48 48) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6920,Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4342 u48 48),Z519,Z519⟩,⟨(R Z1496 u125 125),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6226 u52 52),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z811,(R (R Z4749 u14 14) u76 76),Z811,Z811⟩,⟨Z1654,(R (R Z5318 u90 90) u107 107),Z1654,Z1654⟩,⟨Z2607,Z6674,Z2607,Z2607⟩,⟨Z3593,(R (R Z7255 u28 28) u52 52),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,Z7336,(R u1 Z11 1)⟩,⟨Z882,(R Z4780 u76 76),Z882,Z882⟩,⟨(R Z1735 u38 38),(R Z5362 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2651,Z6727,Z2651,Z2651⟩⟩,⟨⟨(R Z189 u76 76),Z3881,(R (R Z7695 u28 28) u52 52),(R Z189 u76 76)⟩,⟨Z1115,(R (R (R Z4945 u14 14) u48 48) u90 90),Z1115,Z1115⟩,⟨Z1865,Z5596,Z1865,Z1865⟩,⟨(R Z2872 u120 120),Z6859,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4144 u20 20) u84 84),(R Z7817 u52 52),(R u71 Z363 71)⟩,⟨Z1358,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1358,Z1358⟩,⟨Z2069,Z5868,Z2069,Z2069⟩,⟨(R u126 Z3206 126),Z6985,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4478 u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1569,(R (R Z5192 u20 20) u84 84),Z1569,Z1569⟩,⟨(R u109 Z2429 109),Z6430,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3427,Z7141,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7510 u52 52),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),(R Z4832 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1771,(R Z5420 u38 38),Z1771,Z1771⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6754 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7737 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),(R Z4975 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u109 Z1908 109),(R (R Z5656 u38 38) u48 48),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z2951 121),(R Z6881 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4188 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R (R Z5109 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6026,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3257,Z7018,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z719 7),(R Z4599 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1594,Z5235,Z1594,Z1594⟩,⟨(R u80 Z2500 80),(R Z6526 u52 52),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3505,(R Z7168 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R Z7588 u28 28),(R u1 Z43 1)⟩,⟨Z1049,(R Z4899 u76 76),Z1049,Z1049⟩,⟨(R Z1817 u107 107),(R Z5480 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2758,Z6810,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z308 7),(R Z4034 u76 76),(R Z7760 u28 28),(R u7 Z308 7)⟩,⟨Z1177,(R (R Z5006 u14 14) u38 38),Z1177,Z1177⟩,⟨(R Z1975 u110 110),Z5703,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4255 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5131 u20 20) u48 48) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z3321,Z7047,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z788 80),Z4687,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1637,(R Z5292 u48 48),Z1637,Z1637⟩,⟨Z2560,Z6614,Z2560,Z2560⟩,⟨Z3550,Z7234,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7625 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z4922 u14 14),Z1079,Z1079⟩,⟨Z1848,(R Z5523 u107 107),Z1848,Z1848⟩,⟨(R u56 Z2826 56),(R Z6839 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4099 u14 14),(R Z7796 u52 52),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R (R Z5067 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2013 71),(R (R Z5801 u48 48) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6928,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4374,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1530 126),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6362 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3359,(R Z7108 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5325 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2612,(R Z6694 u52 52),Z2612,Z2612⟩,⟨Z3610,Z7265,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7355 u28 28),(R u1 Z15 1)⟩,⟨Z909,(R (R (R Z4792 u48 48) u76 76) u90 90),Z909,Z909⟩,⟨Z1750,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1750,Z1750⟩,⟨Z2658,Z6735,Z2658,Z2658⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3886,Z7707,(R (R Z193 u76 76) u84 84)⟩,⟨Z1121,(R (R Z4950 u14 14) u90 90),Z1121,Z1121⟩,⟨Z1869,(R Z5607 u38 38),Z1869,Z1869⟩,⟨(R Z2876 u120 120),Z6864,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4162 u20 20) u48 48) u84 84),Z7823,(R u71 Z367 71)⟩,⟨Z1369,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1369,Z1369⟩,⟨Z2078,Z5974,Z2078,Z2078⟩,⟨Z3231,(R Z6992 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u109 Z644 109),Z4506,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1578,(R Z5196 u90 90),Z1578,Z1578⟩,⟨Z2437,Z6446,Z2437,Z2437⟩,⟨Z3441,(R Z7150 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,Z7518,(R u65 Z31 65)⟩,⟨Z956,(R Z4845 u76 76),Z956,Z956⟩,⟨Z1788,(R Z5436 u48 48),Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),Z6759,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R Z3990 u76 76),(R Z7741 u28 28),Z289⟩,⟨(R u7 Z1148 7),(R (R Z4980 u14 14) u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,(R Z5661 u38 38),Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z6888,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4200,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R (R Z5114 u20 20) u84 84),Z1392,Z1392⟩,⟨(R (R u42 Z2160 42) u58 58),Z6058,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z3261 u125 125),Z7022,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4615 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,Z5246,Z1600,Z1600⟩,⟨(R u57 Z2512 57),(R Z6546 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z7178 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R Z7592 u28 28),(R u65 Z63 65)⟩,⟨Z1056,(R (R (R Z4907 u14 14) u20 20) u84 84),Z1056,Z1056⟩,⟨Z1822,(R Z5493 u48 48),Z1822,Z1822⟩,⟨(R Z2767 u125 125),Z6818,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4050 u14 14) u20 20) u84 84),(R (R Z7764 u28 28) u52 52),(R u7 Z314 7)⟩,⟨(R u56 Z1202 56),(R (R Z5037 u14 14) u48 48),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u7 Z1984 7),(R (R Z5734 u38 38) u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6906,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z496,(R (R Z4278 u90 90) u107 107),Z496,Z496⟩,⟨(R Z1473 u61 61),(R (R Z5137 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2250,(R Z6162 u52 52),Z2250,Z2250⟩,⟨Z3325,Z7052,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z800 80),Z4731,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1642 80),Z5298,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6634,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3568,Z7244,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7641 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4926 u14 14) u38 38),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1853,(R (R Z5552 u48 48) u107 107),Z1853,Z1853⟩,⟨(R u56 Z2832 56),(R Z6843 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4122 u20 20) u84 84),(R Z7801 u52 52),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z5072 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2021 71),(R Z5838 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3115,(R Z6961 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z550,(R Z4387 u107 107),Z550,Z550⟩,⟨(R u126 Z1542 126),(R (R (R Z5174 u20 20) u48 48) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u109 Z2339 109),Z6378,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3376,Z7123,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4757 u20 20) u38 38) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5336 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,Z6713,Z2633,Z2633⟩,⟨Z3615,Z7273,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R (R Z7360 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4807 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1759 u106 106),(R (R Z5397 u48 48) u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2663,Z6740,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,Z7714,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R Z4954 u14 14),Z1126,Z1126⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z5633 u48 48),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6868,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4171 u20 20) u84 84),Z7829,Z387⟩,⟨Z1375,(R (R Z5098 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2082 u120 120),Z5994,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6998 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4519 u38 38) u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1582,(R Z5207 u90 90),Z1582,Z1582⟩,⟨Z2485,Z6478,Z2485,Z2485⟩,⟨Z3449,(R Z7156 u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7526 u28 28),Z35⟩,⟨(R Z966 u84 84),(R (R Z4871 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1792,Z5448,Z1792,Z1792⟩,⟨(R (R Z2740 u54 54) u61 61),Z6772,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4002 u76 76),(R Z7747 u28 28),Z293⟩,⟨(R u71 Z1163 71),(R Z4990 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,(R Z5679 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z6892,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4230,Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5120 u20 20) u48 48) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2198,(R Z6094 u52 52),Z2198,Z2198⟩,⟨(R u126 Z3294 126),Z7026,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4650 u48 48),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1604,Z5256,Z1604,Z1604⟩,⟨(R u121 Z2541 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z7208,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R Z7596 u28 28),(R u65 Z67 65)⟩,⟨Z1067,(R (R (R (R Z4912 u14 14) u20 20) u84 84) u107 107),Z1067,Z1067⟩,⟨Z1829,Z5498,Z1829,Z1829⟩,⟨(R u126 Z2803 126),Z6825,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4058 u14 14) u90 90),Z7769,(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5746 u38 38),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6913,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R Z4311 u90 90),Z514,Z514⟩,⟨Z1485,(R (R (R Z5143 u20 20) u38 38) u84 84),Z1485,Z1485⟩,⟨(R u42 Z2257 42),Z6202,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3335,(R Z7085 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4739 u14 14) u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u80 Z1649 80),Z5312,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2598,Z6650,Z2598,Z2598⟩,⟨Z3574,(R Z7251 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z156,Z3861,Z7663,Z156⟩,⟨Z1106,(R Z4935 u14 14),Z1106,Z1106⟩,⟨Z1857,(R Z5571 u48 48),Z1857,Z1857⟩,⟨Z2851,(R Z6847 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4130 u20 20) u84 84),Z7808,(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2030,(R Z5843 u48 48),Z2030,Z2030⟩,⟨Z3119,Z6968,Z3119,Z3119⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4419,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1554,(R (R Z5179 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6394 u52 52),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3384,(R Z7129 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R (R Z5343 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z6719,Z2642,Z2642⟩,⟨Z3620,(R Z7281 u52 52),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7292 u52 52),(R u1 Z5 1)⟩,⟨Z859,(R Z4772 u76 76),Z859,Z859⟩,⟨(R u42 Z1720 42),(R Z5351 u90 90),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2647,Z6724,Z2647,Z2647⟩⟩,⟨⟨(R Z165 u20 20),Z3868,(R Z7690 u28 28),(R Z165 u20 20)⟩,⟨Z1112,(R (R Z4940 u14 14) u90 90),Z1112,Z1112⟩,⟨Z1862,(R Z5589 u107 107),Z1862,Z1862⟩,⟨Z2866,Z6856,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4139 u20 20) u84 84),(R Z7813 u52 52),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2058,(R Z5852 u48 48),Z2058,Z2058⟩,⟨(R u126 Z3201 126),Z6979,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z628,Z4447,Z628,Z628⟩,⟨Z1564,(R (R Z5186 u20 20) u84 84),Z1564,Z1564⟩,⟨(R (R Z2425 u45 45) u48 48),Z6418,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3422,(R Z7134 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,Z7496,(R u65 Z24 65)⟩,⟨Z935,(R (R Z4827 u38 38) u76 76),Z935,Z935⟩,⟨(R Z1764 u106 106),(R Z5407 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2700,Z6745,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3976 u14 14) u76 76),(R Z7733 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4966 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u109 Z1902 109),Z5649,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2946 57),Z6878,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4183 u20 20) u84 84),Z7845,(R u1 Z402 1)⟩,⟨Z1384,(R (R (R Z5104 u20 20) u38 38) u84 84),Z1384,Z1384⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6014,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3254,Z7012,Z3254,Z3254⟩⟩,⟨⟨(R Z703 u110 110),(R Z4549 u38 38),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1590,Z5221,Z1590,Z1590⟩,⟨(R u80 Z2490 80),Z6510,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3500,(R Z7165 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,Z7557,(R u1 Z40 1)⟩,⟨Z1032,(R (R Z4887 u48 48) u76 76),Z1032,Z1032⟩,⟨Z1814,(R (R Z5474 u48 48) u107 107),Z1814,Z1814⟩,⟨Z2749,Z6798,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z302 7),(R Z4026 u76 76),(R Z7753 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z4998 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1971 u110 110),Z5698,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3019 57),Z6897,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4251,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5126 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2208,Z6126,Z2208,Z2208⟩,⟨Z3318,(R Z7043 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z749 71),(R Z4668 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5278 u48 48) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6594 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,Z7222,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3829,Z7614,Z87⟩,⟨Z1075,(R (R (R Z4919 u14 14) u20 20) u84 84),Z1075,Z1075⟩,⟨Z1845,(R Z5510 u38 38),Z1845,Z1845⟩,⟨(R u126 Z2818 126),Z6834,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4079 u14 14) u38 38),(R Z7780 u52 52),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5062 u20 20) u38 38) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2007 71),(R (R Z5797 u48 48) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6924,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4347,Z531,Z531⟩,⟨(R Z1497 u125 125),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6350,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3353,Z7100,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4750 u14 14) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5320 u48 48) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z6682 u52 52),Z2608,Z2608⟩,⟨Z3594,Z7258,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z7337,(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R Z4782 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1739,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1739,Z1739⟩,⟨Z2652,(R Z6729 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R Z190 u84 84),Z3882,(R Z7696 u28 28),(R Z190 u84 84)⟩,⟨Z1116,(R (R Z4946 u14 14) u90 90),Z1116,Z1116⟩,⟨Z1866,(R (R Z5601 u38 38) u48 48),Z1866,Z1866⟩,⟨(R Z2873 u120 120),(R Z6861 u52 52),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4146 u20 20) u38 38) u84 84),Z7819,(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R (R Z5088 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2071,Z5871,Z2071,Z2071⟩,⟨(R u126 Z3208 126),Z6986,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4486 u48 48),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1572,(R Z5193 u90 90),Z1572,Z1572⟩,⟨(R u109 Z2430 109),Z6434,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3428,Z7145,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7512 u28 28),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z4836 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1773,(R Z5424 u48 48),Z1773,Z1773⟩,⟨(R (R Z2715 u84 84) u120 120),Z6755,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3982 u76 76),(R Z7738 u28 28),(R Z270 u38 38)⟩,⟨(R u7 Z1143 7),(R Z4977 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u109 Z1911 109),(R Z5657 u38 38),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u121 Z2952 121),Z6884,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4191 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R (R Z5110 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6030,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R Z3258 u125 125),Z7019,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4606 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1595,(R Z5236 u38 38),Z1595,Z1595⟩,⟨(R Z2501 u110 110),Z6530,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3506,Z7169,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R Z7589 u28 28),(R u1 Z44 1)⟩,⟨Z1051,(R (R (R Z4904 u14 14) u20 20) u84 84),Z1051,Z1051⟩,⟨Z1818,(R Z5488 u48 48),Z1818,Z1818⟩,⟨Z2761,Z6811,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),(R Z4035 u76 76),(R (R Z7761 u28 28) u52 52),(R u7 Z309 7)⟩,⟨Z1182,(R (R Z5008 u14 14) u38 38),Z1182,Z1182⟩,⟨(R Z1976 u110 110),Z5704,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3029 57),Z6903,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4259 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5132 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u42 Z2244 42),Z6150,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3322,Z7048,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z794 80),Z4691,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1638 80),(R Z5294 u48 48),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6618,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3563,(R Z7238 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R Z7628 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z4923 u14 14),Z1082,Z1082⟩,⟨Z1849,(R Z5538 u38 38),Z1849,Z1849⟩,⟨(R u56 Z2827 56),(R Z6840 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4107 u14 14),Z7798,(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R (R Z5068 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2016 71),(R Z5809 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,Z6931,Z3105,Z3105⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4377 u38 38),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1535 126),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2332 109),Z6366,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3372,Z7114,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1675 1),(R Z5326 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z6698,Z2613,Z2613⟩,⟨Z3611,Z7267,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z7357 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4799 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1751,(R (R Z5384 u90 90) u107 107),Z1751,Z1751⟩,⟨Z2660,Z6737,Z2660,Z2660⟩⟩,⟨⟨Z194,(R Z3895 u76 76),Z7708,Z194⟩,⟨Z1123,(R (R Z4951 u14 14) u90 90),Z1123,Z1123⟩,⟨Z1870,(R (R Z5618 u48 48) u107 107),Z1870,Z1870⟩,⟨Z2877,Z6865,Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4166 u20 20) u84 84),(R Z7825 u52 52),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1370,(R (R (R Z5095 u20 20) u48 48) u84 84),Z1370,Z1370⟩,⟨(R Z2079 u120 120),Z5978,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6994 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z646,Z4508,Z646,Z646⟩,⟨Z1579,(R (R Z5197 u38 38) u90 90),Z1579,Z1579⟩,⟨(R u109 Z2441 109),Z6450,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3443,Z7153,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R Z7520 u52 52),(R u65 Z32 65)⟩,⟨Z958,(R Z4847 u76 76),Z958,Z958⟩,⟨Z1789,(R Z5443 u38 38),Z1789,Z1789⟩,⟨Z2719,Z6760,Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z3995 u76 76),(R Z7743 u28 28),Z290⟩,⟨(R u7 Z1149 7),(R (R Z4984 u14 14) u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1953,(R (R Z5673 u48 48) u107 107),Z1953,Z1953⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4204,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R (R Z5115 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2194,(R Z6062 u28 28),Z2194,Z2194⟩,⟨(R Z3263 u125 125),Z7023,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4616 u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1601,(R Z5247 u38 38),Z1601,Z1601⟩,⟨(R u57 Z2518 57),(R Z6550 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z7181,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R Z7593 u28 28),(R u65 Z64 65)⟩,⟨Z1058,(R (R (R Z4908 u14 14) u20 20) u84 84),Z1058,Z1058⟩,⟨Z1823,Z5494,Z1823,Z1823⟩,⟨(R Z2769 u125 125),(R Z6819 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4051 u14 14) u20 20) u84 84),(R Z7765 u28 28),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R Z5045 u14 14),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),(R (R Z5736 u38 38) u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R Z6907 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z499,(R Z4291 u90 90),Z499,Z499⟩,⟨Z1475,(R (R (R (R Z5139 u20 20) u38 38) u84 84) u107 107),Z1475,Z1475⟩,⟨Z2251,Z6166,Z2251,Z2251⟩,⟨Z3326,(R Z7058 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R (R Z4733 u14 14) u20 20) u76 76) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1643,Z5299,Z1643,Z1643⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6638,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3569,(R Z7246 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7648 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4930 u14 14) u48 48),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1854,(R Z5566 u48 48),Z1854,Z1854⟩,⟨(R u56 Z2833 56),(R Z6844 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4124 u20 20) u84 84),Z7803,(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2022 71),(R Z5839 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3116,Z6964,Z3116,Z3116⟩⟩,⟨⟨Z555,Z4399,Z555,Z555⟩,⟨(R u126 Z1546 126),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6382,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3378,Z7124,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5339 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z6715,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3616,Z7274,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7370,(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z4811 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1760 u106 106),(R (R Z5398 u48 48) u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2664,Z6741,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3931 u38 38),(R Z7716 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z4955 u14 14) u38 38),Z1127,Z1127⟩,⟨(R Z1897 u45 45),(R Z5634 u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6870,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4172 u20 20) u84 84),(R Z7830 u52 52),(R u1 Z389 1)⟩,⟨Z1376,(R (R Z5100 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨Z3243,(R (R Z6999 u28 28) u52 52),Z3243,Z3243⟩⟩,⟨⟨Z686,(R (R Z4528 u38 38) u48 48),Z686,Z686⟩,⟨Z1583,Z5209,Z1583,Z1583⟩,⟨Z2486,(R Z6486 u52 52),Z2486,Z2486⟩,⟨Z3489,Z7158,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R Z7527 u28 28),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R (R Z4872 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1794,Z5452,Z1794,Z1794⟩,⟨(R (R Z2741 u54 54) u61 61),Z6775,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R (R Z4006 u38 38) u76 76),(R Z7749 u28 28),Z294⟩,⟨(R u71 Z1165 71),(R (R Z4991 u14 14) u38 38),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1962,(R Z5687 u48 48),Z1962,Z1962⟩,⟨(R (R u121 Z2964 121) u125 125),Z6893,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z440,Z4231,Z440,Z440⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5121 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2200,Z6098,Z2200,Z2200⟩,⟨(R u126 Z3302 126),Z7027,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4651 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1605,(R (R Z5261 u38 38) u48 48),Z1605,Z1605⟩,⟨(R u121 Z2542 121),(R Z6566 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,Z7210,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,Z7605,(R u65 Z68 65)⟩,⟨Z1070,(R (R (R (R Z4914 u14 14) u20 20) u48 48) u84 84),Z1070,Z1070⟩,⟨Z1831,Z5502,Z1831,Z1831⟩,⟨(R u126 Z2806 126),(R Z6827 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4060 u14 14) u90 90),Z7772,(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5058 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),(R Z5748 u38 38),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),(R Z6915 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z515,Z4322,Z515,Z515⟩,⟨Z1487,(R (R (R Z5144 u20 20) u38 38) u84 84),Z1487,Z1487⟩,⟨(R u42 Z2258 42),Z6206,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3337,Z7090,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4745 u14 14) u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1650,(R Z5314 u90 90),Z1650,Z1650⟩,⟨Z2599,Z6654,Z2599,Z2599⟩,⟨Z3575,(R Z7252 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3862,Z7669,Z159⟩,⟨Z1107,(R Z4936 u14 14),Z1107,Z1107⟩,⟨Z1858,Z5576,Z1858,Z1858⟩,⟨Z2862,Z6848,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4131 u20 20) u84 84),Z7809,(R u7 Z337 7)⟩,⟨Z1296,(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),Z1296,Z1296⟩,⟨(R u56 Z2036 56),(R Z5845 u48 48),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3120,(R Z6972 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z599,Z4422,Z599,Z599⟩,⟨Z1556,(R (R Z5181 u20 20) u84 84),Z1556,Z1556⟩,⟨(R (R u109 Z2347 109) u125 125),Z6398,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3385,(R Z7130 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R (R Z5345 u48 48) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z6720,Z2643,Z2643⟩,⟨Z3632,Z7283,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4775 u76 76) u107 107),Z864,Z864⟩,⟨(R u42 Z1726 42),(R (R Z5354 u90 90) u107 107),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2648,Z6725,Z2648,Z2648⟩⟩,⟨⟨(R Z166 u20 20),Z3875,(R Z7692 u28 28),(R Z166 u20 20)⟩,⟨Z1113,(R (R (R Z4941 u14 14) u38 38) u90 90),Z1113,Z1113⟩,⟨Z1863,Z5592,Z1863,Z1863⟩,⟨Z2868,Z6857,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4140 u20 20) u84 84),Z7814,(R u71 Z361 71)⟩,⟨Z1341,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1341,Z1341⟩,⟨Z2061,Z5855,Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R Z6980 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4463,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1566,(R (R Z5188 u20 20) u84 84),Z1566,Z1566⟩,⟨(R Z2426 u48 48),Z6422,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3424,(R (R Z7135 u28 28) u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,(R Z7502 u28 28),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R (R Z4829 u76 76) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,(R Z5413 u90 90),Z1765,Z1765⟩,⟨Z2706,(R Z6746 u52 52),Z2706,Z2706⟩⟩,⟨⟨Z247,(R (R (R Z3977 u20 20) u76 76) u84 84),(R Z7734 u28 28),Z247⟩,⟨(R u7 Z1137 7),(R (R Z4968 u14 14) u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1903,Z5652,Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6879 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4186 u20 20) u84 84),(R Z7846 u52 52),(R u1 Z404 1)⟩,⟨Z1385,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1385,Z1385⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6018,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3255,Z7016,Z3255,Z3255⟩⟩,⟨⟨Z705,(R (R Z4594 u48 48) u107 107),Z705,Z705⟩,⟨Z1591,Z5231,Z1591,Z1591⟩,⟨(R u80 Z2498 80),Z6514,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3501,Z7166,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨Z1044,(R Z4893 u76 76),Z1044,Z1044⟩,⟨(R Z1815 u107 107),(R Z5475 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2755,Z6802,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z304 7),(R Z4027 u76 76),(R (R Z7757 u28 28) u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5000 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1972 u110 110),Z5700,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4252,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1458,(R (R (R Z5127 u20 20) u38 38) u84 84),Z1458,Z1458⟩,⟨Z2212,(R Z6130 u28 28),Z2212,Z2212⟩,⟨Z3319,Z7044,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),(R Z4671 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1633,(R Z5283 u107 107),Z1633,Z1633⟩,⟨(R u121 Z2551 121),Z6602,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3546,(R Z7225 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7616 u52 52),Z88⟩,⟨Z1076,(R (R (R Z4920 u14 14) u20 20) u84 84),Z1076,Z1076⟩,⟨Z1846,(R Z5514 u48 48),Z1846,Z1846⟩,⟨(R Z2821 u120 120),Z6835,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4086 u14 14) u107 107),Z7787,(R u71 Z325 71)⟩,⟨Z1235,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1235,Z1235⟩,⟨(R u71 Z2010 71),(R (R Z5798 u48 48) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6925,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4363,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1498 u125 125),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6354,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3355,Z7102,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5321 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,Z6686,Z2610,Z2610⟩,⟨Z3596,Z7261,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z7338,(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R Z4783 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R (R Z5371 u38 38) u90 90),Z1741,Z1741⟩,⟨Z2656,Z6731,Z2656,Z2656⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3883,Z7698,(R (R Z191 u76 76) u84 84)⟩,⟨Z1118,(R (R Z4947 u14 14) u90 90),Z1118,Z1118⟩,⟨Z1867,(R Z5603 u38 38),Z1867,Z1867⟩,⟨(R Z2874 u120 120),Z6862,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7821 u52 52),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1364 u28 28),(R (R Z5089 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2074,Z5954,Z2074,Z2074⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6988,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u109 Z638 109),Z4490,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1574,(R Z5194 u90 90),Z1574,Z1574⟩,⟨(R u109 Z2431 109),Z6438,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3430,Z7147,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z7515,(R u65 Z29 65)⟩,⟨Z943,(R (R Z4840 u76 76) u107 107),Z943,Z943⟩,⟨Z1779,Z5425,Z1779,Z1779⟩,⟨(R Z2716 u84 84),Z6756,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z287,(R Z3983 u76 76),(R (R Z7739 u28 28) u52 52),Z287⟩,⟨(R u7 Z1145 7),(R Z4978 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u109 Z1914 109),(R Z5658 u38 38),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 Z2953 121),Z6885,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R (R Z5111 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u42 Z2151 42),Z6046,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3259 u125 125),(R Z7020 u52 52),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4607 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,Z5243,Z1597,Z1597⟩,⟨Z2507,(R Z6538 u28 28),Z2507,Z2507⟩,⟨Z3517,(R Z7170 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R Z7590 u28 28),(R u1 Z45 1)⟩,⟨Z1053,(R (R (R (R Z4905 u14 14) u20 20) u84 84) u90 90),Z1053,Z1053⟩,⟨Z1819,(R Z5490 u48 48),Z1819,Z1819⟩,⟨Z2764,Z6814,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z310 7),(R Z4042 u76 76),(R Z7762 u28 28),(R u7 Z310 7)⟩,⟨(R u56 Z1191 56),(R (R Z5010 u14 14) u38 38),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1977,(R (R (R Z5718 u38 38) u48 48) u107 107),Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6904,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4263 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5134 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u42 Z2245 42),Z6154,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3323,Z7049,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z798 80),Z4715,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1640 80),(R Z5296 u48 48),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6622 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3564,Z7241,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R Z7633 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z4924 u14 14),Z1088,Z1088⟩,⟨Z1850,(R Z5540 u38 38),Z1850,Z1850⟩,⟨(R u56 Z2828 56),(R Z6841 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4108 u14 14),Z7799,(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5069 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),(R Z5810 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,Z6955,Z3106,Z3106⟩⟩,⟨⟨(R Z545 u107 107),(R Z4379 u38 38),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1536 126),(R (R (R Z5172 u20 20) u48 48) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u109 Z2334 109),Z6370,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3373,(R Z7118 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1689 65),(R (R Z5329 u38 38) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R Z6702 u52 52),Z2629,Z2629⟩,⟨Z3613,Z7268,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R Z7358 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4804 u76 76) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1754,(R (R Z5388 u90 90) u107 107),Z1754,Z1754⟩,⟨Z2661,(R Z6738 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3903 u20 20) u84 84),(R Z7710 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R Z4952 u14 14),Z1124,Z1124⟩,⟨Z1871,(R Z5623 u107 107),Z1871,Z1871⟩,⟨(R u56 Z2888 56),Z6866,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4167 u20 20) u84 84),Z7827,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1372,(R (R Z5096 u20 20) u84 84),Z1372,Z1372⟩,⟨(R Z2080 u120 120),Z5986,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z679 80),Z4510,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1580,(R Z5203 u90 90),Z1580,Z1580⟩,⟨(R u109 Z2443 109),(R Z6454 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3445,Z7154,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R Z7523 u28 28),(R u65 Z33 65)⟩,⟨Z961,(R (R (R Z4852 u38 38) u48 48) u76 76),Z961,Z961⟩,⟨Z1790,(R Z5445 u107 107),Z1790,Z1790⟩,⟨Z2735,Z6761,Z2735,Z2735⟩⟩,⟨⟨Z291,(R Z3998 u76 76),(R Z7744 u28 28),Z291⟩,⟨(R u71 Z1158 71),(R Z4986 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,(R Z5676 u107 107),Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4211 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,(R (R (R Z5116 u20 20) u38 38) u84 84),Z1427,Z1427⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨(R u126 Z3291 126),Z7024,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4618 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1602,(R Z5249 u107 107),Z1602,Z1602⟩,⟨(R u121 Z2535 121),(R Z6554 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z7203,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R Z7594 u28 28),(R u65 Z65 65)⟩,⟨Z1060,(R (R (R Z4909 u14 14) u20 20) u84 84),Z1060,Z1060⟩,⟨Z1825,Z5495,Z1825,Z1825⟩,⟨(R Z2770 u125 125),Z6821,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4052 u14 14) u20 20) u84 84),(R (R Z7766 u28 28) u52 52),(R u7 Z316 7)⟩,⟨Z1210,(R Z5052 u14 14),Z1210,Z1210⟩,⟨(R u7 Z1987 7),(R (R Z5737 u38 38) u48 48),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z6910,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z500,(R Z4306 u90 90),Z500,Z500⟩,⟨Z1476,(R (R (R (R Z5141 u20 20) u38 38) u48 48) u84 84),Z1476,Z1476⟩,⟨Z2252,Z6178,Z2252,Z2252⟩,⟨Z3328,Z7083,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4734 u14 14) u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u80 Z1644 80),Z5308,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2589,Z6642,Z2589,Z2589⟩,⟨Z3570,(R Z7248 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R (R Z7650 u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z4932 u14 14),Z1103,Z1103⟩,⟨Z1855,(R Z5568 u48 48),Z1855,Z1855⟩,⟨Z2836,(R Z6845 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7804,(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),(R Z5841 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3117,Z6965,Z3117,Z3117⟩⟩,⟨⟨Z561,Z4407,Z561,Z561⟩,⟨(R Z1547 u90 90),(R (R (R Z5177 u20 20) u48 48) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6386,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3380,(R Z7126 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5340 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z6717,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3617,(R Z7276 u52 52),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7379,(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4817 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1761,(R (R Z5399 u48 48) u90 90),Z1761,Z1761⟩,⟨Z2665,Z6742,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3939 u107 107),Z7717,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z4959 u14 14) u48 48),Z1128,Z1128⟩,⟨Z1898,(R Z5636 u48 48),Z1898,Z1898⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6874,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4175 u20 20) u84 84),(R Z7832 u52 52),(R u1 Z392 1)⟩,⟨Z1377,(R (R Z5101 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6002,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3245,Z7002,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z689 80),(R Z4531 u38 38),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1586,(R Z5211 u38 38),Z1586,Z1586⟩,⟨(R u80 Z2487 80),(R Z6494 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3491,Z7159,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R (R Z7529 u28 28) u52 52),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R (R Z4874 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1797,(R (R Z5457 u38 38) u48 48),Z1797,Z1797⟩,⟨(R (R Z2743 u54 54) u61 61),Z6794,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R (R Z4007 u38 38) u76 76),(R Z7750 u28 28),Z295⟩,⟨(R u71 Z1167 71),(R (R Z4993 u14 14) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,(R Z5689 u48 48),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6894,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u42 Z455 42),Z4239,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5122 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2202,Z6102,Z2202,Z2202⟩,⟨(R u126 Z3303 126),(R Z7034 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4652 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R Z5264 u38 38),Z1606,Z1606⟩,⟨(R u121 Z2544 121),Z6570,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3530,Z7211,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,Z7607,(R u65 Z69 65)⟩,⟨Z1072,(R (R (R Z4915 u14 14) u20 20) u84 84),Z1072,Z1072⟩,⟨Z1833,Z5504,Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R Z6829 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4064 u14 14),(R Z7774 u52 52),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5059 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1995 7),(R Z5749 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),Z6916,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z517,(R Z4334 u107 107),Z517,Z517⟩,⟨Z1490,(R (R (R Z5146 u20 20) u38 38) u84 84),Z1490,Z1490⟩,⟨Z2262,Z6214,Z2262,Z2262⟩,⟨Z3341,(R Z7093 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4746 u14 14) u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u80 Z1651 80),(R Z5315 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2602,(R Z6666 u52 52),Z2602,Z2602⟩,⟨Z3589,(R Z7253 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,Z7678,(R Z162 u20 20)⟩,⟨Z1108,(R (R Z4937 u14 14) u90 90),Z1108,Z1108⟩,⟨Z1859,Z5582,Z1859,Z1859⟩,⟨Z2863,Z6849,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4135 u20 20) u84 84),(R Z7810 u52 52),(R u7 Z338 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2049 56),(R Z5846 u48 48),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3121,Z6975,Z3121,Z3121⟩⟩,⟨⟨(R Z620 u14 14),(R Z4427 u38 38),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1557,(R (R Z5182 u20 20) u84 84),Z1557,Z1557⟩,⟨Z2401,Z6402,Z2401,Z2401⟩,⟨Z3386,(R Z7131 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z5346 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z6721 u28 28),Z2644,Z2644⟩,⟨Z3635,(R Z7285 u52 52),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39245 ok39245)
