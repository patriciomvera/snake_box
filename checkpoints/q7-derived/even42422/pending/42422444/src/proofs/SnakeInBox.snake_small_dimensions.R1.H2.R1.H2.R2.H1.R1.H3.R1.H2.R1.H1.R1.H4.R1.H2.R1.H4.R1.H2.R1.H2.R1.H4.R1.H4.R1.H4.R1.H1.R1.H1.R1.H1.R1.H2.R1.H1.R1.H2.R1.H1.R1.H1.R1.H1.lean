import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38778 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 8781415865796572561416) (lf 90117)) (node (lf 88253503491431971867082756) (lf 119856968712216) (lf 8560081977201117233194) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 8265060181606887161914) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 16845635606) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 110511187435657) (lf 83572212072472) (lf 8560027917512914272268) (lf 110511187435657)) (node (lf 130304007577771) (lf 1008926169741606940) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 981894677043822664) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 1103496268921569316) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 14228217908) (lf 12349341718) (lf 10805715085)) (node (lf 1387172460461703204) (lf 14630469672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248486395928) (lf 16644735096) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 14093884496544902529086) (lf 138001998348358) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897410068490) (lf 1026940568519524363) (lf 127555698163816) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 1144008871808679980) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457315920) (lf 138001058430984) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 7010393326728413020168) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597573) (lf 3408225) (lf 7674737322161552801800) (lf 1597573)) (node (lf 11745419427) (lf 125351036780572) (lf 1071965575314260038) (lf 11745419427)) (node (lf 1044949476249747592) (lf 119859250413626) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093924) (lf 137999447965722) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217805837) (lf 14227308555) (lf 909828289194442764) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 1144050653250650140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 981901280690257996) (lf 53331750412361) (lf 53331750412361)) (node (lf 958517) (lf 1103490771497566246) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 981886979388424203) (lf 1044931877552914454) (lf 10403094675)) (node (lf 1531963) (lf 116559775694892) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 139652607492186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 1130525565012131902) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 1117018061242564708) (lf 130852622024792) (lf 4228112411)) (node (lf 1597507) (lf 116561654906932) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 666609718516678668) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 738665108095549448) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 7010429357724455305228) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 119852807651356) (lf 936857580050448454) (lf 10920940892388331913224)) (node (lf 927853687049044106) (lf 109964048269376) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 134701181567012) (lf 7315742765) (lf 7315742765))) (node (node (lf 253963) (lf 105562176487464) (lf 936836693356052500) (lf 253963)) (node (lf 11745452199) (lf 136347495333928) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 9371954907919625748556) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 1103490771766001706) (lf 2056315) (lf 2056315))) (node (node (lf 116558434312338) (lf 12885426187) (lf 1071944682580066330) (lf 116558434312338)) (node (lf 9224227823600260169882) (lf 900814490588217388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 136354743648356) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 134703462678598) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454609) (lf 1008889885857382424) (lf 792723700276658212) (lf 123708011454609)) (node (lf 11953832472922519257092) (lf 1736756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229092) (lf 1130507969470382092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 792721504474628104) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3539321) (lf 720660612170072076) (lf 188423)) (node (lf 1417261) (lf 13422362652) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1116998268758081600) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503584176538181550126) (lf 138003608764510) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 837764092583575559) (lf 101165002588180) (lf 1695883)) (node (lf 106114751766673) (lf 1117002666804314152) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364884) (lf 1144034166347645018) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105581) (lf 138000521003056) (lf 2105581) (lf 2105581))) (node (node (lf 101715094446217) (lf 119860995612762) (lf 1044919782925336602) (lf 101715094446217)) (node (lf 140200686117051) (lf 8412697176895033917484) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101321423) (lf 138003608412254) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 1130534362313244752) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 954868684319883288) (lf 909828290939273254) (lf 12013838499)) (node (lf 15503777987) (lf 15435874356) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777123) (lf 1103478675661520916) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 6272640657369000624136) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3178841) (lf 792708307113869320) (lf 548871)) (node (lf 125905692565637) (lf 126454038577176) (lf 8560226092389193351210) (lf 125905692565637)) (node (lf 57730333810761) (lf 9150503897146556252218) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500754985) (lf 134701985955862) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900803497552822404) (lf 116558434197528) (lf 7305658327697637818380) (lf 900803497552822404)) (node (lf 103915728511141) (lf 1117012562409111580) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 1008916274808094792) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 1103509463061299236) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 126453166161972) (lf 10738139158) (lf 11879456905)) (node (lf 12416606375) (lf 1117015860944044072) (lf 12416606375) (lf 12416606375)) (node (lf 51133398212635) (lf 123159932829786) (lf 51133398212635) (lf 51133398212635)) (node (lf 140203773386943) (lf 16443179096) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 981871590588432522) (lf 14630838362) (lf 999903581619077182) (lf 981871590588432522)) (node (lf 106115691323553) (lf 116560715268148) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 137997836648456) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 7674476113383164837896) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3539297) (lf 7674755336560062316552) (lf 1597575)) (node (lf 26940786663461) (lf 918828887084204060) (lf 127555697705048) (lf 26940786663461)) (node (lf 50032947060803) (lf 1026922976736215098) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084363) (lf 1130496975293464602) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552868493) (lf 229387) (lf 87970862514196) (lf 112711552868493)) (node (lf 4228259887) (lf 981879282806915112) (lf 4228259887) (lf 4228259887)) (node (lf 12396576851988690042896) (lf 116561923620940) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 1130517866820010022) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 1026922978950807610) (lf 12348751894) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 1116987273641361452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029609626) (lf 9150612004428334268512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 134703462531140) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 1117019160754192486) (lf 828753601907441700) (lf 6375858207)) (node (lf 5570617411) (lf 116561923375156) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 1130488178260787212) (lf 15369789603) (lf 15369789603)) (node (lf 3506477) (lf 101164196741128) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7674512144379207122956) (lf 2483200005)) (node (lf 58827831861283) (lf 426012) (lf 8781587038866296668234) (lf 58827831861283)) (node (lf 1679437) (lf 1026937276158738496) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 96767761621040) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 385031) (lf 123154362794024) (lf 1071944682177413140) (lf 385031)) (node (lf 16040452263) (lf 1008908577555300392) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 126457528238156) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 1130517867088445482) (lf 1007675) (lf 1007675))) (node (node (lf 10256524826167014998022) (lf 13422911560) (lf 828753601236353050) (lf 10256524826167014998022)) (node (lf 105565801365676) (lf 8043699245025388494892) (lf 105565801365676) (lf 105565801365676)) (node (lf 1008927827197329612) (lf 139653412798566) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293453) (lf 1103509465343000646) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453079184) (lf 10200875032) (lf 1044925280483475492) (lf 1008911880453079184)) (node (lf 11953940561512800755716) (lf 1035947767908483124) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 1130517865075179532) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 936836692550746120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3391869) (lf 7453178237092054122508) (lf 1368199)) (node (lf 24741897609229) (lf 1026932871938015260) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 8412634141893413404744) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654017630382) (lf 1130494776941264932) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1433759) (lf 1035922481624170540) (lf 936830091722784788) (lf 1433759)) (node (lf 864788446912544912) (lf 13690830888) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005383) (lf 15034122336) (lf 14967005383) (lf 14967005383)) (node (lf 2007261) (lf 1103496269726875696) (lf 2007261) (lf 2007261))) (node (node (lf 101165808427156) (lf 125358553464843) (lf 90170691616804) (lf 101165808427156)) (node (lf 140200686117023) (lf 9371927868729675431980) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862815) (lf 1103463281693196296) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326231) (lf 138004682096728) (lf 3326231) (lf 3326231))) (node (node (lf 15235080355) (lf 109961363914776) (lf 1044936279760633894) (lf 15235080355)) (node (lf 44535120453701) (lf 16643981364) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 134700107071508) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 747672309497905160) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 101164197281800) (lf 286739)) (node (lf 125355399856260) (lf 136349643374616) (lf 1071957878195994672) (lf 125355399856260)) (node (lf 128107132035271) (lf 1026937275756085306) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139051561) (lf 138001997414422) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 221195) (lf 10201653272) (lf 765688908372852748) (lf 221195)) (node (lf 130304007577741) (lf 1117015860944044060) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 9150611991234194735176) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 1130500274633703462) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 136348770959412) (lf 792723697592205334) (lf 14027202705)) (node (lf 12349489318) (lf 126450951569448) (lf 12349489318) (lf 12349489318)) (node (lf 104576584825608357357961290) (lf 125358956118106) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555359906676926) (lf 138004682702958) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15944730714125) (lf 1026943867054456843) (lf 130852622024772) (lf 15944730714125)) (node (lf 141300197695665) (lf 1116994970222805044) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 1103496267042521096) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375401) (lf 6124985639985762959368) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1335443) (lf 3359079) (lf 666609712141336588) (lf 1335443)) (node (lf 57727649128487) (lf 1026915279751708700) (lf 936857579513495620) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 9371981919621785370682) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 137999044608026) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046280383705464964) (lf 94560953106439) (lf 720660612706942996) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 94565113888808) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 8265123241897275113548) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543863466164312) (lf 1103509463195516966) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 29139004497941) (lf 12482723851) (lf 114354578554902) (lf 29139004497941)) (node (lf 105015911276715) (lf 102266124582956) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 15033253984) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 16442392644) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 868363) (lf 765702101170208804) (lf 12819095707)) (node (lf 14161600707) (lf 112157300195380) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1130493675819008012) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1044909887320145928) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 8781316788803793485836) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 116560715268124) (lf 8781695128555888640080) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1117009268706312256) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 138001461280830) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 126450682626059) (lf 6494001592850987663380) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1116994970222805032) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 136353133035596) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 1130531061228175402) (lf 1007725) (lf 1007725))) (node (node (lf 1252017190627065862) (lf 981896878281670732) (lf 828755800259641370) (lf 1252017190627065862)) (node (lf 69823350956091) (lf 9371864818334892130348) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 1144050653250650218) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 138002265997386) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 774702705905336344) (lf 8781415882289246978086) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1144034160575987764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365607) (lf 1130534357749841932) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 6125057697579801018376) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 855771899526365196) (lf 40134926082057)) (node (lf 59926672416781) (lf 1144026463994478620) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472298815628) (lf 1008922878186094664) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1144045712428351662) (lf 792723702625468452) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 936830092259754004) (lf 1187857)) (node (lf 3959857203) (lf 125358553464872) (lf 3959857203) (lf 3959857203)) (node (lf 1818822) (lf 125358553514084) (lf 1818822) (lf 1818822)) (node (lf 1810621) (lf 1130525564072607792) (lf 1810621) (lf 1810621))) (node (node (lf 50029725442067) (lf 1736711) (lf 891806195445710890) (lf 50029725442067)) (node (lf 140200551866543) (lf 9150593961442522431532) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587343) (lf 137999447818248) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 1130534363923857512) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 1008922874964869144) (lf 8781541983078813581350) (lf 1351717)) (node (lf 48933703852103) (lf 105565599039546) (lf 48933703852103) (lf 48933703852103)) (node (lf 127008828350631) (lf 1130517865612050452) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 8560036922513145774088) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 909801896486141960) (lf 1106053)) (node (lf 10846892702916925472774) (lf 102258474024988) (lf 114361557975108) (lf 10846892702916925472774)) (node (lf 127557309112518) (lf 1144030866067931194) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835916005) (lf 138003608223766) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269899) (lf 3489890315) (lf 7453277316283856453644) (lf 1269899)) (node (lf 8707709976289488486564) (lf 15435874332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 13422641224) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 138001058676774) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 918836587893719098) (lf 909820588183601174) (lf 1812111379)) (node (lf 16711688377) (lf 16643981352) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825607806998102042) (lf 14630600794) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018081) (lf 1130514569895690302) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164980977407000588) (lf 1035953267949748324) (lf 1044949473497514064) (lf 10478164980977407000588)) (node (lf 9445602264933595545760) (lf 1026926274868150324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564843680) (lf 1103509461182251016) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195179) (lf 7305577260705321746440) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3359083) (lf 6124985642184786214924) (lf 1089541)) (node (lf 57727112224777) (lf 1144008871808172060) (lf 1044949469739221060) (lf 57727112224777)) (node (lf 113813212455107) (lf 136351925076026) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176132714901618730) (lf 137999044771866) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 139271) (lf 9060122664) (lf 101165808386068) (lf 139271)) (node (lf 11879702699) (lf 105557411659816) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 8412724216084984234060) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200461544) (lf 138001058709546) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 117108257235091) (lf 1144016569262653498) (lf 1044957166320730134) (lf 117108257235091)) (node (lf 9224227824150620029098) (lf 105564659515436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321693) (lf 126459138850916) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 134706147213380) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910169) (lf 16644137080) (lf 828759099465662500) (lf 106113677910169)) (node (lf 1017928978064261315) (lf 123159530176564) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108474425509) (lf 1130496974353940492) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424565) (lf 7305604282303086018568) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 909804095509020684) (lf 11074183301)) (node (lf 783720904639398026) (lf 12482723868) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162573) (lf 9150593972437638709312) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 138002266587210) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 327691) (lf 765693306419363860) (lf 1433745)) (node (lf 11215908654132681342992) (lf 12885426216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728659) (lf 1035947775290556506) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 138001058758704) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346057) (lf 13691314252) (lf 7674611231267590848538) (lf 48929945346057)) (node (lf 11732696719620923834398) (lf 116559776137260) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12913288357932668928030) (lf 138000521404464) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178773) (lf 1130534361910591562) (lf 3178773) (lf 3178773))) (node (node (lf 3422904355) (lf 83569997676568) (lf 8560081975002093977638) (lf 3422904355)) (node (lf 13490512067) (lf 1035953265466703924) (lf 13490512067) (lf 13490512067)) (node (lf 65427854647335) (lf 1103472078591655956) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408193) (lf 7010501413119470108680) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 6493992581253686394892) (lf 79791760605869319544422404)) (node (lf 11068532857727317475340) (lf 14227947548) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 1117009269243183176) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 134701180813348) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 105557411659787) (lf 909811792090447894) (lf 3288473609)) (node (lf 1466531) (lf 136353669906472) (lf 1466531) (lf 1466531)) (node (lf 66526963769369) (lf 15436775526) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826975227967) (lf 1130534360165761072) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50031738707987) (lf 136353670029432) (lf 96767761383472) (lf 50031738707987)) (node (lf 9371810785588751483038) (lf 9371972904725949218860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690018385) (lf 1130496974085505032) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 6051162634893771505672) (lf 3490077) (lf 3490077))) (node (node (lf 55528357437477) (lf 14228324376) (lf 8560289140584953397286) (lf 55528357437477)) (node (lf 48933166964745) (lf 8043681238323460374586) (lf 48933166964745) (lf 48933166964745)) (node (lf 1044962122311188646) (lf 1130531059751780372) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3162443) (lf 7305676339897124077576) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 828759097586614280) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1008889886529028120) (lf 1044936280029069354) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 8486421110491804434490) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498697) (lf 134701180551190) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 684626317392527492) (lf 83571943735320) (lf 6494001588452941152268) (lf 684626317392527492)) (node (lf 103915460059301) (lf 1026940568519524380) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 119860189937736) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1130517866685792292) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 119852807651339) (lf 10737975318) (lf 11879456909)) (node (lf 1387172460461703188) (lf 1144034160575987752) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900407449987383320) (lf 17047388286) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902398014) (lf 138002266783818) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073901723) (lf 1035947770123173978) (lf 891817190561988670) (lf 120409073901723)) (node (lf 106115691421881) (lf 136350985551916) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401323098192) (lf 1103486371437723656) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309861) (lf 630578719186059272) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138823) (lf 3440993) (lf 891787498916200456) (lf 1138823)) (node (lf 15503515811) (lf 327708) (lf 936859785516154954) (lf 15503515811)) (node (lf 127557309112456) (lf 9371927876426256826426) (lf 127557309112456) (lf 127557309112456)) (node (lf 128108541542600) (lf 1130493676758532122) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 80999653353768227677749252) (lf 14228217884) (lf 936849886958714892) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 837764092583575592) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1008922878454530124) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 1130512369261789222) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 981886982677020730) (lf 12348588054) (lf 12013707411)) (node (lf 34638576115739) (lf 1008900880973856812) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 9372063002007264231514) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 1103509464806129726) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 1144039659006836836) (lf 1044957170078908510) (lf 6375596059)) (node (lf 4765294659) (lf 1026930672914726964) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1103463281961631756) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 747672307484508168) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 666609715228344332) (lf 1409392645)) (node (lf 1400875) (lf 123151745187868) (lf 8560226107782356140102) (lf 1400875)) (node (lf 981897982156300426) (lf 954875284074102848) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 137999716450340) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 105562444922920) (lf 87970863054868) (lf 385035)) (node (lf 12819226795) (lf 864793387331960872) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 125358016593996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 1130512369530224682) (lf 1040507) (lf 1040507))) (node (node (lf 954846693886673028) (lf 12886040640) (lf 6493992588950267789338) (lf 954846693886673028)) (node (lf 12953559227) (lf 109962706092076) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 139653278580836) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 138001997561926) (lf 3178765) (lf 3178765))) (node (node (lf 864779649745617040) (lf 10200776728) (lf 8560081973902582349860) (lf 864779649745617040)) (node (lf 97926681079912863791333380) (lf 136353669906484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867797004452) (lf 1130512367516958732) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391803) (lf 101165808287752) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3187075) (lf 6051225687487578062860) (lf 319495)) (node (lf 26941055131685) (lf 116561923375132) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 136352327729216) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452495) (lf 134705744969832) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302663) (lf 900814492802809900) (lf 1044936278552674324) (lf 1302663)) (node (lf 864788446912544912) (lf 116561923375144) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134154714497172) (lf 1026943874570682464) (lf 134154714497172) (lf 134154714497172)) (node (lf 2105565) (lf 1103490772168654896) (lf 2105565) (lf 2105565))) (node (node (lf 101715631349897) (lf 119860995244043) (lf 747687708834709540) (lf 101715631349897)) (node (lf 12953575583) (lf 8486484153190006341676) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 138004682154094) (lf 17114603743) (lf 17114603743)) (node (lf 3227927) (lf 122054045843544) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 864774698452910104) (lf 936849888703545382) (lf 15235063971)) (node (lf 15503843527) (lf 1144040757645852724) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643271) (lf 134702523645972) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178821) (lf 6494001586253917896712) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 8560081958509419560968) (lf 155659)) (node (lf 94569074278532) (lf 9371981900930087698456) (lf 1044928579018358826) (lf 94569074278532)) (node (lf 48933703852041) (lf 9371864826031473524794) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273269289) (lf 138000520839190) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 900803498022609030) (lf 116558433288203) (lf 8560036924712169029644) (lf 900803498022609030)) (node (lf 97318390243469) (lf 1144034160575987740) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 123158724870216) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 1130534359360454692) (lf 2007251) (lf 2007251))) (node (node (lf 14026940553) (lf 425991) (lf 122056528871446) (lf 14026940553)) (node (lf 12819308711) (lf 1035953265466703912) (lf 12819308711) (lf 12819308711)) (node (lf 52232909905947) (lf 9150593986731289870426) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061709118554334) (lf 138003608961118) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 981886983952621706) (lf 14630469643) (lf 108862389141572) (lf 981886983952621706)) (node (lf 106115557171377) (lf 981886979388424244) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025113761) (lf 1103490769484300296) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260711) (lf 8559919828922833928200) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3391845) (lf 936823495189987336) (lf 1204363)) (node (lf 22542605918217) (lf 116559775629340) (lf 1044957171689521246) (lf 22542605918217)) (node (lf 58829979623499) (lf 125356808634426) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 1130500273828397082) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112711552835717) (lf 1138716) (lf 747678904554274836) (lf 112711552835717)) (node (lf 7449485359) (lf 1008900880973791272) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 14228750412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 134701315194918) (lf 8121147495) (lf 8121147495))) (node (node (lf 945853788618653843) (lf 1035930178205564986) (lf 127555697704982) (lf 945853788618653843)) (node (lf 11585104751532957909018) (lf 7527109346167288709164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224362949183415074970) (lf 9371972933313251541088) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 138001997414468) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 1144040757645852683) (lf 747687704002871332) (lf 10805829787)) (node (lf 5570650179) (lf 981896874993221684) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 134700912967692) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 74771354271752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 666609716570521612) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 136347495333916) (lf 1044946171204403274) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1035944475413495872) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 134701986873392) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 125351036780555) (lf 6125057704176870785044) (lf 385055)) (node (lf 16040583343) (lf 1035930175722176552) (lf 16040583343) (lf 16040583343)) (node (lf 6107586579) (lf 13691076684) (lf 6107586579) (lf 6107586579)) (node (lf 2089211) (lf 138000118513706) (lf 2089211) (lf 2089211))) (node (node (lf 10256524826167014998022) (lf 1117002668079775816) (lf 7305658335394219212826) (lf 10256524826167014998022)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9372063008604333998182) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 1103512763877933126) (lf 3326221) (lf 3326221))) (node (node (lf 8265006124671624741008) (lf 7084324427007554584600) (lf 828755801064947750) (lf 8265006124671624741008)) (node (lf 1630279) (lf 119853881704500) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 1130525561656688652) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 87970057748488) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3416479) (lf 765699906978791436) (lf 1630343)) (node (lf 59926403964965) (lf 112157300195356) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697804) (lf 918844282260521032) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407076245678) (lf 1103475378200330276) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 94567328989228) (lf 81369766592532) (lf 1695903)) (node (lf 105564995960976) (lf 1117004865827602472) (lf 105564995960976) (lf 105564995960976)) (node (lf 14899888326) (lf 1117015867118256224) (lf 14899888326) (lf 14899888326)) (node (lf 2007229) (lf 1130517867491098672) (lf 2007229) (lf 2007229))) (node (node (lf 101165338624136) (lf 125358553784420) (lf 101166211137574) (lf 101165338624136)) (node (lf 12819325103) (lf 8412724198492798189612) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 134699301388296) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 1103509466953613406) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 8265060162915189489688) (lf 1071957877524906022) (lf 12013887651)) (node (lf 48933166964805) (lf 17046683700) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 1130512368053829652) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 7453232278088559411208) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 1044936277747367944) (lf 548883)) (node (lf 1026915284114751620) (lf 139648178307096) (lf 1044931877553242160) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 116560715661370) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 138002265882646) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 352267) (lf 10200743947) (lf 8560054939110678544396) (lf 352267)) (node (lf 103915460010125) (lf 1144037459110920220) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 9371972920119112007752) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 101166210785318) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252833928) (lf 139646432870411) (lf 101166210138134) (lf 7674638256168252833928)) (node (lf 12752191654) (lf 15435874344) (lf 12752191654) (lf 12752191654)) (node (lf 104576584825608357357961242) (lf 1035947768177016922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249067257) (lf 138001460527166) (lf 17249067257) (lf 17249067257))) (node (node (lf 1279038238836817932) (lf 1026943869671735392) (lf 936857584882286662) (lf 1279038238836817932)) (node (lf 141300197695649) (lf 1144016568389681204) (lf 141300197695649) (lf 141300197695649)) (node (lf 1013431976714698912) (lf 1130517864806744072) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408169) (lf 6493920521460625080328) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3457383) (lf 5682263784414951669772) (lf 1597587)) (node (lf 57727112241161) (lf 1035922479140667420) (lf 108857557303364) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 12483117114) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 1130512368456482842) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 918828891648401546) (lf 94567060045864) (lf 8559982885914686996500) (lf 918828891648401546)) (node (lf 4228243495) (lf 11543085096) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 8412697194487219961932) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 1130534359494672422) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465157) (lf 12483387450) (lf 5906137110) (lf 29139004465157)) (node (lf 105015911276699) (lf 9150422824656682041388) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 1117015860944126048) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 16845045828) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 1138794) (lf 7305676355290286866468) (lf 14966579355)) (node (lf 15235342531) (lf 13690830900) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1103473177566429196) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326257) (lf 720660611901636616) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 87970325643276) (lf 11074084997)) (node (lf 102816082665643) (lf 981886979388424220) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 1144030866470584384) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 16845635652) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 126453166161960) (lf 828753600833699860) (lf 1187979)) (node (lf 35737416572945) (lf 1144016568389681192) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 139651667968076) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 1130534359763107882) (lf 893021) (lf 893021))) (node (node (lf 1253401) (lf 1008918476045942860) (lf 765696603612069914) (lf 1253401)) (node (lf 69823350956063) (lf 981901278542774316) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 139654620758136) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 1130525565817438282) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 94568200896536) (lf 828759099599880230) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 1026943867054456884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 65428391780423) (lf 1130488178797658132) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309887) (lf 6272631650169745866760) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 87970326020108) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 119860995244060) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1026937276695609416) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 1130500274499485732) (lf 958563) (lf 958563))) (node (node (lf 1140957193) (lf 1144008872681259052) (lf 8781587009179482718228) (lf 1140957193)) (node (lf 3557187619) (lf 126458065109032) (lf 3557187619) (lf 3557187619)) (node (lf 14899888326) (lf 15302557796) (lf 14899888326) (lf 14899888326)) (node (lf 9445858999802391134396) (lf 1103509463866605616) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 50031738724379) (lf 1736839) (lf 96767761219632) (lf 50031738724379)) (node (lf 140200551866527) (lf 9371954890327439704108) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587295) (lf 1103472077786349576) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 5460866824533992112136) (lf 3391773) (lf 3391773))) (node (node (lf 29139809902627) (lf 1026937273474383896) (lf 8560199068592405823526) (lf 29139809902627)) (node (lf 57729796874311) (lf 9150449853951027707962) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 134700107235348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 8781397851398063046664) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3293535) (lf 936823494653018120) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 112155286634524) (lf 127555697705028) (lf 88859811084653856798556166)) (node (lf 114362699792520) (lf 8265123232001670463546) (lf 114362699792520) (lf 114362699792520)) (node (lf 128108608659657) (lf 134705744510998) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1400971) (lf 102258473926667) (lf 792710506137124876) (lf 1400971)) (node (lf 8707655931444491223180) (lf 868380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 1144024264971468872) (lf 16040845519) (lf 16040845519)) (node (lf 1126034062429536434) (lf 1130507971215212582) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1812127763) (lf 116560715898938) (lf 936842186350477334) (lf 1812127763)) (node (lf 16711622809) (lf 17046683688) (lf 16711622809) (lf 16711622809)) (node (lf 122610379350171) (lf 1117012562409242714) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018049) (lf 1130517868430622782) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279072873654419468) (lf 15301927012) (lf 1071971071261786192) (lf 1279072873654419468)) (node (lf 9445602264933595480224) (lf 1035933474257109044) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214430625952) (lf 1130531058946473992) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244331) (lf 666607517547266056) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3391851) (lf 6272559594774731063308) (lf 872488965)) (node (lf 57727649128457) (lf 102258474123292) (lf 1071971067906097220) (lf 57727649128457)) (node (lf 120410416455883) (lf 139650460008506) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1130525562596212762) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 9328558120) (lf 855771900063236116) (lf 253969)) (node (lf 11879702695) (lf 14227505192) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 1008918473831350348) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200461496) (lf 1130507971483648042) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 117108257235077) (lf 981890277923356683) (lf 765699907918315546) (lf 117108257235077)) (node (lf 9224227824150620029082) (lf 9150449846254446313516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241755165) (lf 9371981942711529554020) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 138004682096708) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954585) (lf 17046683659) (lf 7010555471708161441828) (lf 123705863954585)) (node (lf 42336097181763) (lf 125358553464884) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307497681061) (lf 1103478675124649996) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473717) (lf 8559982879317617229832) (lf 3473717) (lf 3473717)))) (node (node (node (lf 738671712145571973) (lf 3449251) (lf 936825693675896844) (lf 738671712145571973)) (node (lf 837765199746654346) (lf 116561117970460) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59928551661581) (lf 125357211287616) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182190) (lf 138002669240400) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1695889) (lf 1138728) (lf 828759098391920660) (lf 1695889)) (node (lf 11215908654132681310224) (lf 1116998268757737512) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 119860995375194) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 1103486374122078256) (lf 2056413) (lf 2056413))) (node (node (lf 48929945329673) (lf 13690830859) (lf 7453277323980437848090) (lf 48929945329673)) (node (lf 11732696719070832476190) (lf 14228488236) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913288357382577569822) (lf 138001460928574) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195157) (lf 134704133767248) (lf 3195157) (lf 3195157))) (node (node (lf 6644129827) (lf 10200973336) (lf 855785095410728998) (lf 6644129827)) (node (lf 13893181639) (lf 15301640244) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118798918) (lf 1103473178103300116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 7305649318299359805448) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014209030) (lf 3441023) (lf 828752500785184780) (lf 79791760605869320014209030)) (node (lf 11068532859376786243596) (lf 1736732) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 1144030867007455304) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1103490771363348516) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 105562444922932) (lf 90170691190806) (lf 5435957257)) (node (lf 1466515) (lf 139652204838952) (lf 1466515) (lf 1466515)) (node (lf 66526426767385) (lf 1144040763417411686) (lf 66526426767385) (lf 66526426767385)) (node (lf 69826975096895) (lf 138001461477438) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85231410240267290920763402) (lf 139652204838919) (lf 1071953479075741744) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 9371981911925203976236) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1103478674856214536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 6124949611188743929864) (lf 3522845) (lf 3522845))) (node (node (lf 29139809902597) (lf 1117009266021957656) (lf 7305703380186586021930) (lf 29139809902597)) (node (lf 57729259986953) (lf 8486403096093294919738) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071984270166769830) (lf 1130534358286712852) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3195211) (lf 7674611221371986198536) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 7010555456314998652936) (lf 286725)) (node (lf 88255274414894044026257412) (lf 123155503644696) (lf 8781541985277836836906) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 918836585679126586) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498665) (lf 137999849668630) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7379382255801213173892) (lf 774702708119928856) (lf 828753600296828940) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 119853881704476) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 9150566955237920948296) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 134701180977188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 125351036878859) (lf 108862389141526) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1026943867054456872) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 1144050659022061688) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 134704134553680) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073868947) (lf 1035947770391609434) (lf 936853186835775550) (lf 120409073868947)) (node (lf 106115691389105) (lf 139649520484396) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 1130507969201946632) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 7305541231908302716936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3490145) (lf 8560181037701221892104) (lf 1204359)) (node (lf 15503581351) (lf 94561490010140) (lf 1044946176573243466) (lf 15503581351)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 136355080093896) (lf 1130494776270176282) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000833945388945089052676) (lf 119852807454731) (lf 1044936278015803404) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 864785690750451752) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 1026937276964044876) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 1130514568285077542) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1026922976333217799) (lf 108863999754262) (lf 14161191059)) (node (lf 34638576050203) (lf 94565113954348) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 1026943867457142880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 1130531062570352702) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 15435874315) (lf 1071984265401319528) (lf 4228112407)) (node (lf 5033730115) (lf 13422362676) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 666609718919331852) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 765686706262425608) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 7305577262904345001996) (lf 2483134469)) (node (lf 58827831877675) (lf 125351036878876) (lf 1044943972181147718) (lf 58827831877675)) (node (lf 981896882577490058) (lf 9150503900445091135552) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 137999850668070) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 14228185128) (lf 999887088139354132) (lf 647179)) (node (lf 16040452267) (lf 116560715268136) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 9150611993433217990732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007723) (lf 1103492970789290026) (lf 1007723) (lf 1007723))) (node (node (lf 116558232961156) (lf 1116998270033264704) (lf 7453223280784909303834) (lf 116558232961156)) (node (lf 12685107373) (lf 9371846803936382615596) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 15435907174) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1103503967784779846) (lf 3195149) (lf 3195149))) (node (node (lf 1008894837821472912) (lf 83566373699608) (lf 1044936279626416164) (lf 1008894837821472912)) (node (lf 11953940559313576148996) (lf 139652204838964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008066820260004) (lf 1130514566540247052) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440955) (lf 87970057584648) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3219847) (lf 6272586616372495335436) (lf 581639)) (node (lf 26941055131661) (lf 981896874993221660) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 139650862661696) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773452463) (lf 138004682506350) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433735) (lf 1008900883859898412) (lf 891794094777991188) (lf 1433735)) (node (lf 105564995961004) (lf 1008918473160097832) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653364884) (lf 1035951073825439840) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105533) (lf 1130512369932877872) (lf 2105533) (lf 2105533))) (node (node (lf 828750302635262088) (lf 119860995645530) (lf 792723705108496420) (lf 828750302635262088)) (node (lf 17114341567) (lf 981879283881033772) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 1103458883646619656) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 134705744511064) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 105563317338136) (lf 101166210547750) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 868404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643239) (lf 138001058529300) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195205) (lf 828753600028393480) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 891813890416492552) (lf 286731)) (node (lf 125355869642914) (lf 10201415704) (lf 936849889374634032) (lf 125355869642914)) (node (lf 57729796874249) (lf 981901279482298426) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 16845832214) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 116558434230296) (lf 7305676342096147333132) (lf 1138699)) (node (lf 130304007577765) (lf 1026943867054456860) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 8486529204579442917448) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 1130496976098770982) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 425995) (lf 127554087092246) (lf 11879587985)) (node (lf 104465954128038) (lf 15301640232) (lf 104465954128038) (lf 104465954128038)) (node (lf 52232909840411) (lf 9371954915616207143002) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118554302) (lf 134705745166440) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 981886983751221386) (lf 14630871130) (lf 114359947362372) (lf 981886983751221386)) (node (lf 106115557171361) (lf 1035930175722176564) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490593) (lf 1130512367248523272) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309863) (lf 720657313366704136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3424613) (lf 8560226073697495678984) (lf 1335435)) (node (lf 57727112241189) (lf 981879282806915100) (lf 1071984267011932264) (lf 57727112241189)) (node (lf 58829979639883) (lf 1035930175990972474) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 138001058578458) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 774698310208405636) (lf 136348770959388) (lf 101165002047508) (lf 774698310208405636)) (node (lf 3154468903) (lf 1026915279751708712) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632368042000) (lf 1117009269511618636) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 137999850078246) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 102261695397899) (lf 130854232637462) (lf 1220629)) (node (lf 11585104751532957843482) (lf 8043618180232095678508) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956382669815962) (lf 126458870415456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 138002265882692) (lf 3293443) (lf 3293443))) (node (node (lf 12819112095) (lf 1144040758518464614) (lf 8560036937906308562980) (lf 12819112095)) (node (lf 6644392003) (lf 1008918473160097844) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 137999447851020) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 891787497707847688) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 8191020978444014092300) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 139646432870428) (lf 8781650089261079969866) (lf 90068884478223274941366282)) (node (lf 51132727140427) (lf 116561118314560) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676909) (lf 138000521756720) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 125353654517800) (lf 6493992585651732906004) (lf 647199)) (node (lf 8781505959783715651750) (lf 102261695397928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1745107) (lf 1117004865827848268) (lf 1745107) (lf 1745107)) (node (lf 2056411) (lf 1130525563669954602) (lf 2056411) (lf 2056411))) (node (node (lf 1252013892092182534) (lf 116561923891276) (lf 7453232287984164061210) (lf 1252013892092182534)) (node (lf 35738356244527) (lf 112161729380396) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 16643981418) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 1130534361642156102) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453030032) (lf 7527046284777389129752) (lf 7305676356389798494246) (lf 1008911880453030032)) (node (lf 56629748359235) (lf 14630469684) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616103) (lf 1103509461450686476) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211583) (lf 1044923083607834632) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 3441021) (lf 792721504743063564) (lf 1122313)) (node (lf 26941055082509) (lf 13690830876) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 112163608428616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017433774) (lf 1130496975964553252) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1695919) (lf 11543085067) (lf 891794095985967124) (lf 1695919)) (node (lf 105564995944592) (lf 119860995244072) (lf 105564995944592) (lf 105564995944592)) (node (lf 1818834) (lf 1144037464882528352) (lf 1818834) (lf 1818834)) (node (lf 1941725) (lf 134701986283568) (lf 1941725) (lf 1941725))) (node (node (lf 101165808427144) (lf 14227947531) (lf 891803996422455334) (lf 101165808427144)) (node (lf 12819325087) (lf 1008900881645305900) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 1130488177992351752) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 1130534363252768862) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 112160387203096) (lf 7453376409769309945894) (lf 15235113123)) (node (lf 57729259987013) (lf 1144050653250650164) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 1103492969312894996) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 747672310840082440) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 1071957875511640072) (lf 548899)) (node (lf 125355869642884) (lf 94560953106460) (lf 1044939579503476798) (lf 125355869642884)) (node (lf 128106595147913) (lf 14228602938) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 138002668584982) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 614411) (lf 10201686040) (lf 828759097855049740) (lf 614411)) (node (lf 130303739076749) (lf 15301640220) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 126457259802696) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 134702523793446) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 139647305891892) (lf 1044926379994693654) (lf 1204243)) (node (lf 12752142502) (lf 868392) (lf 12752142502) (lf 12752142502)) (node (lf 104576584825608357357895706) (lf 126458467762266) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067233) (lf 1103490773108179006) (lf 17249067233) (lf 17249067233))) (node (node (lf 1279072873654468628) (lf 15033171979) (lf 108862389289030) (lf 1279072873654468628)) (node (lf 7121298999747529801888) (lf 918839882200645684) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214564941984) (lf 134699301928968) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424553) (lf 828743704423596040) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597603) (lf 3309929) (lf 720657313635139596) (lf 1597603)) (node (lf 26940786647049) (lf 94565113888796) (lf 1044943972181000260) (lf 26940786647049)) (node (lf 99740291233317385855918090) (lf 1116994970223198266) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609002) (lf 1130514567479771162) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 918828891447050372) (lf 94560953106443) (lf 747685509006147604) (lf 918828891447050372)) (node (lf 7449468967) (lf 1116987273641295912) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 981896876067078220) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583256) (lf 1103478677137915946) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182728842672787832836) (lf 1116994971498381370) (lf 936859778536783894) (lf 10182728842672787832836)) (node (lf 105015911211163) (lf 9371783753541599313964) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 136354475212896) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 138003608223812) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 136348770959466) (lf 765702102512386084) (lf 14966841503)) (node (lf 14161633475) (lf 1117004865827602484) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1130494775330652172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 6051225685288554807304) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 747674506507763724) (lf 10000375941)) (node (lf 102815948431523) (lf 1008908577555300380) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710733) (lf 119859653066816) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076833871) (lf 134703463268422) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 9329000488) (lf 747678907909849108) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 116561117970472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794259) (lf 1008926177526284378) (lf 1794259) (lf 1794259)) (node (lf 1711434936395595868) (lf 101166881873968) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 13745439023113) (lf 1035940073810214988) (lf 7305676349792728727578) (lf 13745439023113)) (node (lf 11732417495893935505438) (lf 1008922876307046444) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825364451359) (lf 137998105485324) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 1103509465611436106) (lf 3293455) (lf 3293455))) (node (node (lf 3422855203) (lf 9371720692151699734552) (lf 7305703377987562766374) (lf 3422855203)) (node (lf 12027736546106405347334) (lf 15033172020) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 65428391780391) (lf 87970863341588) (lf 65428391780391) (lf 65428391780391)) (node (lf 3350935) (lf 6493992579054663139336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 891800696545394700) (lf 79791760533807327459983364)) (node (lf 11068262641749675245580) (lf 123159530176540) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 116561655185480) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 138001058660388) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 102258474123275) (lf 1044916484390453268) (lf 3288473613)) (node (lf 3557187603) (lf 14227947560) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 1117018066141511780) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 1130531061630828592) (lf 2089087) (lf 2089087))) (node (node (lf 50029859659795) (lf 1736715) (lf 891809493980594224) (lf 50029859659795)) (node (lf 17114325167) (lf 125355869110316) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 1103473177297993736) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440925) (lf 5682227753418909384712) (lf 3440925) (lf 3440925))) (node (node (lf 55528894275619) (lf 1035944472729141272) (lf 8781559997477323096102) (lf 55528894275619)) (node (lf 44535120453641) (lf 9371810782835944980538) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999238) (lf 1130525562193559572) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3293511) (lf 6494019600652427411464) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 74772696825864) (lf 1204357)) (node (lf 10847144907794660253702) (lf 14227406876) (lf 936857586492899398) (lf 10847144907794660253702)) (node (lf 1044949476249747592) (lf 8486484160886587736122) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915977) (lf 138004682096662) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 112155286536203) (lf 8560081960708442816524) (lf 1663115)) (node (lf 8707709976289488486540) (lf 16643981340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 136352864600136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 991349) (lf 134701315031078) (lf 991349) (lf 991349))) (node (node (lf 3422773267) (lf 116560715268107) (lf 1044928579017981974) (lf 3422773267)) (node (lf 136902151184537) (lf 864785690750517292) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 1144034160576118874) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248821441) (lf 134702925807678) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 15301640203) (lf 122056528871512) (lf 1302559)) (node (lf 9445602264933327044768) (lf 12885426228) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859683) (lf 1103512759717183496) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 8559955857719852957704) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 6493920523659648335884) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 112155286732828) (lf 127550328864836) (lf 10920940892388331929636)) (node (lf 120410282221763) (lf 9372062984415078187066) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 1103509462390210586) (lf 7315742821) (lf 7315742821))) (node (node (lf 385041) (lf 102258474024967) (lf 891800697082265620) (lf 385041)) (node (lf 12819243183) (lf 123151745187880) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 123158993305676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905574121656) (lf 134701583466538) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 83572884127876) (lf 1026926277485690944) (lf 101165808435226) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 7527172396562072010796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 15301689444) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 1130514570432561222) (lf 3260681) (lf 3260681))) (node (node (lf 123705863905425) (lf 17046790270) (lf 7305703376888051138596) (lf 123705863905425)) (node (lf 55530236715075) (lf 126458065109044) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132901) (lf 1130500272888872972) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506485) (lf 738678308946083848) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1044912086343401484) (lf 1105927)) (node (lf 837764100167843978) (lf 116561654906908) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 126456722931776) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503516619794991923246) (lf 16442982488) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 136348770959400) (lf 792714904183635988) (lf 1302667)) (node (lf 11215908654132547092496) (lf 116561654906920) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14698569875) (lf 14631469146) (lf 14698569875) (lf 14698569875)) (node (lf 2056381) (lf 1130507971886301232) (lf 2056381) (lf 2056381))) (node (node (lf 88520954912905) (lf 13691347020) (lf 8560081968405024210970) (lf 88520954912905)) (node (lf 12953575611) (lf 1117009267364134956) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 138001997799494) (lf 15101321435) (lf 15101321435)) (node (lf 3227925) (lf 1130525566220091472) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 837753100688637976) (lf 101166210383910) (lf 11208532131)) (node (lf 127007486189767) (lf 1117018059967332404) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 1103475377126588436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506497) (lf 738665111585325064) (lf 3506497) (lf 3506497)))) (node (node (node (lf 84122371432581) (lf 3539327) (lf 7305649320498383061004) (lf 84122371432581)) (node (lf 97318390292645) (lf 136353669906460) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8265123239698251857992) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 1130512369127571492) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 14228185140) (lf 91270202834966) (lf 5436219409)) (node (lf 12550824099) (lf 1035947767908483112) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346862616) (lf 1736810) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 69826438225983) (lf 16443179076) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 139652204838923) (lf 108864000491590) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 11543593004) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 1130500272620437512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 6272523563778688778248) (lf 3178789) (lf 3178789))) (node (node (lf 55528894308389) (lf 1144030863786229784) (lf 7674638261661448142890) (lf 55528894308389)) (node (lf 48933703852101) (lf 109963645616186) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071983720075411622) (lf 137999044263958) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244363) (lf 8191120055436793167880) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 7305703361494888349704) (lf 548869)) (node (lf 125905692565667) (lf 125354526933016) (lf 8560199070791429079082) (lf 125905692565667)) (node (lf 57729259970569) (lf 112162668904506) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 138000118136854) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900799099506311300) (lf 837753102903230488) (lf 747674508521160716) (lf 900799099506311300)) (node (lf 103915460059277) (lf 14630469660) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 9371927884122838220872) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 1130525563267301412) (lf 2056437) (lf 2056437))) (node (node (lf 10805715081) (lf 125353654517812) (lf 114359947362326) (lf 10805715081)) (node (lf 12819308723) (lf 15033172008) (lf 12819308723) (lf 12819308723)) (node (lf 52233044189211) (lf 8412724223781565628506) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358756543) (lf 138002669437008) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 837756402512576650) (lf 119856096428122) (lf 104464342777918) (lf 837756402512576650)) (node (lf 106115691389089) (lf 9372062976718496792620) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212065) (lf 134699301765128) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 7453115184498247565320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3514795) (lf 8781541966586139164680) (lf 1335431)) (node (lf 1035923583015338118) (lf 837764092583575580) (lf 1044949475108126800) (lf 1035923583015338118)) (node (lf 58829174317131) (lf 9150593969139103825978) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080077512) (lf 1103475377529241626) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000834017446539126980612) (lf 123151744991243) (lf 1044912086343942156) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 116559775629352) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 1035944476218802252) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 1103496269055787046) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 1026922976333217803) (lf 114361557975062) (lf 12013756563)) (node (lf 32439015923739) (lf 11543150636) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 125359358771296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 1130534361105285182) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 15436177510) (lf 6494001601647080685604) (lf 6375596055)) (node (lf 5033746499) (lf 1144024264971190324) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1130484879725854732) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 792708304429301768) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3260783) (lf 7453151215494289850380) (lf 4630618117)) (node (lf 58827831894059) (lf 126450682724380) (lf 8560226109981379395658) (lf 58827831894059)) (node (lf 981897982089117834) (lf 1008922877649223744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 138000119103530) (lf 7315497005) (lf 7315497005))) (node (node (lf 253959) (lf 14228217896) (lf 1044923084413141012) (lf 253959)) (node (lf 12819226791) (lf 981886979388424232) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 9371972922318135263308) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 1130514568553513002) (lf 1007707) (lf 1007707))) (node (node (lf 116558434312324) (lf 116561655423048) (lf 6272640667264605274138) (lf 116558434312324)) (node (lf 12953559213) (lf 954875282731925548) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 136354877866086) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 1130525565549002822) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453079192) (lf 837753097467265048) (lf 1071946878650187812) (lf 1008911880453079192)) (node (lf 11953940561512599404548) (lf 1008926169741606964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008067021611172) (lf 936825696159399948) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3473723) (lf 891800696276959240) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3375485) (lf 828747003226963980) (lf 1122439)) (node (lf 59926672416811) (lf 1008918473160097820) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472298815690) (lf 954875284610973768) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139654017630414) (lf 1103473179177041956) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 909808493555908628) (lf 1695879)) (node (lf 97318457409680) (lf 112157300195368) (lf 97318457409680) (lf 97318457409680)) (node (lf 134155184283796) (lf 123159530258528) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007277) (lf 1130514568956166192) (lf 2007277) (lf 2007277))) (node (node (lf 87971199090824) (lf 123159530496096) (lf 891802896910827556) (lf 87971199090824)) (node (lf 140200686117039) (lf 119858310889516) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 1130480481410842632) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 134706147213400) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 954873082366459928) (lf 999900283486847014) (lf 12013854883)) (node (lf 1646665) (lf 139646433312820) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1130507970007253012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 7010510420318724866056) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 936849886690279432) (lf 548875)) (node (lf 1026915284114751620) (lf 1143997876692402200) (lf 1044936280431722544) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 1008922877246570554) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 138001460477974) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 106507) (lf 981868287690473483) (lf 7453250294686092181516) (lf 106507)) (node (lf 103915728511117) (lf 15033171996) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 125357748158536) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1103478676869480486) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 1138740) (lf 130852622024726) (lf 14027071633)) (node (lf 12752191666) (lf 1117018059967332392) (lf 12752191666) (lf 12752191666)) (node (lf 50033349713947) (lf 1026940568922259546) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061709118423230) (lf 134706147819630) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8043618172539877081226) (lf 1144034161448697946) (lf 122056528871492) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 102261695397940) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890896033) (lf 1130514566271811592) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 6051198663690790535176) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1044909887320686600) (lf 1597579)) (node (lf 26940786663433) (lf 1008900880973791260) (lf 1044939574134636606) (lf 26940786663433)) (node (lf 58829979607107) (lf 126456320278586) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 1130507970409906202) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918813498284261508) (lf 139646432673803) (lf 1044916484389912596) (lf 918813498284261508)) (node (lf 4228243499) (lf 1035922479140667432) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 1144030867275890764) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 1130525563401519142) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 102263910383674) (lf 111055641018390) (lf 29139004465171)) (node (lf 11585104749883086422042) (lf 837764095804915756) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 9371981940512506298464) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 138002668585028) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 1106026) (lf 6494019616045590200356) (lf 14966595743)) (node (lf 13624729795) (lf 1026932871938015284) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 1103472078054785036) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244337) (lf 74772696449032) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 8559955859918876213260) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 918836583665713180) (lf 1044949469739286608) (lf 90068884532267570048622602)) (node (lf 59928820162635) (lf 14228652096) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906480301) (lf 16845832352) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 126452897726504) (lf 738671708655091732) (lf 647215)) (node (lf 1450033) (lf 12482723880) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1144026463994724428) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 1103509463463952426) (lf 2056379) (lf 2056379))) (node (node (lf 1252017190694215686) (lf 981896874993221643) (lf 8560036932408750424090) (lf 1252017190694215686)) (node (lf 35738356244511) (lf 9150503889449974857772) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701915) (lf 17046683754) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 1130517869235929162) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 954857689203441688) (lf 7453250308979743342630) (lf 1335331)) (node (lf 12027628456416746422278) (lf 1117012562409111604) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273252903) (lf 1044912087619141644) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 1071944681372106760) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 101165808320524) (lf 40134926016521)) (node (lf 59926672416805) (lf 1117004865827602460) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464460) (lf 981901280421822536) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144045712428351662) (lf 1103478676735262756) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842271574581133446) (lf 11543863340) (lf 7674755343157132083220) (lf 7600842271574581133446)) (node (lf 1466419) (lf 123159530176552) (lf 1466419) (lf 1466419)) (node (lf 1720518) (lf 1035953272848695396) (lf 1720518) (lf 1720518)) (node (lf 1941693) (lf 138000521166896) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 14228217962) (lf 91270203244582) (lf 1269787)) (node (lf 17114325179) (lf 123156845821996) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 134700912934920) (lf 14967070879) (lf 14967070879)) (node (lf 3293467) (lf 1103512766159634536) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 981901277200597016) (lf 7674737338654227218470) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 864793390150582330) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 1130514567077117972) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 8191102041038283653128) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 891787497708224520) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 3489988636) (lf 111063023042628) (lf 1368103)) (node (lf 128107132035209) (lf 1117009268303659066) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757367775272) (lf 16442392598) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1155211) (lf 94567328481308) (lf 7305703363693911605260) (lf 1155211)) (node (lf 6936768500368374268044) (lf 1144039658134208540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 9371981927318366765128) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 101166210834470) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 900822189384204346) (lf 792726996127137814) (lf 1543675923)) (node (lf 12953526425) (lf 139646433312808) (lf 12953526425) (lf 12953526425)) (node (lf 104576584816600607743361050) (lf 9371981937213971415130) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067201) (lf 1130512370872401982) (lf 17249067201) (lf 17249067201))) (node (node (lf 1279072873654468620) (lf 15033524320) (lf 114359947427920) (lf 1279072873654468620)) (node (lf 9445602264933595545776) (lf 116561117970484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005126304) (lf 1130525561388253192) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 666607516205088776) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 6051198665889813790732) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 1116987273641295900) (lf 114355115524164) (lf 57727649128485)) (node (lf 99740291233317385788735498) (lf 1144016568390074426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 1130517866014703642) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 139275) (lf 94567328481320) (lf 765699907515662356) (lf 139275)) (node (lf 7449600047) (lf 1144008871808172072) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 119860458373196) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988130267224) (lf 1130500274902138922) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10182836929063844724740) (lf 1144016568994218042) (lf 127550328864790) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 8412580083304722071596) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 139653010145376) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 134705744511044) (lf 3178761) (lf 3178761))) (node (node (lf 999903581619609754) (lf 16643981323) (lf 8560054952304818077732) (lf 999903581619609754)) (node (lf 15235375299) (lf 119860995244084) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 1103475376589717516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 6125012661583527231496) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 76970377527308) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 102261695397916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 9150566950839874437184) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833839) (lf 138001998151750) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 1105960) (lf 8560036929110215540756) (lf 1302673)) (node (lf 11215841098488869093392) (lf 1026926274868150312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 1026940576035799130) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 134702523875376) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346069) (lf 112159515033676) (lf 7453250302382673575962) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 1026937274816561196) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913153249393756454942) (lf 137999716098084) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 1071967769841221706) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 864774695634239512) (lf 792724799788285990) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1117015860944044084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 137999447916564) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 828752500516749320) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 1071944681640542220) (lf 79791760605864921497911300)) (node (lf 11068532859376786292772) (lf 125358553464860) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 14228717640) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1130507971080994852) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 102263909990452) (lf 765696601867108374) (lf 5435957261)) (node (lf 1532083) (lf 1736744) (lf 1532083) (lf 1532083)) (node (lf 53332287234073) (lf 1144039663905783908) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975227999) (lf 1103512762401538096) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50031738740763) (lf 1736843) (lf 936845490254381104) (lf 50031738740763)) (node (lf 17114325151) (lf 9150611975841031946284) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 720652915320127496) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 116558433959960) (lf 1044926379995103270) (lf 29140078370853)) (node (lf 57730333745223) (lf 954873084648161338) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071984270166999206) (lf 1103509461987557396) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342663) (lf 7010528434717234380808) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1044909887320522760) (lf 1335429)) (node (lf 10847144907794593103878) (lf 123151745089564) (lf 1044943977549987910) (lf 10847144907794593103878)) (node (lf 127556839325832) (lf 981886980462428218) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899593) (lf 134700913082394) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 14228185116) (lf 101164465553420) (lf 1155085)) (node (lf 8707709974640019669132) (lf 17046683676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 139651399532616) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 137999849914406) (lf 958565) (lf 958565))) (node (node (lf 5570256915) (lf 981886982408585274) (lf 101166881308694) (lf 5570256915)) (node (lf 136352328261784) (lf 918828887084269612) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066907) (lf 136354072559706) (lf 122610245066907) (lf 122610245066907)) (node (lf 1157564758855778496) (lf 138001460691006) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 2080595991) (lf 15301959780) (lf 127554087092312) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 1116998268757737524) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040483) (lf 1130534357481406472) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 87970057207816) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 828743704692031500) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 14227505180) (lf 8781560015069509140550) (lf 10920940888539839889416)) (node (lf 8043708269824413548682) (lf 954873085050814528) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 1130534358689366042) (lf 7315742797) (lf 7315742797))) (node (node (lf 647185) (lf 102263909990440) (lf 909815095591780372) (lf 647185)) (node (lf 16040468655) (lf 426024) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 9150593979034708475980) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410180968632) (lf 138000118349866) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 954846693886673028) (lf 1035933476740448320) (lf 891800697484918810) (lf 954846693886673028)) (node (lf 9224218816401005428890) (lf 954873083708637228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853205) (lf 1144039658134257764) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 1130517868967493702) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454617) (lf 116558433320984) (lf 7453277329477995986980) (lf 123708011454617)) (node (lf 55530505183301) (lf 14227947572) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008067021611234) (lf 138001058463756) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3522869) (lf 765699906710355976) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3506553) (lf 1071933684510277644) (lf 73735)) (node (lf 837765199679471754) (lf 1008916274136809500) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 12885770304) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538449985582) (lf 16845635672) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433739) (lf 139647305891880) (lf 8560081965106489327636) (lf 1433739)) (node (lf 106114751783085) (lf 13422362664) (lf 106114751783085) (lf 106114751783085)) (node (lf 134155184283858) (lf 1117012568583372890) (lf 134155184283858) (lf 134155184283858)) (node (lf 2105589) (lf 134701986119728) (lf 2105589) (lf 2105589))) (node (node (lf 101715631349909) (lf 1117004867103031372) (lf 1044936278955327514) (lf 101715631349909)) (node (lf 106115691405487) (lf 1144030865128407084) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862875) (lf 138002266234954) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 1103509466014089296) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 102264782405656) (lf 891813892429758502) (lf 11476967587)) (node (lf 15503794375) (lf 1144039658134208564) (lf 15503794375) (lf 15503794375)) (node (lf 108203214755541699262988326) (lf 1130496974890811412) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522881) (lf 8560027915313891016712) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110511187370117) (lf 9060024331) (lf 738667310608580620) (lf 110511187370117)) (node (lf 97318390292621) (lf 139652204838940) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 8412697192288196706376) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 1130514568150859812) (lf 1007667) (lf 1007667))) (node (node (lf 9731940489) (lf 14227505163) (lf 96767761055766) (lf 9731940489)) (node (lf 12550824083) (lf 119853881704488) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297240) (lf 139652204839018) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 14093884496544902529118) (lf 134703463465030) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957989897477251082) (lf 1008926172627337306) (lf 12349341784) (lf 85232590957989897477251082)) (node (lf 21475369022) (lf 1116987273641803820) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457348688) (lf 134702523547656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 6493884492663606050824) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 981868288764755992) (lf 792726998811541546) (lf 55528894341157)) (node (lf 57729796874309) (lf 8043699252721969889338) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 16442982422) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 8560054936911655288840) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p38778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c9b387ab0e461d347068f0b00c2121c068536785620b5a9b2c30b1d714d8e00f935ca6c31b343178b651c424d7e2868e60a6bb1b7436c82c7012e4d3c14c830b25fe02b29adce7526af3b6411a8d80a5ff1b7436b86cf0d96035c08092fe95971b3c365824515a6194c565534f8d9e079412f534d882a13ba9a2c37b257d4c7e068931b8ea23c463948789262d085610a934d1df122ce1bc83850621085645982150dba1b6416782990586399499a8f10a62b0a9c031870501a122ce98a88b2a5f74c6c3c248b3a69e08541458ef926ae367c459822f25f63aca459d31f02a64c6471f93571b3e017c9a287230ebe38744599359833e05229a2d31f02a64d3c10a828b1df24d5c6cf80f900be39941428ed3054a098436786cb0d261cdc3d5807305aa00f41bd8dfb06f2057c1638310a63f39949a2931f03854d5e732934f00ae4a5c78853558c36084295fc2d5257e08629a9c8630f094d460338082a69f08549a5934da67239929a5c6dd0db21b3c14e82a12693026c1619346a68b085436e86d90d9e1b2c06980d701b20de41709345053a0a849a3c1df04bd4d160808e64a687218c3f6534188ee01940d1933f81a21d4499ec7290fe20f3a99dc8650e9d4ce60d686cf0d960af41c48378842b085478847058e0a1d5299bc69300d20c4210ac2151cca4cd636786cb035a0e1c1bc533381a24cc63a887290ec6052a997c1b11689085606c80df15623b4c10a82bd1df2098c74582651ba24cb602b80aca6571d94424878aa653052403993278ebe4c6e431873691e721943ad4215a6363c441c28ef9042a23cc1068e8b04520c2c759531ba62a1b3c3658379042a23cc16382bd1d663be4114820d1d154c560d68e64a603104c27552a5889210c2558c6cf1553026c98a48b588be110a459c11502364c02458c09d25491c1610c82498e5e1e3210ac6cd0d222aa410a81b503623db471f850d1eb2091e96284f2842b2ac43678aa3116e4c6c7698247049223cc5ba863d0b4222c445988b50d9a2aa43658ab7042a1a4c1a5931f06f2036416382bd1d660c4477c82190f121ca43a8870501a203d407c8dd11cca367c992c1632647013c04147058d824c2c21687050c6621e4990c86b10754c7e78883871cc94c763c680d10e5e1d5298dc6cf262b0b0c12d4215a6364c5471f420d841a007c10a531b833a4c6636786cd031702640c540c78196031c98bc1d704314c560cf8e1ca6270b54988c0d10f564c3e431874ca61b0154056530b8d9a120c23f93099e9a4b147ac53058d2213b2044c06701114c0e03482c703ba089a97fc39f06f14bf636c868f0d0e014c2e248f38db21a3c34385bf260623cc97f861916863da436c868f0d0e4c147a6806b25fa1714983c021006a082a982c3eb1e754c0e4798b82a6032d1471f52ffa5fe187c5c1473590ea1cd4433c8670da94bfe36c868f0d0e16fa6b1c6db0d221a1c26f4b69820e020a5a2c6cf0d9a275604c818e91e71b643478687069616fc6b186cb0d821a442ff925d170223cc5a2861b16f6168c35586b310aa1cd441885db079613ba479c6cb0d9a2da43678b3511e63da436d86910d0e13ec4ea8b5f09c204e40c68a3902e638fa92ec6a924b94bf634883e5092e13b297dc30b1e214be634884eea5ef0c5c17c830ea5eb1a9c2a384dea5c34b843e046bb8d4e1aea979c1e703d21a6a30ec6a30c3a1ae2978c5390af94bbe0b98194a5db1aa497152eb90ae1ede43587b6a5cb1b542bf92e510d14ba6351871b06321aea973d2a7006d4b964358820a5c71b0c38147b98f720dfc399c7330fb54b8643b87b4a5bf0c0c954c6d525521ee235ac69d0d69203e40788770ee11c36365870ca5bb016410752db90ee203a96cc6cf06760cf417e8258a5af1dd496ac85b0f714b4e01880330b5d4b460f682c504b14b3e1608258a59b151c411c64b08cd132e26583c1002e1f8c4318720898b216442d8822897712ec06d84c4a5971a942df86ed09bd4b26033810901054b1e091813ca4fb0ebc93e52c5813a12441d78446a5874b0c81583f320451afe38c86bea587409481683f720414b0616b92bf8f0a218c3d5433f8d9e0d1419f52bd8d9e0cfa95dc6cb0e2e4ae61a386f2a56f036c07581c4a04b10241f89024a56b1fcc959c8490ec94ac61f292af8bc61a6a956c0e101ce00da955c6d5105a4aa642d886ca54f07840f1869aa54b124c22352a382be04f2950c49b01dd4a7e2a2846ca53b1a54276529b8e361afa94cc54f0afd4a5e083806702c6020a94ac15f028d4a4e2a28470839b035407181c8838f073406b81c6a523019c20b8086a51f1a8c35f528d8d461aea945c58b25131234261528781d20722942c6cb0d9e30da941c0670212021a940c10d24ff0e3c175527d813a124421f527b8dae1b6c2cd45898b1216143795279835e070c0e2871d0b0e1bca939c48b24e549de0d7858b091a15d293ac0670916104c1f252738826130a938c6d506fa21a443587d8a4df14cc363842b0c7e49b628886d5101e49ae43b8866a4d30b1412d52678d3a1acc2db8857105721ac41552658daa1e9c427886ea4c7151437952618d8e14cc2158516a4bf14c428944b9896212e4077525d8d661c0492dc85524b321dc43a52578252062292ac69d0c2613d435b44d389a2134c01b52538c822c52358c69d0d61) (ReplayFast.packedGroup 6 0x5106712822f1c552efe5df943f93ee04c453c543d87de38c2a1dc575092e13ba396c79f002e207439654398d6650de36a885710d621a2a1ac69109d54c3e068930f00e9397e72f8e0102b235c2a19c6dd0db61b2c36b839b0b2e0afca045431836a13b2a17c6a90d654c969928e90902321ac408485990b62162a16c75501a150ae35082f1060550a63678c32a84f1a4c18a5425870a38b2a11c2510f36214c3c49421a732507e2e48666a83b0bc4180541b9e321204793541981321b3c12e825b006203a45a25417839e0972a0ac1ab2631504e04c86cd0d9e503aa08c0990d9a1b3c01e8de7281f04840c6540d82024c32a05c6cb05965026247866c90eb21dc43a92ec8eb71d6c4328738a80f38a43178e34a80b05dc2aa8e3aa80713cca00c6cb093619b29ffc48f01dd4ff615282a71d1938360308ecd1c1a069c0a853fb874e005a9b5c0ff26d54fe616593f78d9619b29fac1dd04154fc636586cf27e14f6635093d8a7e7036c33653f1862e0de29efc6cb0cd14df60b1937ca7b30bc49ef53d5a7aa38029d9c5fd258a4eca9e6c1490236045c6e9532f8c5e39623cbc8630f2d39b673693cd1b712c463668ec7258a3b0a394c06305564c7a1c3d32500c608541558dbf0d9a1a3c997838727b235c411787291cb24b142fe8e57090a175c4688b11262a391c56593108e53018c1558095090203443a887290f124fc4723931581360b0c367825f039e4c529f8c06305564c5a1c3c1ad266a0e1c06c81c2a7df1b3422193db089200ec05253ed83ae175c10f53eb90a61e229f4c11b27094f9e7038ddf1af24f960aa81489cdb09b41328e6ca65f4cbc0d6937d870e041c0e1532f80ce018c15586cf0d964cbc04180d701b203fc0858379269636b472d837b1562023c9be82651c8d4cbe00e804f00a60144997934b1b5a390c6eb8e21032209b41148a14a7bb214c39d53cb8d9a363c9628d8ca727018c11793caa64b36fc9c993251c0a4f740ce819f263238929c9c6cf011a02440498e251d1a06c49c9532581e203e47228d7700ce4c929eecdbf1c0a4f7410a93e105564e129f1c06102954f863668481090a3a949628ea2a70b01849c2532581f203d46bb93251b694f7608a811b27b94f7e18092e106551f0643b87c0a7bb4cbc71253db8d9a027496284431b86117c79f53d981f235c29ebc6a106024f4697586b28e8b4f443a253d5833e38829e9c79927a34dec16b53cf8b9a35129e6c2631b614f2e01e8072a7931a4c99a8310a78f3a942eb8f3ca78b4dfc05353c390ca1d12988d31105ad4f063668e251c6a175c9628e32a4d71a1436a926b10a11cd639a8702a77f1a7439a92eca77b041499653bb81a21d44394878904394ee64328798a76f018c9cc53b582ee30ba9d9cea51b1e4e6407c92c0a7631d344318742a75f03d413682d6a6d7025c9b5472380761cbc03b821b0e6e005439187ed07a122d624488b4a75b12042428f3ca6eb1fdc398c0d10e621d5a397c7850f1a1c8c39787370fea4dd29d5c72927531d4406853a7a6c60aac36786cd26de38a47618d79090a34546178177274b03443a687510e461ca439b87f126eb4dd403b53a381a20f443a893a190a61fc29cfc78d103a1fd29cec06300ca3a8a9cdc09305561b3c366939b08f6351468a8c2f048a0b5c3d587230e9a1e14068939902ee38929cdcea91e7e4e64242878d0e5e1fd41ea539983ae086a45ac0970d9a22d29cbc69306214e561d383d6a7272d1416193918062097a9c7c0630d9e086498b81cf1d6e0b0c12f538d8d9a1204242938b9dce4b147724e75a58a3d1a6dfce7526962ac41858dbf1d714dce36686cb08f6121c76492771d99383608a811b265e38a26dfc30b1c9e4dcc10a8e7506164d2c16386cf0d9606b41bc8e0d1b7d4e260399387800605229c1c05325214df607e847b26f9383670680692706067c08d806101ea09941588093270e4e24077847327094e2636686cb01b607042ba8f0b170a2d9c2a78b6ea70f0274475862f1e054e0e98c8e2ca6ff1d149bdc8650f594dce1858ed8a6b7027424480ee9ceb0c2c73a81ad1c9d4d3e4298762a5ff1d8c42987509ceb0b1c97f8e7503ba015c04b934f00d2085436786cb06f203bc1bd931926b609849b7822726f63b6423980690d1e4dcc2fa848b07ba021c706806126fd4dce0ee80690bd64dcc9c18e0ca70b03443a887290ec605429c1c06108e61a449bf9381891a13ca9bfc2ab26c64df6068875505b21ec639787b0a6f738340cf8e2ca6f34ddc71d81a71bf94dde0cf81a31c314dd600383d0a6e74d5404353718c5e384a9b7c091012638a29b1c0fd01f2364a9adc1dd26af015c1054e75858e025c9a78069042a1b7436c86cf0d961a4c348829926c64d5c1bc837b06164bfc077931926b64c340958e751d72383476c8e2d0562067c04884730d221a3c030931301fa03e47838d81009e122424583b925594db6715819f1c154d86714819f1c0d39d676c93611ce94c3604b930ca6c3098c75c535d90c61d7a9adc30b26ba013c9ad53578dba1b641638097269e0a6406b81ad1c864d84185935726d7013c056536983fa2c9a9b0c1ad26c239329b3c0d1261f4c3c39b5361842a0b1c04b934f26ca06b40d881b5033a03ac36e86d90532098c1859367012e1b3407e93611cb622d472c53678562)) (q (ReplayFast.packedGroup 6 0x191c93554738d9651ca217c2af064a004c00a8181085e0942a3ec247261639329d2c6fd06b54c2e1e5869117eb06bc279424781d603a4365866d048d2fbe11d83fb06b3017c9d242478292526ca21936f1b7e52bca5a82472936510c6df94af02924dbc0ce805f0dba1b2c36b86cf2616523c06883590ea23884723839b10a60c945fa8bef0fe218bca3e548f890252f21acc1af293636fca2194af048e4c2c0a4936f033a017c068875310921f441ac86fd291e520476643598292526ca21936f1b7e52bc0ce805f01a21d4c42487d1048e0d62985c1492936510c9b7819d00be3994a3181af1eda4c2c068875310921f441aa4247a936510c6df94af02924dbc0ce80eb01ba017c36694b7048e38fc7329463035e38747b6811b261603443a7875110ca214c3b587f1030214347ac92c5088e3d341d0943d879e099e1f78f3a848f017c0a4949b1b7e510ca5794b726de067407580dd0d9a099c123862f297a03443a888530fe251f4a5c8e35258a111c71983a1287a0f3aa3ed4bd01d6037402f86cd0dfa194ca3e81af1cb24b142238e5707420f441f78e52a8fb03ac06e805f0d9a3d4c96284471e8e0e84a3e54bd8d9a51bc24394bca9730c940a4949b28864dbc0ce805f26e703443a988490fa20d6a123d36f033a1b343488e471c524dcc0d780d11d9a1d4c42488192946091a133d36f033a13841338e4726e64a169f48e0684cf067406b80dd0d9a0c9494286f90dfa099ca5c879910ca1d3c068946f297b12140d78e74a9774b147a954b98d9e093c1688acc84cf1b343678c1f0d821204284850f01a21d3c43287990ff60944127801503b60764130826504ce10cc935844901663552a5bd44326de52d6a4b8e2f1e42383c08d819d29524e129d6d3ad1e9a11f47ac54b38e9a0342a58c8b51e3152bea4682a91d7552b69b78e2903ae4c72a55cef50bce3b92a54c6cd08fe120c78c92c51e2d529ea5382b5056e3a6aa53ceb305663c9a73ace751ea551f6a3e8f34a94b098416b54958e6e5252a51c6fd0a1a156aa50c6fd293f0c941ad549d8c5e307aa4dd49b26094c7698e821aa9371a4c0da8314a8df1b34240848528dd52663178ebaa92f06bc0da8e50a92b0f941f38076a9271a4ca48c34b0629510605194410f19523e71d81af1c41522e02f822b007e01caa40c32506a951ee07580e927ed51b69ee87aea6cf4d9c03d5415880a3c7a9cac5c90ce1277676994311d150526a0a81b301d603a4365944329162774a40814893bb1b343488093012a091e1238ec68293510c0d58e4703562774a36947b0362067407580e901c6037402f86cd0d9e06340188033022a111c0a4876510921d4c3f980d1055e0ac41138f191e4e17242f993951e2d51b6079946ca91b0abc1528edca8db05bc38181ab01d603a436580fb1cb636b445a946d1cb1522e0d581b31cc1522607580e90d9611f42408f471eda51ce2f98670a82b51cca0a548780be01042038074a90b0f3ca41c3ef1d3d5206243866d261551fe15b8ed2a8db18bca36547d87de0f42a3dc1ab1c0151e62e48226a8ef067406b80e90dfa0d64a3ac37b05d551ce0d88693042e0c52994c05f271220743c6821900220014994538980be1cfc3b39388a8e3121c985546f9cb24b1472b546d8cda3992a35c37b28d309841715467a69e1db299dc01701a24cec3925465903a1e7a739c6cf1ce63adc9a3c09b268d518ea318e3ea863077ca185463864a3b4aa2cc1a1012251623f3c8530fcd51860ef829c8fef1f543fb545f870a0baaa2ec0970d9e09fc12d545b857e19b2a2cc35502f61f4c40e876ea8af4ec4068545580ae0a14a27c1df04155056a0a8e44a88b3adc1928edca887026c4f15433a8920e02a18c6cf013609f412e542f870a0c529fac05927e9504e192817aa81f4f743a353cd8236052294ac325049538e615e83789baf024c1254dd38d3a50ba3cac2d107011cce399879496d304341c79450941f0d441be470389c250543814a038572097a4f1c6cf28851c0e270806d0e06504c0b3470389c21c0c4eec0990d9a1b3c7008155281e375a381c4e113ba06cc0d887030d9a27fc3658a0f1ca239842a786fd140650cc73249dda63213824ecc8790f8721ac3e14703962a2da4a1889e30e060df411a944513b11c0e36689ff0d9e27743658a0f0db61b0436b87d90fbe21ac3f087c310fa0cac33d87030a96153c2ca8a0296d301b472f44e19c4238e42708dd3252a35b4033805116d14a569e68e2b09c2374c58a86db0d0e1a4411a8e2d1c46016426f92949c7313846e98e3902be38b271cc4e11ba64f340a98e2b1bfa4f54030814f0ebe218c39b94551ada38e4a2780411c6151560b08e2ca79b4f34a129453a79a1a4c187838f1c41511e08682eaa8631b2c3679446a79b4f3436586cf0d220af4a188378a79b4f34a289426a88320743a453cd821a3882270cb15025a13840a98e2d062e38840b18dfd1ada38e4030803d288238bca1381a5279a1d7c4318737289e38ac086945185760baaa27c0f900ea1014718544186164ce4a20532d812e040c145932ca89b4ce4715544b837e166aa24c8590fb51cc63988806a88b1b0436586cf141e27744f1835127b113862709444a88f283c4ee835113c5138609686db0d0e1a44270943ea88b27646fe81571c71510e0f282c104bd) (q (ReplayFast.packedGroup 6 0x52e6a6394a38046143478c82cb1cb24cd478140238a1a1b3436783252946009c011802901ca039c12f94b8a63f3d74048847529aa3b34156931ea9ab3d7423a842501221b6c36c93151de251746e5846d08a2286a9fdc0910d961b3c1928ecd0136278c16294b504be3abc7a981cf03be0acc743822b007e4feca048f5ca7f7017c36580fb08ea4c7406885c90e9e19c443284990e4a4fec7a354d3892a19b2a63c49527ed52c6165866ca94714340bb80910d961b3c19294a329aa026c4f182c504be073c0ef94b51e7a52c4245866ca96f041415054b58d9e026c162825f006a1b3424a8446a963017c3658f3d1e9e3a9473f849901f611e4159822b0ce2172498e54a3864a14340b98177012202f402f86cd090651ec9ab849f021e123ca478ec7048e027422180f3007603bc22480a50546515a9abc4830a1a024405e86db0d9a1b64729809d092a110c2238035074211c49ab810126e203bc1628ec89ca7017c3678ec71e9e026c4f182c501f6394aa3dd47b291e391aa4dc2a30cd9523e24794898d960b14336547b8a1a02f436d86cd0db21b3c72c809d092a110c2238035074211c404f935726e2091c162825ea6e302449a0c0fb07ea4d029abc6cf05460aa4077825f02063ada729c25f07ea3a940ef82b31cfe06de068822b007e05263a893dd00ed02f636580e901d605240db80f301f602f46d48e37116a19b4a6340bd817a06bc9824e439b9622d47ae4e019ba222d47b0472d9e423c6c6e0850d2961091e7668db91d92143445a8ec6817b526ca3a81b701e636b407d8e5b116a396405e83a51ca502f60db80f31b5a03ec72d88b51cb2526ca218e4728f6399431780f91c9a02f40a4936f1ca20c94700811b048e390c0ee828b26ad091e02f803f03a61cb412841b7a936052407580e90d9a091c0db8e33258a51cca6341b7848e0524a4d944326de067407580e900be4dc40db81ad035e504ca4480d10e9e1d4c43288490ed61e643fd881929b251cca47817d296e534aa47c6cd29b24b1436086cb2946533ca47811b03020c941938d5b1e423c643178437086a347400a83ab075a14ec37b94b50499533e70e94cf1e4d528e75d8b111d9a528c76954d99c223b0c78b94cf823652ee1928180a96f05f40bf811b064a383a0dbd47b036e06d49b882470d9a1b2c36794cf296e395c962941b064a308c60f86591cc952dea67947b01d203aca4d8247036e06d4a0993710292510c9b7819d00be1b34068874f10ca1dac3cc87fb1cca395c962948f023653740c0548f9c1e384c21784368eaf1d5c0685371848e0524a4d944326de067407580e900be1b349b881ad035e535ca0994d529120c94068874f0ea62194424876b0f321fec3e8947b291e4b14a5d94d9296e046c0bd54b7864a35849d28f529ac314d419286c10d961b3c317850d0a1e10bc61b824f04a210cc6b086f9296d536670c850d1c2552ee7b6850d2611523ea2194d5064a3d349d28f46a6e3091ca4d80eb01d253640da941326e252eca39948ea92f510c761947329b5504ea0982af05623c5ca398f26a827510c75d8ec328e651fa9b8d49729b206d412381492936510c9b7819d01d603a402f86cd01a21d3c432876b0f32504c9629473299e537c0bd8011023609449b88e1ca9bf5364a6781b529bb0c9472854139c223b0c78b811b2825525ea4b947b291f523c73254db962212047695497a9b206d4a4d944329b6525ca68d47f29a1525ea6c94db02e6091c0a4949b28864dbc0ce80d701ba017c36680d10e9e21943b587990ff6533c72b92c51cca525c72c842f0c5e10cc1278449014209840598daca9b7091ca4d80eb01d251cc72b54d99cc21b3428694bb258a3962a5dc2471cad522607580e90d9a4fdca388f47291252ea984c6cd2611535e3668f171e424b142868f18a9ab2c442868ecca9a7046c70354d19d760ac479354bd879e51e61f78ebe836f526c0a49475036d2fd622394791e25091e1e5869117ea091ca4d94758616393a123c2471ca14c2e37e855a848f526ca3d814928864dbca5e819d00be51fc06894752616091aa3ad4bd28f6526c0a480eb01d2038c06e86cd298e111ca3c8e30848f526ca218e4728ea0524a4d944326de52f40ce805f28f651fc068874f10ca1e643b5824701ae03a4192817b0022092c13082e6a99311242215475a8ea0524a4d944326de52f40ce805f28f651fc068874f10ca1e643b594cf064a0604008824b04c25322a67d49b299b510c7235475a936510c0a4936f28f651fca5e819d00be03440b982470ea621243e8949b288651fc0ce80d701d251d41aa54cb81ae03a417354c98292526ca21936f297a067402f947b28fe03443a988490fa2091c06b80e905c60dec1aa546b849651ac1aa4df59c3237d46e5811b032205eaa63d49b28860524a62c7032987501c71f44378c5e10daa3fc2af28fd53062a594bf879650d2a3cc75110a61fc41d0803500be0fbca3c83d0a97b51ec24284831eda06bc73254b9888e3b1aa3ec30b1e15091e123947d1dba06b4726547d848e03ac07486cb28fa4e343368ef8a8fb526ca2182471d6e0abc0a48e2b064a35649b7819d01d603a402f86cd0d821b2c36780d10e9e21943b587990ff651f477292c51dce10bca398ef90c5e30dc60f8251049e10cc37c85090a1e52de0ed81d9296b) (ReplayFast.packedGroup 6 0x358601181751eda1204048805f03420adc068874f10ca1dac3cc87fb29d2510c766862f064a3584128801102f553a601181751eda120404881a100be0adc068874f10ca1e6475794e91d9a18bc19281d704a153a60ba8eaf00463db424080910342017c15b80d129d23bc411794f0a9e7175c1eb54f181360adca77c0d10ea2214c3c486cf262253b6130825d29d7073c10c54e981361d3c43287250e9a218c3a181750122017c36782b928ba096c12f8dcb04c2073c01d84298ba2028c21494e782e2005aa6bc26529ad5396068874d10c620043a888530fe2027436683f5095211241e783a10889535ea6485d0a9474c9474c54a19e2e0de41c28f00a92b02f436586cf1e4f3a6c7938378a7f7027436693faa8f7040c23853fb891204449b9d4a3088d3c9e1c28e989c1b085479347058ec6383470341758d9a05d496294348bab017c7598f4d1df23cec117804107de01da123c09d017a1b3c07880f901e603ec123825f004e03bc2448eeb28ba37222e8c03b014d05d6286802328e2068c0488f5902ea175476387051e320b1c15e89370ba11c1628685d51d8e05d415180231eb251c40d1809100be0c9437e949305763b9c07c93728bab008ca388091034605d4151805f0a1a0ae477380f901a21d34431873701be278c752822f1e5a010403b84051ea105e60688755103a212c330417582f2008c2868f5928e2068c04880bd00be05d476382b10baa1c1478c893701a21d443a9885310921e243e894e5294124de07c947b1cb11c1676386cb0d9e0c9437e8939126e4fec07745d582f2141e24594348647036c1754175804614347ac947103460244191817529290c8e07c80f31dce51746e24179804614347ac85070a1651c40d180911e9e03ec0bc83231d8e1c1478c82c7057a17467528ee7045e1ca2191d4710122068c7a780fb00be0a8c0688755103a212c06f8f591abe1b0436586cf0586278c15c8f191d4a3b9c37e822f0cbe30ec3309311064617542e8864124d505e62868f4f01f6008c7ac94710346024402f94d7292a3b1c15880d10ea21d4c42988490f121f44a5081791e3253966df94e3a6723962a50c2b1017a1b2c3678ea529423c64a118378a9430ac40d194a0a92b017c367809b13c6097c7528027006a073c0ef82b51cfe0344115803f0e9a4c7443185c9292a4f1aa6bc50d1e9e03ec0118f5928e2068c04880bd00be1b2c367849d079605d476382b101a21d4442987890e0a535c1bc94231d4a537e1858f02a847017c98b822f1e060e1477347058a1a05e67ac83250dfa1b2c3678c3a82eb0384011850d1eb251c40d1809100be1b3c4f1825f1d4a073c0ef82b51cfe034411587048047024402f86cd004605e40ba92c5092a52d47a38ecd1e6a01041f794231eba22d46e580f3298e0a8c15f82c91de23abc13281d7045e092c03b94b9a7ba1e6aa11c09100be03ec23b93f705460afc16482cb1de23abc790822f034205220bac1790046024402f86cb1ea605d424794df05460afc16482cb058a3bc47578f211d9a03e40eb822f034252e42169422a973123c02f86cb2971537ea6a8174a9bb03e423e8bee82eb05e47a9809100be1b2c7ae80fb08ea05d407682a3057e0b2416582c51de23abc7908ecd045e075c0d094b882eb1b2c0ba866ca6e311d402f83a726e14eae02f937187ea0f420bac1791ea63d7407084991e8e0e9c1fa93ab1e4205d4766937726e152de98b8ee10e5d4dc636583f502f23d4c1d3847500be52dc9b84f0b870a3c2aa5bcf5308ea03ec048805f0fe2214c3a880d1054a4c7e77893391cc105d63678f5d01f6024402f89e304be3abc0e781df1d0e08ac01f80770e6e218c390801702ea05c498f53ab82f212647a383f5074e038423a80fb0122017c36581a1036e3b3415780d10ea2214c3f8937187a23b862e48668836f017c36789e304be3abc0ef82b3036e3a1a0bcc179093e52dc16282c9057e0a8c07680df0a1a068c01180910d9a537496288b5088e0e84a6f8dbd00be1b2c33385c91dc23a8c9b88ee49dc3017c24193ab1dc136f607c80f31b793b8602f87f10f120f441f78e9f1dc2075c117821aa9bf14340d1809100be091c75b8b111d1a3afc079803b090608bca7154dd858a0b2415f82a301da017c7638ee71d4a03e49b8c22f03ae1b2c36786670b924c742a98c3a82f352dc16582a301da037c28686cd02f2535c78c8f1b088e0e849b84179a96e0b2415f82a301da037c28681a301221b34365817929ba4b1422383a1283e537aa71c3ef0293052406854e1900212a2a6fc1a30122537c7548eeb1e7e3cbc11780f909060fbc1ac54df8346024402f80fb08f24dc47518ee503ae08bc98e54dd80be1b2c7a78ee71d4a03ec23c81d7045e52e6a0f931c82f352dc16280e50a1a068c0bc54b78d9619b4a54c691093213caa3dd3391dcd4d5e367809b04be009c9ab53fb821e39629abc6dd0db21b3c04d825b04be03bc0ef94b6a683017c1fa83d48e5b004c1e7417996224d5ca3d402382ee05e4011872d05964fec790472da7f63c8473093351e15008e0b981770122017c0119341093e52e415182bf05960b143968ebb29523b74079803b04ca515c05154d5891e4fdaa51c02901dd4d0601180910db61b3436c94a3013a12542218447074211c404f94b905460b2c396934129ad)))) (q (q (ReplayFast.packedGroup 6 0x3ccc7728f4327b609940534f438802129a799c09d0d9a111c01484430db20aec9fd80ef02064a4a0b8c14b013a1b340118493088e4b1436580bd0aea110c22483a10baa0abc04881a100be03443a6886310021d4442987f1085a3cac020874f10ca1c943a1857703ae005c0b893ef1e86102c253442d80be0f3c0bac3f907de3cca0a5c0230d9a1b2c0a5847302ea10b479e949328b63d6423d94eaa8b70b24a39442d8baa052c19286cf085a30caa1ec6cd0d964f1679f92771cad3d46365945a82eb1b34365847d08ee53aa0a5c5d5055e0684048805f01a21d3c3a8886510a61dac3cc87fb0ec605d40ec8e130236052c0ac8f5082eb05d42ea82af0122068402f80d10ea2214c3b180230df2357ca49926d8d963c2a6afc05f1c3a046c0a581591ed1355e15d93f69aab199c569c05f0b924c74117823329551be624b849b1e9905d62ea82af0122068402f80d10ea2214c3f8874f10ca1fec3cc876b064a008c2a586c102ea07646af8ad30df20f3a569c3f91ea11be63cc876b0122004c00a83a902f6094429a862b24d9076e06d80ed05cd076619282af0342024436086cb0d9e143c284842f0c5e10cc128892f049e30dc22486470022074c0ed81d904c21be40bd80a124d635546ab8057016917669e38c2e82eb008c36581750bb23d6441dc49b1e1517662ea82af0122068402f80d10ea2214c3f8874f10ca1e643b5842f28fa0b24a1e417582ea175415780910342017c068875110a61e243a788650f320c94011854b0d821b2c36793c51d4a3b9c0eb822f04a2092c9cc86410b4618cc2ec883b10d621e437f8ad2a78b175415780910342017c068875110a61fc43a788650f321dac121834b00461b2c2178e9f263e4f14166941f07ad51f62ea82af0122068402f80d10ea2214c3f8874f10ca1e643b58023085e3a7c9e2417580461b2ca3e81751eb151f62ea82af0122068402f80d10ea2214c3f8874f10ca1e643b58023085e3a7c9e282bf28794f1602f86cb263e0f3c1eb83f90b9219c47b4531f891a126c7b04e9f80be52122eac1a10046024436686cf263e109404e92c50926110c2238449006a3a7c9bb89e3296a097c12e82b904c217549848ea31dca3cac23d822f00824f6c9e2947c8bab1b34962848508ee3cec70085d50082503c05353778d9a1b2c2128b1108ee3b2493b8e469d3f1b34249809d088e0e8401a92c50696017c367937713c652d412f94a7057203443a6875110c6214c39b87f10baa3a7ca418ea29d3f017c1e783d707de175c74f53778d9a124c04e84470742109402f8b11297a1fc4429875101a20a8ca63947ea63f008c36686cb263e4ddc23d848129d73d3c93b8e58a6ef4c7c15b81a10122017c068875110a61d8c9bb944329d3381c08d814b02b23b2aa73d443074e52f602f94bca90b0fd41e75377a63e0adc0d093770852068415b809100be03443a888530ec65214756c05f1c0a046c0a581591d59521604d82b700be03443a888530ec61d3443187ab0d9e3bbc1179485294a0972a42c75110a61e2402f94ea9ddf017c7778e0b02b2053aa41c09b0ea2214c3c4874d10c61eac15b805f0d9e3b9411794ed28fb0adc16b4db18122017c068875110a61fc41d38db1290950a604d874d10c61cdc02f86cf04be077c734803f046a520c03b4db1874e017c068875110a61fc4a7944298136024402f80d1004602f436782b92862358412d825f04c2009c0e78db11b8610a479e4dc38db61b3436586d7092e15d40778111021a166a214c74f10ca1c943a688630e86024402f8e7d1b8600fc2144db18122017c068874f10ca1c943a688630e8636c401f947d1d4a36d41d39428a8fb017c2eb822b263936c63a788650e4a1d3443187430122017c73f8db1074e00eca14d4e701454dde15b809103424a1298fc023036e0d2c3498ed31e6b026c4f1831484cf0e9c133805f079d27763a888530f123b4c04d89e31d660d2ca53805f13ba08ac0e88218836f1b2c24d81b71e170b2433641b7893606840db8e5329123a347658eb71c0e056411793289cc311f423b8ec7291e3d3a729c2a905663a42721c05f0d9e3a8c7618ee501360b1412f822f039e086a58bcec7291e394a0dbc6cb02eb126ca2d40238d9a008c0ba8b17258a3d1c0db8e431b963c849bb8f6d263e0ac4242809100be075c78585d71cc24c726e5ce43012206841928dca9c8703cc07d8e429b973db41588dcb0d9a4b147a384851e6a30ee36586cf1876194c6194f3580be03443a888530fe20f441d18f34848f111422484a8836f008c0ba8f6d0d9a2c5c9628f47090a02740488ecd13c63abc15a85d7048e3a1c79081a1036d091e0ba8ecd162e03e412382b91de106de04e89e31d5e372c36692c51e8e06dc1ac8e61845e3bc26e5c6cd258a3d1c1f78f34836f1b349628f47013a02f415c81b727f60fd47ae4b17804605d47b68f53162e03e40798e611de2372c99c8f211ac23b343178325285151762fe94058bae30b26b0c2b928b92c5e01181751eda3d4c2408d611e423a1c766862f162e4c7ea3e8eae962f008c0ba8f6d1d0e3b34048816f0d961b3c7858ef1045e2c5c394940515993c2e05e86cb0d9e0af478583789d0f02f402f86cb0d9e026c4f182c315623abc12f837904c20ad40e781df06f63a1c11582190f0a218c3d582d5263d) (q (ReplayFast.packedGroup 6 0x3b2c16394011b7d05c61c38e050d9a008c36580bd02e215d40a5806d0d9e4cf4394830b24f6044472f816d263e221c0b988808e5305c49cd838705764fdc05e86cd00461b2c2ba8f330296506c70543879c0a4e6c36680230d9605bc03693670ca24f249f485d9280a49dc9ea93971cbe4c94a3786510122017c068874d0ea2218c42987370ec60e1c1619293045e1ca403993871c0d0e1e05e93f1070e4a4aa02c0910d9a3aa47758f3f1c2a08bc962819f1e9e120439493151d914fa69e486cb017a1a4c36788b3857a22ca9e4d3670ca24e6c0a586cd1e2e51cc962941aa6cf05c40a58e0d27f23b2a78fd3f91c193b2e011814b278a38160b8814b1c0a49b4706847b1d9636fc76e82ab1e3d3b2e0b880230d9a1b2c05e85751c0a127c36d86d7057650140a58171273638149368e0d08f6382ea098f1e9c0b127c36680230d9602f40b885750aee052c36d86d70d9e4d9c706847b28e651742ec859b27920b0c7058ecb033e05dc702822f159d3b2e23d809100be03443a6875110c6214c400876309563ab4205822f0e523b2a705c09102de4db49f48e0a9d3f1a3c3658ea31d3e3b92a39d4a71e3d517636686cb0aea1b6c36b9405a672166a78fc14b0122017c7078f1f0236067c0ac9332a6cf05c4365949b029605c47a8939b0d9a4fe478b9367258a11d478c53678296024402f8e9b1dba08bc7078f1f033e05642059366a7df001c1e753c58d9a1b2c9e253db8d96526a9e2cf1b24ee39429d3c3f508ee017c9fb82a305960b1475d8e9b1dba075c11793a7079e0e841d393371e314e9e36587f5103a1e34a0f821aa7370f2c97c536582de4f52781c5c91e054cf636686cb24ee4ce478d53378d9a3c9e04e84469e0f4cdc0774f0387aa1fb44318c0b900212aa0b8c14b00461a3c3658497093638340b88f1718163b946df8ea31d3f17f41178e0196262c543298b1a981702f436580ed0d9e052c0118497294205c60a580230936383424b848d0d1e05c478d8c0b1dd636fc75485fd0bae08bc5894c0b817a1b2c07686cf0296008c24681711e360de41c28f0682e3052c011849b1c1a124c239854b0122017c36086cb0d9e0fd40b882b1181638046df8f191ab614243178c331a9e05dc068874d0ea2218c42988010fe212a49b8844f0ba61cd2700c02309361234605814b1c1a05c415883f50926125c239809102de017c34786cf0bfa38043178c2d01a205dc6194e0180be3b9c75293c7045e4e6a616c75110a61fc41fa805f1859302e0a580230926302c70094df1e3138067008c0b0296008c24d8e0d02e20ac41fa847301b603b4073809100be0e9c3178e9f044e073c128933d0f353a7e2e493710fde0b9c43282610f32093a700c0230926052c70094e31e31380623980910296008c24d8e0d02e20ac402f81771b6303443a888530fe20fd4616c3a7079d302e0a5802302e2124c07680bd0d961b3c6058c2d1e320de41c28f02985b008c24d84970d1e17f40a58e0d01da02f436586cf0c5e30b42eb8f269817052c011849b1c1a05c4158847301da024402f817701a21d44429878927da52520b8c0230936052c0b88c0b288636fc75d4c0b8046126c246817107ea052c7068493092e11cc07680e102de1a3c36785fd0852096c1308bfb02ee30ec601c6cf185d2fee2ec809100be36c47738ea5045e4c422ecc2ab056a3a42214c05f00da3adc746822f0bae4e9a0b8c14b02e2510c9b28eba82e3052c011849b1c1a124c24b848d0d1e17f40b884ad085217646b08ebb2672391a2ecc14b1b824ce46d644298db61b6404f845108da10a2256c6cf0bb110a636586cf180a302c3298c0282e3052c23980ed012202f436586cf02ee05cc25681710852358475d8379070a3ae2214c14b0046126c706849308e636e42148db4895b052c011849b1c1a124c2398ec71d4a10a615a842882e300ec1d38451014a1d1c42987f11d3d052e01180bd029603c407c80f301f64a4c722809702e205d498f949282eb123424b8f3e82e3008c0a580f301f6391404b80f925263cbc19280f1017a01b434786cf079612b498f8f5102e238042fe88b51d52175c0ba841b17f54c7e03482bb01dd12b601184930959391636686cb1b9249dc6d6417187961b3434786cb0d9e3d442fe817124ee39647328e450c5e50120b8cf4f1ec218bc0b852938d9a1b2c72692771dd53cbe36686cb159a49dc7238d611b592b366e48d611d9117567698d611ba112b60a580fb01e603e405f802300be123498f8f4f1dd637241d38d611d920c9431781d910ca1fbc1e786cf00de2b320ecc76b0f321fec0ec417187961a3c367945d1d51052e01186cd02961094962849302e21754256943d1e571b2c23d8f0b261112b604e86cd0046124c9628f2b0d9602f42ba8577088611247518f2f1ea23b949e2822f0082017c20080770e76214c40284ac9e5f1b3496284250d964c2423d93c48bab05c401186cb0296124c2ea848508ee4a4c785809d0d9a124c36580bd0aea110c19286cf1ea23cbc259817517f93cbe157805f1d523bac797822f00820fbc03b873710c61e1498b52938d9a008c3658f61085b49dc73241718d9a008c36580bd0296124c2ba8577013a111c1d0844308924b142ea82af0342024402f80d10e9a1d4443188530e8620043f88763085a3cac02081711d5a) (ReplayFast.packedGroup 6 0x1d44431885310021fc41238bfb04ce3d62123c3f50d9a091a214c3cb0d1e17f42148ed282ff03b41fa8175017a017c36586cf093605fc06581a328ba3abc7788379045e0dec39494b71d991ca607680e10d9e097c12d81cf04c24afa0bfc1750e52090c0bf93fd055a3a420bfc729017a1b2c07686cf02fe0de424a809100be03443a888530f121fb4a118ea48fdb024402f8db08e531b3c07686cb02fe125407083f502ea024402f8b1704be077c6ab8dcb054e3a94734803f046a01dc39b88630fda1ca26e5c0ed02ea017c7488ee71ce60e9c01f822b00ee1cdc43187ed079d355e07680e10d9e0fd405e86cb06f20dec58b825b04c2125402f80d10ea2214c3f887891aae4f7c98985c9045e4dc47524d5781da03847488e7304564e3a58bc6cb1d6e3a34153822f1dc239124c3c325158d05fe24a80ed01c20fd40ba809100be1b3c4c3817f04be077c0b88e9b1dba39dc153822f007e05220b8c3f502ea024402f8e5302e1261e24a80ed02ea024402f86cb291a4eac068417f892a05d4048805f1d6e3aec154817182e203420bac023017a1b3436588b300d2510c15d817508e605fc6ab949727ee51c458b8e0d09020eac08880ef131e19644c34b17a8e2008c05e86cd0d9e2c5c192943d1246370a6abc17f08e60aec1e5847d09060eac9fd8f5127590eae36686cb1eba3d3c799857482ff11cc36686cb08ee11ec23a8ecb261215d4a2d8f331e7905d60bf817503424d9499c933d28b905d60bf88b30576510c0348023017a1b349cd817526720eac9fb82151c8e396c08893fb01de4cbc4c343ab9cb6122c72b4175a73605fc45982bb288601a40118091017a017c0ba93f7282603443a888530ec6356c6ab83ab1abd356e78d8e0d02224fec6ad80ee87571b3436783251e02248c1d54d5f8d9a1b2c7698ebb1d921bf4088898f01dd05d60ba89dd1abe372c7a68f01162d3d3678d848b1e2d3c0636686cb0d9e0c9437e8c229b9727747b0848b1e99357e764848b1d85277624784991e7d0eae07781111ec105fe0bf81a1033e4d9499c8e0e82ff393c0bf88b3057601a40118091017a017c36689dd282603443a888530ec60eac9368d571c1a3c8478b92c51b86356e9e48f189aaf0aeca218069004602f436686cb0d9e2c5c2ba8d5f1e662fd41928c1f124618bc6e18f3c97eb017ca744b178d9a1b3c7a38ecd1eda4b14192949d1ea50eae048805f02fe22cc15d89dd282603443a788650ff6510c01186cd0d821b2c3678b171aae356c75d8e0d1e2e4b141d58f1893bb05fc45994430046024405e805f0d9a1b2c1fa8bf513ba5344068874f10ca1fec6e58ebb1c1a3c8422685751e663c626e5c75110a61fc43a788650ff61dac45994430046024405e805f0d9a1b2c6e585751e660f3c9cb80132975372e01180911eda3b346e5844d1ea52fd60bf88b30576510c03480230122017c3668b1729a203443a788650ff6355c75d8e0d089a3c6404e8bf49aaf05fc45982bb288601a4011816f017a1b3436586cf1aae04340778923131e1bf4a314d579166510c01186cd0d961b3c73286fd18460c947234b1782fe27766ab88b282ff22cc0bf933928e91bde24c8f00889b0e9c21b43ad8d220f2c24d84f282ff50140bf81a128ba125c78b417fa80a22cca21817f29a2008c048805f0d9a1b0436586cf01a21d3c43287fb13ba356c75d8f171c1a4b1424b8f191e420eae3178b17183e347421a83ab075a0c9c37b844d089e49aa4eec8b3288605fca68809100be03443a988491032501401186cd0d9e2774985946f064a3082a37cecd092e3b0aa02d40528d706840cf8e0ea80b22cca21817f29a2008c048805f01a253043a788650ff650147908e0d09263c641d38b16a80b22cca21817f29a2024402f80d10ea621243e8874f10ca1e643b594c101b60aec0119405064a0604008946aa80b510c7668493272f1d4442987f12886539c763417f9166510c011809100be1b3436086cb0d9e126c24a849928ba501478b8d5d1d863d1c79e8325055e307c61180d10c5a18c437d874f10ca1dac3cc87fb02fe06042179397086151760d081a31e415016048805f28ba0344a02946f055e3beaa37c8b32886501475c545da80a12541fa81711df5501624a80db11660aeca21809100be5014068927f1ca20abc723540591660aec36593ab9dc2052e3a888530fe21d3c432876b26e24eac0a58f18916702f434986cb0d9e22cca1353f1800a01ca743ce871d99393e05e86cb057a1b3c1bc83852672393a9f4c2ad262d4f26366809b2932261a9e3cf5d1d9a044499253978a76047c08e926aa70f1fbc9b3c8650ff54c9604d82b901dd49ee04e84429103017c1fa88808e5b1cb40c04ecb8d9a11e423a8e749cbf1b343658f471e9a1bf46904e4580be03443a688630e6e01dc002931c9c1704340e24e05889a49aa58bc43708623aec2288d611b8127763a788650f321dac0d0809126122774217874f10ca1fec239802301224c24218844b1e75221e7468d611b6922061e583cf07aa0e841d39337278e3d62394cee126e10e1e6e08d611d7505c602f874f0ea22194429876b0fe20f3c0a5c1a10046024400983a703020c9458b4023817a1b2c3678023029605c407880f901e603ec9e292931c8a0af499c8379012e396c1c2848d1e0d05c6011838702e2))) (q (ReplayFast.packedGroup 6 0x474318809100be052ca5380d10ea2214c3b18ead023a18c4048805f0296529c068874d10c61eac08f80230d9a1b2c11793bb048e2c0c36686cf0ca6307c1a882da848f047c117809100be03443a688630e6e1bdc03b8f3b080a3da20bfc0ed2851052e08e863102ea024436585d913ba052ca4682470df605fc74d46fb8122017c068874f10ca1e643b5811d13ba047c0ba80230d9a1b3c192892303020044125826104ca098c3c486cb1aa9091e08e8631012205d40a5948d0bb22774365817f1d51052e08e86310bb227740a594891d75052e0a5811d0c6217644ee811f055252245888e8d048e0f9c048805f01a21d3c43287fb023a27740ba80230d9619b433380d915a612fc00a92a48c6306849e2945c8bb318c42ec8175291a047c011809100be1b3436780d10e9e21943b587990df63a6c192892303020044125826104ca098c3c4cdb5277a39a237dc75110a61e24247805f0d9608bca1045d9823e047401186cd0d9e3aa42ec8f1a8c63047c0a5848f291e4f6c75d81a128f2091a193c449097d052e08f811d0d9e3aa47648f1b0566026c162825f0342073c318411f823a05d401180bd0d9a1b2c3678eeb1ab2047c37d8ef91b7e3a444408ee50296122c4c38eb70c5e307c68e8aff064e08cc1158ef51db21044640807113fe0c6c5e58d1b06021aa49e8498785864d5a440cdbf1d223be436e86cd0d1e1b6436783cb0bae17f46898c1d15fa08ac44082430c5e09147738b63116a0a72440ceb7058639ca37dc11f069604740ba8eeb0ca2123c78f411f82ea024402f8edd0342047c77c82b701a21d4442987631dba0684777411f82ea0474775848f24da05d476e81a10122017c729811e823b1a4c08e847308ee11ec23a93091e564fe418a45d9845e261a0a5c6cd271504760ba80230d9a04742ec8dbf02962c04360c22f2945052e0a58175023a17646df82151d3e099c048816f00be3a44360936d01a11b0602f86cf0ea2214c3c486c11d6e026c161825f1ce6073c11582188d831b349628ee700462fea2ecc11d0296008c048805f0d9a1b3c2ec944329a21b040d080d10ea2214c3b18c21064a2fd22ecd46b023a529c2ec814b0046024402f86cf0df6383474d86c1095a08bc04d85c926224c7413094168df70474a53809100be03443a888530ec61d3443187ab0bb2008c36686cb0d9e3484610835105b608bc75646f7800a18c2360c6cd1c1a3c5c75d92c5185918c6048805f01a21d444298789045e08622ecc175023a024402f8edd1df2068415b811f81a21d4442987631ddd04760a5811d023e49b418586f6823f05d408f93f90122017c24d84991d463d1c11782a703464c54068931b1d85047e772849927f104760a581750046024402f86cd0d821b2c36785d91102510c93694af0936125424c945d1aba3cf47a38f171d860344192874f183e308c432862d0c621bec3b587990ff610bc0c08431023e04747024881a8d6052c2ec888102ea02443658b171d365224153817f1d752c5e0a585d905521cb4365814b0bb2220433385c90cda0b14048805f01a21d44429878902ea390c12385e7081a3b42440c1750122017c36580ed09361264a2e8ea31e2e0acc11780d10ea2214c3c48ee11d46017c9cc8e428bb305d404886cb1dba3b940d084992912516c75b8e911ca605fe0eb8d54829705d4011868f0796052c0bf8dbf042a0eb62fe84ac82ff052c0bf83f5004602f402f86cd0d960eb40d0945d1c1a15d425685771e050eb60a583ad28865344011817f07ea024402f86cd01a21d343a7886310ca20043fd85d91c1a3aec226898d0952532478c45d982960eb4a2194d10122017c068874d10c62004011817f07ea02f42ec872d864a2c5a2ecc6cd0d963b4c69084ab0dfa15dc2ba8ecc875b052c0bf83cb0046024402f868f294e17f41d685d901a10eb63a888530fe222020b8c3cb0d1e17f436686cb1dba3a4477c8ef10dfa175c68b414b82fe1b2ca58817502fe49b40a581a1274d052e1fa81750122017c0a5948d01a21d343a8886310a61cdc3f88171162e0c9474d822f27de01da0b8c09100be05d4a4680d10ea2214c3f8874f10ca1dac1218023288a1cb20a5c17502e2052c72982a71d35052e0b8817f07ea024402f86cb01a2091ca5a82c5272a052a123c0910d963a34117941f1c8905c60ba8edd1d6e52d40b8417f82ea008c366817f28860eb46df8247034251747068ebb092630b678c8bfb8c5e3462123c02302ea05fca2183ad1b7e53441fa809100be1b3436580d10ea2214c3f88247162e0c947068d211a32194c1ea4b1780461fb636686cf1841091e36686cb1d763b4c6908d190dfa194c766937109263b1a0bfc3cb00461a3c0bf85fd048e17660d08e0d095b1b343658d211a32194c68a424782ea05fc133809100be0344123875110a61e24256821527da528a256c17502fe099c12382430122017c06883cb0d1e17f41fa80230fda2c5c2ec8eaf1d363acc2498325185a12b258bc3cb0d1e17f436686cf1d22511477c85d718391fb6121817504ce008c21485d91d363c0475945d98122017c068874f10ca1dac3a688630e6e008c0b7822f1c8a01dc2eb80031c1a518c0c044299dba3c0477c4267a94e176410a424782ea03b407086cf02de127c1fa817f0852096c12f8261006a024402f80d10e9a) (q (ReplayFast.packedGroup 6 0x1d54431881d0e6e212c226862f0ce21bf4330444d81f6017c70e8dfb1ee200f40aa840d00e910a63658ed31d9a3b4437e840d193d05c61c38175023e099ca53817082eb03b407380e100221c0c05e86f91b86124c0ba862f1e7905c607d847301da038405e805f0d9a1b3c1d5818f00620454090825f02e20eb621292c5162238446f5809302aa4cca0b8c47300221c0c02f8171012603443a888530ec60eb43178e1327ca37ba1d6c05f1c3a4f946fd417188e603b4070805f00da05c404a80d125fe4f9a1d5c0fb08e603b407080110e06017c36686cf1c6638fc96294071c6a50c46b0825b012a388c6d4826101a200fc22893b1014d0e1e07680e701c2099c0088703017a1b343678387031e00c4090825f28fe509c11385c9297e124c1d583f501f611cc07680e100be008c0b88e131bde024c01e8155261d0eae0d28e1d1c2618bc703438781f611cc008870300be38fc15b838728864dbca038493023e53921c3c0111c7e0adc1fa80fb08e61c0c71285d70756501c24983868757004402f94311ac2388c6d4822b0e450e1e0088e3f1c4a175c1e5868f0bfa0adc07d847300be1b2c08f8e3b0dfa26ac068875110a61fc49a042678d960afc08e866c848f004405e80fb263238da0dbd3430e6d05fe2478f508297004405e86cd0d9e38bc75d8099029505d600880bd0d9a1b3c719814b1d8505c600880bd0d9a1b3c71a8ec702974e440c7411f834a06a470c402380be02549ba9370802302f43668023002203c407c80fb023e052c6de8e4d1dd6025c45a893702e208546df88811d223b9424589871d6e18bc57f806f046605fc64041718596123c99a8f068297393c08fc01101f603e4011811f02e2052c94984291de1052e0b880bd0046004407c80f301f6047c0a586cd284e0aec9fd81751c1a3c643178aff0122008c00880bf02e2047c0ba8e0d01f602f4a1382bb00d2356c7a680f901e6052c9fd8f19089a1ff442987f1074e017c03783ce82eb05c419280bd0046004407c80f301f6047c0a580f1284e1b3c3668923263e122c246943482e302f4011801101f203cc07d811f02961b3436581751b7a4a4c76e8ef91d6e025c77889e30dfa3a440b88ee51606004407c80230d9a1b2c037823302fe321a0bac0bd0046004407c80f301f6047c0a58f2f070e05d4034944305763b342838d5e82eb0044079888701f63cbc08f85d5017a008c07c814b01e21b343658175036e397c03593c70dfa263c07782b91606004401186cd0d9601bc1198c8708223b420dbc6cd0d1e1b2c1e585d70bfa260c68b86fd278d05d605e8023002203e407980fb023e052c347848b0759052e366868f0d961b3c7758f1b1ec22b341928f01183e308c7ae862f0ca63d3c60e92c509260eac2fe411f802203ec07c80f1004602f436686cf0296123c7a8811f1b7a3b7404b8325123e03bc1648e9102ea3b94563801101f2008c36686cf00de08cc5fc817f88223bd20bac14b091e3d441e5801101f203ec94994348297004407d80f301f203c401180bd0d9a1b3c7758f1b1b922b3415f8325012e247c077811d893652a2008c023017a05d40088473019e04740a582151b7e06dc123848527c2261ca6d822f02fd052e08e801108e64fe208ec01100461b3436586cf02961b04a388247023a0c9460f8c230cb2099a08ec0110d8251c408e86cd2836383479092c5090a50f2360c01108e610b6936942682970044349814b28e2091c21684851e6a536a338c6cd1ce910b636686cb04cf10b47b64247802251c408e86cd1ec23d742428481287a4b147a741b7a71a3be20a5c01102963aec1238b1108fe06dc7664247890639849bb8ecc829711cca44411f9dd63adc1629356802305d4011811f0022091c10a8dbf04ce052c360817f80be01b4366868f0d961b3c5638b0315fe194c122862f27662bf20a5c1750022091c6df8267042a047c08e8023012205bc05e805f0d9a1b2c0a5817f130e3a341178b0315fe194c9b093ba82ff047408f8011029605d41238dbf04ce0854048805f091a05fc06881a31d0d05fe05e86cb00221b3c076837906f6047408f814b091612340ba82471b7e099c3a888530e0a17640bf8ea28bb3017c117872882973b24161814a848f1b2c00882cb023a047c12382a52812024470a811b033e4e12123c11f023a0044165940b029702f436586cf06f20dec02f8ec90136278c558825f1d5209840e7822f054e4afa008c11f023a05d4011809100be1b34318814b288652bc068874f10ca1e643fd8011048e19c42ec8f1b1c1a3c5c9628f19279218bc21b8435002a1124126826104ca370408280b28ce3091c008811d0c62024402f811f02ea052ca2194af01a21d3c43287fb0e9a218c3a180230d9a19c478d8e0d089a3c6404e88b50912535c6e046718e5a091a2ecc3250fd9091e0a59443023a18c408f8175295e510c048928480230474318809100be047c0ba814b288652bc068874f10ca1e643b586cb0592091c0088f1b091e19c4a2d85c90bd23c5c5f78f2480230b2408e802301221b34367832512460604008811904960984132826329aa37c46e48e8324da016406d80ac848f0b24a2186cb1d92123c338945b0b9217a47618bef1da1052e08e86310122017c0a594a701a21d344318737023e091c74d822f1e260104a0a8076848f) (ReplayFast.packedGroup 6 0x4b22125c2a701ea4c5c132944081971a4406593188107020c12581b32609092e98c808283b30a7c0a5c10305d504763678a02819706cc2764083a84e510c0658e35023a154c719806508fa052c7108e2b1c5e38b40088d6d020e510c71482af26de01a40b184290106388c01c804f04c636a47188dfd01ea114c0d281748297514c065c14b1df6052ca1380cb03b23b740088d85020e510c75d8f1900d21b7436d86d902c610a40418e770532014402782631bce370437c8f1283b300446c28107288601a436e86d90baa1b0414f804f0106058c77d414b8196509c0348693093a052c18781070db61a1c36b81630116071c0e1831f035e1ae420b85908297032c24e81070df60c94a139443075a052c0d0936f00d21b7436b86d90d9e0dec1cb81630852020c14c8051009e1134a4087d30fa21f3440e884910ca1dbc3ff879d03b23b9c6f78dc51cda064451341d983421b3436585d9085e49dc21681d9086e533a0ecc1d91df23a2c0e9824a8bb30c940d08df50a1a3c04a67444d893a509c03480cb020e1b5c1d686dd072e058c04192fd009e014400f808b07ce1b64a21842905320dec37d8325029606849b782c90aa6089c2ec85c9280252043e787d30fa2214c40e88490fe21dbc3ce8df50e0639fc0e9844c8e070684217847f0a1a0f44a6c449da84e510c38180111b1e12746cf47038aa60b2434894028df7032ca139443075a01a475c80111af2041c7638eb70dba1b6c36c81630852020c14c8051009e377c6dc8e6d1d7e1be6237819108a628a21d6c0cb284e510c03486dd0d261b6408683ad0baa1b0414f804f01061bde0b1830e8d83043432cc2bb05cd0eb608682bb075a0baa2eac4290d260c3a1d6c011071e3602065ce511cb2509c1d680cb2999143e0ee821081970c9436780cb1cc910b623a84811ec10eb6a1386cb05925024a1385530592143c06381a12886052c9b786cb24da036c24d842d1c8e175402783ad0e9e1d4443288530ed61e643f8842f0cd2154c2ea80690b9219641f380868cb319641e88e568ce30f7c277465988fa11d479f45d98d9e019445e892511c207e473e40d181a21d4c42488190aad143ea1382bb018e042417581090576510c36e86d70db20e6428785d9053e0b9a2ecc10900d20c5c99145d580ca395a2a9c49928b5143e02983172591142604d92688a0f019c029808682e3041c0b844e18a1e1424935449d80221b3c6bc83250195092e19280910f32076412582651ba111367638ee70dba1b6c36686cb0db21b3c14e8dc504ca03d4596824b166a1e64432874f01a2154c7a992771e9e11b459584571e59111e027929688871d4c068442d8dba1b6414e8e47064a39349af86cd0d9e2cb41328dac8853014c94b43ad9cb611d406880fd1c990eae20a8086870f044424580ee84cf0444123c48d01dd05d6a2b80a682e3058c0e1411da9861382065c62f1865031e0088d70817b0afc1754011823a05c4008933902ea4f52008c0bd0022099c08e40bd82ea0044a21817126f2091c1c3401182ea031c04e88b302e202ec065811d002202f436686cb0d9e389471583ab1c520b0c1bc825f06f600d42ec8446875722cc0088e2b1c4a08bc36680c7258a38cc2128171019a02ec065811d0e06017c34783ab042a17f49e08acb155e4e649a5872f116a0fd471b43ab823a1b2c16594d2818f05d445981710176032c08e8011017a017c36586cf1c4a38ac11780c701362ac4161825f04c20de40e79344818f08bc0088e3502e2047436583871c520b2c063878d0cda19a440e848f093217243fa8e3726e238ca133c18f1b7d05c605e9319023a0eac1d6817504ce22cc36692c5023a004402f868f1c4a38cc715822f054e05c410a85fd090a175ca5688d12629099e05e9319023a099c1d6c30b002238b2133c267075705d407c811d002251347104267817a099c98c86cf023a02f436582a306f2004471282a7284a38aa133c175116604741a580111c5638d4712826708e6120478f4267845e004471a8095023a017c06893150ea23c447144247893649b208fc05f023e034208ec011023a05d4717418f892a49b208ec6cd023a4b1497c41718d9a4b1400880bd00be1b2c24a94b5266e00cc5a28e311c5638cc7128e2900820fbc07c822f00ee1cdc43187852841047e02f9330823b04740b8811d023e02f4a539319002238fc1c38e2b1c6a389404a8481031e06946fe418f845e03e404d805f29dd05c6a218175070d047608e842c82975234a578eb6823f004438180bd00be1b343678267023e38bc7078e0d0132063ca0880330242379c0aa814b01260ac43178f19258a111c78b84730912124c1238f1b1e420fd40d3930e8297047c0a582b91d75047e13380bd0db61b3436c811f0756510c15d931902e20e1c24f809d088651ec98f43ab823e004405e86cd0d9e4e6c1d5809d258a111c7198033031d0eae9cd8267017a4c6400880bd0d9638cc71f8e25070e01ac04d94310572370c7118e3b04561bf458d43878022531208fc11f284e03b4133944302e205d605e931882e3004438180bd1c6e38fc9fd9406823f11cc07680e701c2099c05e805f0d9a1b3c07d838702ea047c0b8944328fe0eac0c78031022a048411383ad0b92510ca3f8011023e03ec24f84730e06017c24e85eb07ba10a404980d10e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x346e0878d1a9b7b0f446dcc1b700ed091e0d7810f048d36d635282109b63010407c823b080e01da6d6c04107de0f440db80749b53013c0574d9f8c9e11ba3c6c51f0edd16662e5865c8b27166437185928d7f1e3435f81c89b3706949f14d9789aa14f42ae85249b2704840d581869b1f03dc0238457014d36360c3818b0252149249bc263126d362617380ed097d361608882e69b0316bc34d4d7d8ac616421d8c3b307621a6a6bcc7f7079d35de15e83851ac135c624583e49adb133426f4d67857a04341c482e29ac30444175414b857a052a6afc58b039535761c586f29ab71c542b1870e9ab30424566c0511599355e298872a9aab0af4a234d1b8b16072268bc7170e19344e2a386f2990f0bdc95e4c2d870a0af41754267857a06d41334bf9836a2fe2459c1d3049a22cc1014c23899a4bd260ec3a3079d19be24d866e97f70a9c2e6865c97f30b2c950466f8e1219ba5fac2f106512fbe22b80a49797042c9484b638a8e139248fc03b123d2d163ec837c966b4d4c3f64b2da54e084200bd3e32566005a14ac48b09790a4e14a82930de52cae0828465015d2c463fc87570e6e1fdc5884b17881601ea588c077000e0f3a581c2a70b9a4b0410d4aff84361e3c3fb83d295fb1fe4a70466f859619ba569c24904312b360b09350917b22f43ac4acb804e082a563c32102f52ac697d87ec955f4f7403b4a27a6a60862501c05326a127fe1d183d093c70b2c14dc49901dd0a5e14d86ef052d27762098506935700c4109498f8fda4cac3e94987824a1a6a4c1d4b900ed24de15281d327a60932492c6d50fbe0dfa48fc073264e1f4a470c7132519234638a85630e1522f69ae93e291671e043cd4887820e057402893509103105428348778f164acc0a84873a7d61fb23e6d3b90f9921c69a7815090df4e7c1e8486d82360542125c08f049505d604781748e6b018c98e44cb8d861cd2264c4c9099521ae03592b090d30254a6e402388fa008a397c0650e5d2196049929490c703ec7a1485b890e4c2a429c6c3277d2146361925c909f17fc96143ab80d60eaa1c3c06b070d174604785d0909b1b249ec484b80b2082a41fc40b204901de02f807680e7017c039407980be01e203ac05f00e901ee02f807a8c731b1431c46378d8a18da31ac6c50c6918ce36286328a331b1c28c45158d8e1452288c6c70a2105ee048817a8433018c10c40a7811e029a126c093049905f6048817c830302440c043d380ca0f4a1e8c06507a1028e04780a28867025421943cf80ca0f3a1ebc06507ad0f5603283d4843f018c10f421b80c6086a10ec063043905460308150829b01840a6414f80c2053a218c095086110d604a8434814b023c05243038d420c0a182c6a106090c06350830084a3024c12846b38d3a1aca37fc6c30dfd0ca636483288a2f1b1c28b45138d8e144a416c6c724bd0cbe364832e865b1b24196432b8d920caa35bc69d0d6d1c063618700849f024c12745b58d3e16d22dbc69f0b6d209e42d882c8ff721ac3fd47a390d61e8a3b9c86b0ee51c9e42987268f03214c3c0475d90a61d723fcc86329651c8643187208fc3218c3fc47df8fc21f7a3e5c7e10f951efe3f087be8ef71f843bd4825904e2092409c82710251de641387789073213c41f4833909e20ca417c84f105d1a1643b8684906321dc41c47d590ee20c2324c7d50c9121263ea884c906f1f5441b481f8faa207a406c7d51019201e3ea88068fd71f543f5481d903a212a41ac81d10691e0e40e87829033212440c480b9092202a392c8650e491f9643287e48eff21943bf46d590e61b52421c8710da91fee43486d48fe321bc36a472b90da1b52342c8510d0919264218648802f1cac00b47278e4e005a392c725002d1c8639080168fdb018c9f447d3823601849ac47d180b24a8a3e7c0ff009e4d423d5c6a128391e9e0d6937c8f3f026c968479d81364b3a35fc6a30d7d1e6602c92c68f1b1a8c94d4789821649ca3c2c10f251510fe04e843e816b025c05a40b1812e02c22e0c6a50b81110604e8440888b0274222422780d2089a12fc09b04bd095e04d825684b3026c12c425b8136096a12ec09b04b91c46365871086771b3c19d470b8d961c2a387c6cb0e1d1ae635186b88a4f1b3429345298d9a14a2295c6cd0a551496366852487cb01ac1f2408580ce0212045c067011502be04b80ae815b025c05640b3812e02ca2dfc6a50b7d171e35285c68b871a942e145c58d4a1712273c6a709cd138e35384e289bf1a9c26f44e58d4e1392043c067010d1af635186bc86831b3c1a0433d8d9e0cf219cc6cf06711dbe04c9256831302640c441878132061a0c6c099031914b6366852c823b026c08e401180224f2a3b5c05325051d9608593828ec700446cf475f8022365a3aac0111b251d4e0088d8e8ea300446c6474f802236223a6c0111af91cee0088d788e5b00446bb47298022359a391c0111ad91c160088d848e0700446cd46fb8e2a1bca37cc64b0de51b0639d88530f5e0b6a343c7bb0bb3213c3d345d581f24e4a2a9d37b0f3112763278466889b068407c805f064a024c15493cd0ebe1d943b188631092214c39b844d0f3a1f3c12782d12901113602f8093271220743cf93f104a110de2ba84d50a5510be08784be885b20743e9439d8dc61bc41cb4395873a1b941ca43ad80a6) (ReplayFast.packedGroup 6 0x1a4033936f1f46056c855536f80d2019c0ac81571f214db618c9356a6cb01ac9b0c4cd09dd251e4b384f7128d4d7e30f84c2a6b31f941e053579d664d1607380e300d64a3438993418aea13542775101a1720554880487790ee087a99ec7df10f9402e114900aa66b1edc181533384623f52998c0e501aa0baa997c361218f0d0c1cd50b580d2019c86390b504663e3286fd0df1f2608cc868532785ee0c52991c22f045646e298ec06b00d24c6e2d285f8a633039c06a84c2a62f0ec493a5315854e1cd2397c72f04354c4e17b930f868a0cea985c3a307d60f3a984c1d1260b0ad410d40cf87a2033c10d4aaf955e201297fc04f01fe0212014c021005200bc01a84d309c54bf63f387fca5f74ab41f252d189320f92967c5eb1dd50a06160828105cd05f608c819102f94b2615580f52751147e28f89d4830314340c052c783520adc9d2486d833e21b2961c061034e50b2960c10101594afe26b83b70d354ae600f813ca563148493e52a9855a087a952c1a502a14a7e07f8086a53701642e249af9c1e1ada194c3291eba30542cbc36f1ab512de2c88eb309710ca635584b70652351225bcd5b11a20ca41bb8f59254a0d2c33d86790cea1a743318d19153605cc19587c90f961de440986d50a2e12dc2a2929b199512de212863b1ab6234416589af136603bc2b187152536332c25b85971b964a7a94dc455032d25660e084b70b2d0ca67ac92a511a2194434e83290a86151495c432991a2158c38a8329091e1642194cd5b0cf61a7433a834b254a0ca47ac88d10ca2158c9548959012e23bc4c6929b1b3e25724acc7151ab6158c46882cb1eb20ddc95292b10b22356c46882cb0d3a19444ac80ef0ac61c544c4c10f0b2925664ac929b13114ae666e929b19554ac62c884b71d6603ba954cf27258a135c27952a59eba4a847acc4d51eb14a8e24a83b708814a8666e853514f54a6e33a8677085618fc3f888390c6539b61a18e6ca52b2eec53b813113e54a4e0348227005a03ba948c857105616d2407c80f032d4a2e36783430de54a16266869aa4bf190c92f52738e3a4ae2936c5a10b6949ae1b28f3ca4d313542928e4f09e5497e1df860d0b6949760d68e9aa4af1b2c10a82cb0cd144c635486b09ed316947b44f438d423d0a82dcfe523ba0fbc8ef5057a396478431791eaa04b1c6c35c4f718b4a0f7c2fc4f6d8e564b541804f698c3616fa35dc71b0d753d867b0905b0896415a7b0c45108a644c27aec4cd1eb3158c2764f53837e0e7a4abc64712ad3d4642b87b728553d3e18187bf10c21ad2475c63f11d53d3604b809b053a0a5c3268f2c8f7720bc3dd4f4791b6183c4cf4f43a5521eaa483c8570f6e1eaa466c90703ee07fc4664907917607e448349578c82255a480c42b0c65228e04e80990a7e3d0a446c8a3111a04c44804f43899e14aa79fc02d04153cf638b870e9e770bac14b45e18bc21a6a79ac7f1105e16d2799c29d01be034c1754f2f8b4a1a6a796c01b005a0842795ce0d0c693c9604e809909aa15b42964f218d921fea78fc9b30c8223ba78dc6c906513c662b185949e2f130c2364f1385e24b7a788c4d50a553c1e01d8075281e1742781c0df01a60b9a780c2c103ca089a77dc2bb1dd53be65788ae3077e2b7277ac6a10f6e1fec13983048653190412288670f820ca20f6c1eb03da1a6a778c69b03da4af2777c093054a50b2775c1dd044d3b9e0ac814e9dcb15e42ac4ee183620cd40c34edd8d5a1c0276cc10d1da706b40774ed1871e0b92766c10d1d9706bc0774ec9891612fa763c2b904fa077c12b4ec3820e280a75fc60d19293aee3038601191d21d643a88549d73114422590429d6f412c0ac90309d6701ac2784eaf89321c2a756c10f020241226dccdb907a924de31789369d5314342184dd180b2050a0bdc19f023605ea004c4810c5e0ac407b8451014a1d0c3cb87e1086610d400480151ba205dc1284ea5904a210a751c04b02693a7e317865e9d37026c16180ee8eb710143ad80749d23045c08d90328eb71d6c09a45878b0e0722746c06126653a2e13281d71bad3a1e0e982691bad3a0e38a870a8aa70a9416a85531bad39fe2e2864b0c9a02d273ec2a503a6098c1264e77890a172c1e847458e8a029a73ac0ed01b6089c00f80869c9f124472742ed8c6a0d2c12183388163040c05842e585da03641724e73a5aa1f6a736c35d1cd30bdc19c4e6597d22afc3078bda8b3f167c2db4e618e361bca72fc54309bd051e09081868283051c00e81409cb7187c35c4e599c5e137a72bc4cf25e9394e26784de9ca30414260431d8e360c749464e4f875e0f92726c8271079390e29f8e429c8f18f46f34e43899e139271dc351065938de26684e29c631fc441c86369c5f1a542df4e2d8a86139a715c7c525aa50aa711c779108538862a785149c3b1aa435a4e198fca200a37cc5410d4a1be270ac5a90b4e00da6f7c5391bdd384e26a85269c230d143794e0fa8920dfa706c8390fe1381e36a86750d69381643382f10f820cba6fed4370d6137ee178832e9bcf02540498de69beb1c3c3868339058a126c3354df1a86e1ad26f7c091011e065a6f5c8590d69379e2d086369bbf018c3fa93a104924ea4006821a9ba3025424087f89b97025c08080ee9b9300741054dc58dde1bc42334dc38a8214aa6e0c0590421)) (q (ReplayFast.packedGroup 6 0x3e5e7cb8d3d0c86332a7cbc63f0c7a330a770c54309c927be4f78535137d3aee088810d0b2532462d285f4909f32444274ea582120baa41fcc91205a20fc8174c91a7264392646cc911d76323228fc1290a3d3a2e995814e9b5307441598218959703fc6d44a31899e149a512c1b3028d288629a92ee942b16b401b4979874a112c21849678bce4b423cec1e50f39258617282b9053d246e3858378917b124c2908574913f227c45e8a2503fa28c245ec1f703f2291244fca15144207fc50b4669804204f2333c66701da19a2444c6890d1e1a543cdd2f30e930aec113446587fa115c023847707464c2c9ac87ee8777071493981c2804f175c9824019804e00641dd83f907de44ca1ddc0671f5e0fac7d543558e8e1e0410140e7825a38b2071cea50b05035629081888147375ca328eee804f006401383f907de0fd491b80a31f2e009c0aa812d00ce038c0b38e2d1111028e1f380e701aa130c013801907ea0fbc1fc9236804f0064033835507e20fac80d8f9706aa006409683bb01460f9c07380d5097a01ac27893450a96009a1ddc3eb00ce3f121aac0671f96006403380e320560fa480e42918d320c520e6c11727c504d60d393e280bb045c6cd401980320734035805d01c74c64051c58b1d65017602e840b080a48c202ed2330802490200cc1cd1f2e01ac8be813522ea017405180d5003202ba051d029052201ac72a80670ea24eac232835480bb01ac882811700d245b409690bd007a017483a808f01e6038c3a4874701460294130889f22ce522c0e8873907761c923a4c06b220a045c09690bd269e366c8c18d7706ab462c200919281c701ac83a80f3220a045c034916d025a42f401e80e501c60354012913f030e0c843cd9183034a0acc6cd93290ece08ac216916706aa0dec171826104fa1d248b8479b804a038c0c3832101ca035403583851dc245c4a34874980d201ac8b681d7055a03cc047805d1bae1e6ca3287270e9217441ddc3bb231504d67cb806b220a045c034916d025a073485e80e3004a175415387370f2e4d746cd9183026a22f483a913f1dc2061c8b883211d1522f67cb81cd00d604b485e806922da175439f87b1054e08bc07c80d500325294056413580d6441408b812d217a01a48b685d50e7223cc01e8134913f006456541cd80d6019c7cb900d039a408a1c9c09303ae1c920e6c06700d604b4071802512ce07340c48fb8839b019c0358fad02ae04b44b388bd1f0a362c3a880d5003202bc0568979113e3f1c327806b09e24d144b0817312360d1437983930b1a07327e3c06b00ce119481083fd202d227e9a2889e92f3019c0358fc6917b019c0358fad022e458c7dc819f117a4ef24b3c06b1c8613c42a5855d004f009c4b384f512f14ef6021819102694eee3ae876ca76f1a5427253b380d601a42fc537d87e64df29d8c26d014d4eb62ab881f0ed14eae9988d5d872235729d3c1d104314e9634a84f2a7371efc18253998d3213ca9cbc6b325d60c0a9cac0f9045e0a9c3fc8e8d0e6e000c039539387f20fd41fd924ea72305b409e538f855a4eda43ac8751ba54e363bf87aca717133472f4f979f2e4d940128019028940a607280d505cd3e2681484531f114e261f38626a1d719ec18150e5a1ca102c2069244a1cb490420792429f2f019c0358f971f3243b420290e49f2f3e5c1f783f921d53e5e033938907d63e5a9c4c0671f354e0e3f993a125664ea400593e2a6fb0fb480d53798b4218f42db53778b4a1702805c69509dd3fc68058ff0a6df189c312936d8b4a17129afc2b326514d5e3db8304a6330f9c98c513fa27e064483a50bd80d644140aa90bca68b13345b153418d521bfa98ed37507ad46561a892eca2df0e9c218516381c600940c450fd90ae42d63db8300a01307f43d54f519ea21ada4cdcf7703223eca47ec7b92855235e00a80051b7922e61e188918fca1ce2441c73726860f3a210c64d2575050e32686f2804f4ba40a18891004e108407180d5039603948b7822f05d645e2210c0e301aa072c0128019110644240aa84209123050c01380e301aa019c97481cb1f9510869bb90c282873acc18d9344804f235c9748143093e038c06a806b00d2019c00c80272012072c45c88fd0842266c0fe861f042222448b1500980ce0c6c0e6816c91fb4d9447e499b893e01ac03384210c3e266a448c1fd01aa0394175806720123f5488891b902b20c6c448500981c60354033822f1fae0c6c6d6c1cb1f79251e1d18dac82874d5c18d8142919f01ac27748c9845208ac80448c58f760c02460d46d05ad22e645c9365128d050e0a1889091734d94444458181ce038c03593408287038c9b680d50396050c2c088c51172019c01280191f923e7c9af815726ee42d245cc06902b243f4883823326be44322c0c06b22de16048cb919526be467c98e85cf0466233a2c0c0671f95050e9b680e301aa072c0338019004e08449b7814322d23f2c034822b1192230445c85812212208441481550f6e1f7c181837f05de52420a1c0e301aa072c9b78019004e08440728067004a23149bc936502860bac9bd8f8f02ae3e829bdc22f02b64332462d36511894de607280d500ce009400c822b04524d940a182eb1f4f3e9c0ab8f92a6df0064012916f26ee4dba8b7c06922dd4dde9b28142a6bf039c06a935ea6df) (q (ReplayFast.packedGroup 6 0xce2a73cabf0c262e92a72c60917c1538e34e93b0a49b153c329842b24992ec63238bb0a9c30cec19e809b29b5537e2a58f3ca9bb026404d833ca3131334a195185a31215e48c254db85fa0bfc01b54d98b5207ba96cc33d01364b6262bcc6118ae49bc62252df8d424b7a703c8611c0d50a6a14846ea9af0ae412c52d98e2e0d8496c833d29ab0b14386479f86721e7c34d526190ce4b6c9304ccf999e18fc3208b50999f2e043238ccea9a7353c3208b849997332c31f864116994ef69de851285db168c32982ed1db9534668c864116cd533e6a6864117052dfe5bf863f0c822d3a5bfcb7f0c8e3332a66c6190d79532631f8cb6a82f131c3419416a98f07dc1804b6f8c822dbaa62c64b1ed1505ea0b84e4a9874a9c1054d1d8d861b1c68e54c185ee0dbc19d54bf85ee0dbc19c54bd8ff652ee3ec8380a9731eec0cd50c9838e4322a3ece6d06ba51f2a5bc26d0609332e665864716f952d6389870aa967133427554af9a7a19145be54ad9ba642d693388570d0242d2462c67b11894d5e9ab86b6a95704b427347bb8d421dd43bd92d50daa19fc181459f8f76167aa50c5390329524636794a0955707fc0fe8aaa9a17153ca484a9183fe07f455a4a899512342c29a8a90951314c429c8a88978f4af419d82c304b1290ea558a430a6a2f1aa55c5310a722902a54c69d1be15296251857a96c319045b04dfd8d3a37f2a51c40908060fdc91854a185ee3b62a4fc53f1ca52c160fb8b049983330453785371521330629d8539197d2a3654685370a7229a265cc12d1c85287e29d8a1e951b32e429d8a8c94e329c4660853b152529c629b853914e12eb6a4f8bad0a76290aa4fc5370a7228f2a4ecbaf0a762912a4dc53f099e526602c84e4994f33642998ca6a92f18fc31e8ca4a7b74f6c12c4af183fe2bc2a4ad4950a6214d453a549599aa14e4539549385ee0d02955c6450ff52a960ff81fd154949b6955926ca7b716a49ed548f8f7e523aa48c6530d5a1bfaa47c67b06015236018825895e307dc578548b906a1fd2a44c72b25aa51e2a42c1fd154d2aee0fc8abaa9070bdc18854818fbe1e52a3fce73060951f63ce9162a8f71c2c3288632a8af1aaca2b539ba7361b52a3ac7f1107251d2a3cc1ff060951d62d186530c652c7e320863f163d51ce1a182f706ba0ceaa38d26504f151bea378a630a6e29d2a37c5390a76328aa36c057015d310e621853b14b551ae26a84f2a8d313740c28526a8c71224220545b813e0a82a2bc6010d65514e0fe8af4a89b0dbc3875445875e12442204c878312321aa21c63d0ff551061b68338a87b1b142d0863d286b4aac2db53c5921a4f144ce4deb81ae37aa708c6cf1c2150ce365869aa86312242614b0b8c26181c58552eba5d61adaa14cf27091211c2a12c13d09c937ae0c480db00663c9a3e2c7c50d5237aa730c3471cc1508e34e869f17b95086389870ea83f4dbc2e3541d8572097aa0dc10b010d505e0968302896b12d407754158d461c64379541389ae00daa08c2cf07015026a1986b4876f0edc793540786de1c42789c6c90d423c4aa02d42b25d6374a9e9c495058a097c01a8f2690f74f4c43d540389b200daa00c60915ed4ff608784c2a1fb43f435b4f3d86c23cf29e5c6c3279543ae3fd872b10ae4b5487586b2a7f712549fcd2bf1e4d4fde1a5816f261d4fc63298c94a7df194c67c5357a6ae215a427c4d90d3520fe427883ea7db1a5409553e989b204aa9f3c60d10e94f9607e8afca7c300841084fb987be3ee2730c6a31cc1131626286b6a5c313142c14dfb9bf64b843d553df8b46194c31c53db83be17129ecc4b30b214f5610485c4a7a721646e953d18d3a2f0a9e6c1ab01dd4f2e3fd88571ba54f261a8884ca2631b0c3fd885722614f1e15c82ea9c631a7c71853c58d4238c29e0c1e50582097a9dfc121028938c6362863d1c614ef634183029c0b1b247024e318b4238c29d8d4370d6d2e3e36486c5171d2f9e36186c517cd4eae27c89ae8497018c1255393809604da9bec4d509d94b2604792c8a63303f416d4ee588f23b92982c2af293d16662428598960708c4581402381f6008a872c10d21c94a6608c93bca50b01149d8439380c60e4a78cc3fb26f906060d181809db31a9c9424ebf8c023afa5f7c0f717dd3b260888ec88b0f06bc2c34e3f857a3b6271ac7151e3138862988e2090cb0abc432485b8352216a428c69d10a138ce298929892f311d44bc48bd836622f206ac1b301a938a615f92808cb3042432c4e25820a02ba68dc1af1a350eae08483aa8ba303cc2e84de781221b3404a8e35258a38cc0498e2928863894a5a8e3f0d1e379a89fc717227d147e0d9851e9113179444452ef8e261ae2954c719251923ae32388eaa53f013c94f478d83661e32595c0551655464e389870ca317015c05a51838bae1cba8bec091012637ea46cc9b111b224328bac49701dd45c624d82c501dd379e2eb85fd134923663508de70d8a18ec47687f1011e024c2ec827903ee23626f3c6c50c7619344ce8e0d1bcd45b642c86b2a2cf186435c516385ee0c3289fc3650e1944ce018801d042143961c781c8a17b1a64188507587460f4a814c1050165235e24a82c50cd51cbe46b872e9f8f126c0da87090ae93f160eb92a89f7313542b684ea9f5f15b47094fad8e2a1c3a7d5c0590289) (ReplayFast.packedGroup 6 0x19dc46250b5a16a1aca460c0f9118201daaf3c4750951579634c84ecabc7273c27c8b54abc306e41b18394abbf136427755dd86860cf41cd81ab2b41576e34e853b27954ec634e853b2761394622f8e50abb31c6435c55d788fe11e42439248abab175c2e6921e8e8718fc574424f848e122c27540098c5e0aac240845100120994003800508660934a3287fe80131144132862f055603f42408009014e1d0c3cb87e1049e05cc21a414980be0522ae9c09b012e0a5c45b47b381fa0b5c25488070f6557460d381ccab9f120c98555cd88ee4c2aae5c76111e604daae4c09b058203baae3c47d074e0f3a3adc03d0eb557160d38150ab870e8c1f583c0887f0414244845f015e008421f55bbab761f62518c53f1461570607c8076ab7f19347b4491f81e6247a99ed33d2abd56f629b87faab771f0c178832aab731a5c18846858d920bc434254178f6e1b2417886850ff614bca0b55b78bf256d634b8314ab6719349db85c4ab6317ccaa753d98a8a4f6298cc2ab26314c160d093048c6718f431955af8c9e4f52ad6c64b0b894a1607a92849d93104476445878202161aad3c7132b4d56163269584986f1b0c61b54238d42508aa3bc71925194e0e15b9476a6f701849c1446b84564dea234c46b0dda11a2a5dd39f043921be2eb886f004d52de200804100e93bd63c5873d00e6001410d4271a96e1b441388ef5297552de3fd872b0fb24b54a5b8380a5571a7c95542df85c20b7c07755ab8a661caaad4c5630b25569e38582cb0e1d56960288084ab47199438655a1821e4ffaacfca2125ae50aaacec70d058a535419e959b824e0622707ce0f0d653d3e17881311e9d546e15f8ecc86d30da41b380eea253546caaf50e198ea13d46735011a1c240440aa9128ab330a8414f82df04bd4fce06c93f2ab2f025c04e846eab2b026404e852aab2713bcaa984ec909f5524427559189da563e34c830eab1b0c942868922ab17169c2df5339a672020aac4c697061d561e0da8378ab0b16a410385c0ab074724817822b23ed560610581dd062109de1228276a20344047e1557f85e255ea0fdc1fb0f5530de36486c5186d55f626884e4aaef191c3208c04a3ff19ec9714bf584862fd2471c09901364af2442c885116e01c447151b5836a0cea84dc6cd2aed41fe83f91ff213609a48e0507fa0fe098c1369090a0ff41fc13291b4aaf70d44195557981a6037c1715577aa9253eaabac2b904b555ce21b852897df011c5f7557183be0972ab7c6970b7d55b60d889d49b9300c46e44bf797ee303a898c69d22613f2e7e590c2a3371bf42bc919a9f9744240aa8fcaaad70b0c12f55698c5e093299bd3370105559e1da843eaacb1a542e247b98f720c029e8c6a127a12b6e5cf8adb03ee2ceaab1c311061e55861638226aaa7125c1f24b87aaa62e1aaafc35106fd557621e846695c32b8458484a315d5556eaa4869aa647191c13d5003a0063f5c99191a8aab30bc478d4bf789ea2fdaaabc1f70f55555606c80d706f1554e6a88245187955461f9840d2019552617c9550a0075524801555185f600da25ec48d0979553e164822693cf279c27c8c70a4b71aa492d554da41648bc1929160a72b018c9ca554b8a6e128c2c14c7993f631e46755549846a08a47f25547848e13c2aa2d013241e08bc8f4554189b25502a76d4ed1a0938163508e04987f30fc6285003a3a64c8c80149878246261aa9fd53f23a608cc80143b989ae0ee2aa1c9071ba5550617d869aa9d71acc6e994eaaa7f08c411d8fe490f721ec9a04b5982de0ccc5ac8514aa7b136c22054ad83fe52b2319c5a10c6554ee24a93728c07180c6a355398c1a183c56f55378d523482a9ac6c30d8a33faa99c60f15b152160ff94849afb1c546be4abb95762c82a82d50510cd1c0699e8700aa634d9c401461d8e321872656ccdf0a6632b2a6ac37129aa0ce2930c6c50a664982462c8c50b6d28562d58a148d071a0c2894b9598462e52a97c79d062954b607e84a8aa5713e44fc40a3854a028aa94c0fd05564c4231ac2430ca218d2a93c24304ed4dce04e9372aa4b17fc35c49ab80b226aaa57d4af0c8218f45ba55238a621fea778c6cf1de22f1a946c31b251949b6362926caa431b1c3628d0eaa3f0b148c9551d8d8e1b1468c551b9ce60c0aa8cc49b0e1d12d62b883db09e112be25784b4853701ac14d55178bfe4bbaa8ac107011550f634f943ca87750ec276479f8d9e1e7aa89c61f25dd496e35a925b0e0131e627b8c78aa230b1468b550f89ae50caa86d4810da9542e249927aaa13135c34d5507884a119aa82d2db0a25540e18d86bcaa031e74a7fc30b06711bfe3fd88790dfd4b661b092d8a9fb1b0c3628d50a9f7135434d54f989261102a7bc5a5176151ee2a5947aa9eb1b842e34f2f83be535a703c5a50b852ec61ef85f496b3152c3874511a9be14425a3c4f518ed2c9659286470c7e2d62592cca90c822d1a58fcb1f17622c92651cca30a6e14c46504ca3994614cc66a4df18d4a3cba68ecc670a6e31c265dc6c51a392db670387bf060219fc33d8df096972db431f864116952db665d864716d953cea6887faa9e333f43208b5aa9df1b1c3628cdaa9db33b427a8c7a987f30fc62354eb8d562f8a1bec2d106f92e865e18bb909ea2e8261fc4f5187d3c5e04b809d01a6038478b54e9a9b6)))) (q (q (ReplayFast.packedGroup 6 0x245600d802d0422026c04c89a31272237c48a95d383fa5972802c01b005a084404d80971f023fdc7ec82692ba63f6406f80d3046e0bac80255d381be034c17595d2acbb3ed41928fd2acb7026c04c83430679545ea8b89b8acb3025c04d82972caf23bc4d98245126558ee7be8fd304da3fd2abcc0e101a614f42a084c10839401e4dc809701be034c00d809b005a17fc81282111fb63cec04b8f8501363fe41349579116e08dc803452d89aa14b2afcce4f1ae211b2a70c64b0b7d4ede2a393b72b594f56362863f0a761fea607ca510a72303a9c4c03309b6370cafc8524a3e3311c29c8a5a9a1b1b4c60dc60f23e11bee36586fa94ab295460d853914a5295629a853114a92a2e54585391a19312601b818529c1304629b853b14a92f0e32693d496d70a7c08180ae964716a410395ac8e0315b438542f586a21c04aaf412f85ea04bc1814ad58a721fea467c3512b76557a25bc6e90dbe166a232c4011e6d06f6232963b025a1a2c46781bd02d64d3478641bd837a2f0c25b856121c912de25b88cf12d71a94351868b2cb613ba25bcbc308ca058c25b81532c76366470d8ef3007a045c07c896a919f2f0c232963b09fe058c5ab8d99007a58ec2328bc3037a12dc0a98e1b022e233c7af80fb12d701d439b935d0299233e34584ed09de125c9fe44b7837a2f0c232963b0d160f9c27784ed092e13fc0b184b71b32102c9fe8f5e918f045c0a644ff8d4a1a8c3138f0c896f1a943519388837b1a2c276854b09de125c2b18b231786119446781bd037606fcb1d86a50d1a1bac35186a7096e13fc4b58cf519ee03bcaa1887518220d2c19c82c1062913feb1d8465178606fc0dd81bd119e2c8c34584ed0ac613bc24b854b096e13fc462863d0d4e33f227fd63b08ca2c8c34584ef0d461a9c2bb81530d4a13fc53e8809025e4d740a68e1b2cb6189a25bc6a50d461a9c25b8cf503fa2be225bc4b70d4a1a3437586a7118e07f44b58c4919ee03bc43a834b06a22dac60848c78d1a1bac35388c715aa2bec077887506960d445628b6b84a60ce2591cbc308ca233c0de81bb037e58ec34584ed0ac61a9c5cb86a317d21a2c276854b09de125c34686eb0d4e2f1443a835106962e2418a95c906712c1655e8bd303f22c8a555caab160a2daa578c681060112de57886a50d4e12dc55356458d4a1a8c3104af18d4a1a9c5784e818822189a5e1c465025a2f0c0b34dff8d164d345ab4bc3ac761a94351868b1cc613bc20a862696af1a9435186268ed71a94029821103be083437586e7253e1dac14e4abba686202225bc1fd16ad1196b2b81571bfe595cb1d8bc3119e13e4b2286a50dd61a9c37396590f9e3b0c083808b08ca3a0494a8561096e070c0768abb05be0a8255dc6a50d4e227c0988aba9d031a943538ce315de07f45dc4465820e022c2328e80acb70f7c3105659acae056c0ab8d6a9d033b0c73c44658f9e3b0c6d78e89082e105474084651cf5595e35389f8a8af50dca2b551b8c8a546ab2ac68b0ade13b225bc6e90dbe12dc077565383a20a9c10d5651a6861f8ab27c4111e6d593607d94b6ac9706ecb24c5650b2949b631e926c849f1584467868b049e03bab23c4f519c5158634581af09d912de2b084b693eb339427c89f497871a8c35389fb978627ec0988a7cac8b1a9c44648cf8d16233ab21c6a50d461a2c3388ac0ac831a8c64e563f8d1613bab1ec6a50d462b02b1dc6a50d4e58e467986a30d4e183c68056398d4e2bdab1bc1bd0b35570e02595c2ac6b49ac8d6913eac6706bc79e5631866e1e343cf43b5876a1474793562f930e00dab16ca250a49546e0ff88c4a71b015405a51f183fa23128f7c64d260d475632685c0a36b041c0e2484f909e00da8d6c49b2a3542262b9870e9fe306cc8da4fdfa1123fc47ef5089a11208bc11591c2a11346b411a91d8801347bc8f891d50012422289cc19f034644e2100c0f9054a074c01f8263046a0b549c68200abeb03e411d95f4a2ef03ec8bb562b83ba3702a56c6a90c8a52b2b14c6a70d9a14fc37956278a9e4d02b12c6ed0de20a7297ec3a508664bf41e15623899a13b2b10c31b02d544f624d94b0a0df44f4837561f8c96171aad0c09b058a5682b0ec2b30439460e2429182ac370e3c05e48b980820e9422988b92a3158661348453169954660798076a47f199ca8c866aa3eb0b1412f51ed8e2e0da438749899312164270fce1f23da172c8fa4e1f8b9e173491f4dab9c3e06446d556178042021a437c3eb0746075c242886eac270fac52e513d832244f2560d6172c262c6255acb0f158207fc55a4bdd83ee07e45ee5617ac2e2c343008b12ac2f18243078d38ac2b014ca6156139a8218146a356118c223502b07c9a111e207fc4884355808a09b41aa9284ac1b08bc84555ff807e57fab05c23b00f53bd61178ef4ac134bcc11356078a662a1ab02c1ed04ad580e2828188ac031abc31355ff846a01ca391c0cb0e4557f601d8074abf7150c2cd55f98366061aafbc093012241922a9c1d304c6154aafac2a505b557ce3f5874aabe3014c108820b230f19342df49618d721b84372896105d546168c29186abdf169430c85c0a8a30424a2855ed8222104c04355eb8b9a4c243c788370c291cd600780150e6922264448efb0b891976320865cabd314f42af8526a16b14fc7d748c5a16a) (q (ReplayFast.packedGroup 6 0x3a349bd83cf80260f3a48cc919238a47a4115901292332464119822d1fad24668d482391fc90cfe19f81b10671245e0dd8594922b245448b8f7f04623dea48bc2330476420a48ad09d2c1a3e2a477d53f2a8923a60d9851b031510de2ba843701dd22ae86f88ab1f3a08bc86b48cd824e061a455c8e904623e422fdcfdf119a17ec4558fdf119a17ec7ea48eb844e0c5246fc10b2b49236e55c8aa515ad23367ef8237047208b47f148ab84623f42174c3ff248109ce31f9260801300247a3897704e60384069802d0bfe2254174864d11b6233471b84c1084623ac7b481610d2e558a174c2e91286225448a8099115651cc46f42e986f60ba406f80d3012e026c6b682eb2c490ba671b812d00120dec44a89150d8e1a7406f80d3013a025c04d87cd05d2243c4ae89b311de22ac299842b01421cac84c908f25aa098c18248db9292236c0044915931a228c4bb48eb8b8657c421148e3813a026c04c833d06821bc434c852a84e709cc48748df91de595c46f895c912b192c44a48df813a025c04d80990142423c832842b02e624ba466ce2f1cbd22562a3959684e70024015801b112a25dc13984f9132e04f4716427391c625dc13988a3131a14d44554273801225dc451898d0d8e09cc3de87bf0ef2218470e89bd0cda24cc451898d144222aa139c0df01a600ac00d809b013250ac1828303126607c4177867b11be0cfc17488ef295204f413988cc91b7184c46d48e3912a04c445548bf92462464215892e912f1b1c3648922911b22344a9853112a12236299853712fd221634e94bc8f9b255c4758b4c8c232594299894c801300244dc44378d9a038406e809d013255ca004c8e301c2037404e80990bfe002435e86b925de1b5c37188bf086e1f3418d86108f9b308c3e6461181be03742ff801b0056038497786b90e361b5c45f809b0dca238c643837901a6072404e80990dc610dc09f888d0c222452004c5ff2a06238c06e85ff0012228c26692ef2875002644b80d301be0bac0044611813a026485d90c52162563485f4009912e238c00d802b027e223448a800901a603740e4802d0bfe221410586111e9923a6119823b21a1221600d80d3010a025c04d82971f1a221447488cc922b037406981c9013642da004c3df001123a613482652199238e2ff95d91371237e1a188e291bb0d946ad48b78a722492171c2f12251002600480df01a626e444b88dd05c60bac7a642e391b6225c06980df05c608e411d805f013a025c046801b013600b404c820b116e46e48df9143237a41e48d78227061611f41d383fb01e6172488891bb07a2067c157937491bb1b94a9248b781be034c00d802d05c6082c2fd48978bfe40922fdc233047608e48d3420f8a721b24a5e40098bf6237c10785ff137257642ff88b7204a038406f866b005a089c06e80d3012e00ac00d809b001223dcb1285470392082c0a288dd112e23a247bc64b2b2d002601680df044e038406984c1134e002447b8ff291f70bdc4714009813623ec04e8e1f012e02642e685cb0012452a47dc8fb0b9a172c8e648fba40a173c8e848f78b9e409a473c09b01320bdc19f48df81be034c2ff82eb204a26e22fdc20f0bfe17ec6484897812e026c04c88df11ce173c7fc8fdb112e3e62473c097013602647f08fd11f22225e134899b112d237e7c285cf1ef5237604b809b2c7623747bc82631efd237613282691fa9233604b809b207640dc131903c918740dc2d99042917f038406e809d0132576435c86e32ae51f3633387cc841f083c2ff89b9116f034c00d950326a11f364d3895d013a26f44cb89b3249a2632336c09b013219b2107c09b013222dc107866d86de524a107c8b7041e401c45f85cb0b9e1bd406f80970036026c0168099044e08447e88fe11f6e3dec7f981d304d219b47f393050f9a2192336c6f50e123e8c3368fee917f037c00d809b005a02642ff8999135224ac812893f044e234c108890903fa1eac7da8fd31fa21edc1928231168922de10780df01ba17fc45b88bf135226b4495902506f224fc1a880df003600b411388d304223f9c1168fd8917f22dc10790070bfe173c466860511ba037c06e802d204a0de411388df117e230c7f348cd81be037401689a1134624a48128379127a0d441138fe6916f083c80380df0036026c016809905ee0cfc10988f70b9e22dc47388cd044e3f4245bd0070b9e006c0168213041e181406f802d044e22ec45b81ff1fa123de00d802d0136026417b833f042639b406f80d31332242447481ff044e234c17193331fa119b604c8fb7033e02747f583a708fa14342ad881727420f3c1f68fe8841f083c47b85ff0bf64e942fa45fbaa2e23ea107c09d013214b4a8b820f122a17fc366900701c2037c06e80d3013a026421b86e30a8255e4260866d1e3217ec4a5830b251d245604e80990bfe14f429586950bea23ee07080df0cd923dea8b85ff11ee26e2107d517041e26e247bc0e101ba57642ba46118dca1ae2107c0e1005e4cdc06f80dd01a6027404b801b013600b404c85ff204a524c308928f0dc21b8c37287190cda10dc175829d041e59647fb8ffd20021bf448a46118132026ca4985ff204a0374069801b005a0c6c1089005122a230c49488bf11ee18440fe89170c3a36b2461c01b005a084404d809906a224f447d95d31185) (ReplayFast.packedGroup 6 0x211e07580e9103b17a4335481b84fa0b9a08fc11b0122067408f461780d600240778e9b05460b1c15e903b207240f404981d713c6086c07c93150f1e185c424840d17f6412431789dd208d154615a823308e6125c24584910cc241348249047081a03ec56b85510955197e004865f0def321c820465f85520adc81e90510222123c98f461585921264335455988ee20149d0930a83d315640f49045045a2ae4827800900ce3de48249043074640fc2149297003e197caa7861520a1197e11295468ab340fc0f49045045a2ae4827800900ce10a481b82371efe40f482482bb2a8d07a655c904f020e07a481f8163085240dc11b903d071e258418f41e9a07e2ae4827822d00ce041c0f4904d035e002424b931f207a572481d84291e8d07a681881e90ab217241168c872082414437e854b034a041c82586f70cbe206c77290490826585c93a465f845a3c0481d81e920a2121c64390410dfa207432f84911252411a32fc81d085a08b4780903b012607a48288487190e410437e82b7034a018455c904f0012041c98f903d258e197c4948245208e54a41d79275209107a6116849903d256c22acd051090e08b464390410dfa0adc2a59031034a412c37b85590916273c8244559890e08b464390410dfa0adc55c904f0012041c033931f2b92198442388191dca1564824857708260a5428388c32c3e2ab237bc22d190e041c07480eb03d2089c1ef95e50dee022a57fc78f0fee41d2116d0391572413c0838aff20a23c1c81e8f19075a022c81b83e7045a31e2783cf191572413c118810701163b0c1f3903718f3230caf54affa0722ae48278f07207a08c457f904518f240ec78c8ec31e8f40dc14b826315652bfe78c8ab9209e08c4825904307460fdc2e782a71d8640dc0e88afe9e0f0afc0838f8505d52ae67a39045157241447838fe29e8f10547a34fe7880e410a63cc499020e019c04d925d058a410407782b3035640c4819886d0ece092463c81d1043208a47f1d03f1c5240f27a3c1071e8d278e00485cf0b9a41144f1905098f331e481b48778016003443b4fe183ae087c995886c9fbf414406c847b090a121c2409049208a413482383df258a15749444fdb854a098c16b4fd99b4e368c23b8479208a26648264fd78be21a6a7eacc8720713f4e4de90429fa31fcc959814e9f6f10542f58e7507c93ed604982af27513e2e020904295a708a40e882a7092a411c75c8ad32b8d1df681e823501fa0aac78082d704c640ea32cc385207d07a601681dd206e3e2c0f2801f010e105482781e90b86230c556931f2086013481d81cf0cb20984101877d0f2e40d40d681ab20822194819465983ba079400f8f8b010e105482781e90b86230c32c8aada07640dc81e829704c62ab27c5c10720692ab611b8aac9e0f3c1c81c82a7020e412c821903f02c610a40459037082e074411490492b9a2b4e56987f49e0f2ae482882c90bd2089c00f8f0695733e2c81e8f1915713e2e78c9043090a412c98587f504920eb481b8fb505763e2a7dad039056a175c0e8821e9573041c9a8810720861214010808b20960f9c20b930b20924e8407e8805095212ac22489530af22ae27ccc41701153e2ea238f85871e40fa7bfc2391ef23dca7bdc0fb00ed3de62ff81070796127c20c8f4781163c660b1903e9e0f4a5c81f4eef81fa12aa75cc3f120953a7e32e903901fa21149d0881d090a019470f85c91e023bac81d82c71dde39168208e2f834a40c270fc3f51b5b12141ea46158b96410c46183ed1cee522c30a43b589260ed2643c30b207d31e6214903e968b08c4114822f209e40dc7b9865d0eca412232ec8371ee6197481f483781fa0ad411783f52305196e29092c48c2f02ec2e68231271e1e3c42486170c5e2d1482346178696173400482a717f6196c242847b090e4114824904d00d6185c0eb903b0586091c81a46178b9a08c4153821b0f1e20dc30b92ed10fa1f7c9f587af06fe0b6a5a2c19d168a127c4ee8b039d5a40d24eec49100d617341188e9b2076075c9c78b0326a6098c39b9037208636c44ee8f72968b41242cc9045258a2d14819819f20612d162908b21a09a2b760d3903095af025423a8e44955f40c441aceb7265116665578599106a4c6255cd4f9209916662cc8835847608dc7b9903f206e197621490348b332abc2e583f3055603f423b80651b42369416b8ab907a21fd49d08835103a201430a86170b32198432e952d095614dc955886710f220c472393a906a615449764ab9855603f455782d70b960fcc23b8065001e0f543fa93a1106a207440293a90c2e198432e952d09560d4c2a8853710a52abe2e583f308ee1ebc4f8d3a107a9279e1fc904a939f19847728819108d26f62eb83a3090a0f5a0bdc86d28ce05ea4d4c9a9203a0fd491b49a987d20fbc81549658d8a25924d3cc791347279c27d84f513e1268627c8ce2933741bc85c499989d24bca4cbd1070af2442a4bfc15902b642a219fc345067d25de4e78a2b02622c824b2c6c70d92307a4abceb921d1254e4a990ef08a641224a9c4570896411a4a1c0fb155e250a287c6a50a1d254601083e4929b03cc783494b80aa05124a4c6a50d4e5904639860f15b9200e40193670865250e22595e6927b06f47b249399e023bec14f4933863e0c3a497c45f288924a61588e9e9247))) (q (ReplayFast.packedGroup 6 0x2aba4b0c48520960aac1fb83f912c240ec049892320722d148c14923a0960fe4185904120623adc0d2892292c30aac1fb89611e022d1481c496187f2460c5fd481d8bce19aa0dbc1b7209500668278c79207a40d4247806f03d2043c7b98019045e40e416485e92525006682583f7091e00644b0903b0e6e2cd481c82c9103925860f48f73118606de2029042803307a47b9806f2b4201ac00c90451d6e01ec0db95c7208e235c2e4896087ab12fc2a284c2817f3adc818800907ee40f455c904900de01b45648387208a0fec05f80bb1fa226f41ea80690b9e40e26efcf8520692b267b990311d6e0fdc81e82bb20720af48208233057e41442e680bb159126f603780f11572412400483f7207a26f4828838701de41142448ddf074e411a73bd3432b8d38a64ea90329bbf0fec73b4d9b804a00b400d802f013a0024823904f08fa41142f3841125f53206184903e8e6b175c5a28ddf0e6a0f5a012c0252bbd2da6245904890e3049c0948fd69093010455c89430952411c22492b081930cd481d4025a062032408a802508e6125c248848b209a411c82481a7012a2ae49c24025803a32044249049004a506c7b94025804a40f41fb803319020f942e480c920963adc5b492b30e7a3bd481c85eb209e103cb054025909241240198c8107ca0094015806f10e204441c389bd1fbd21260198c8107ca17240648ab92096211c7b98d9b16d23adc205903d0ece4acc42482490e7a40e403a8005043d366e5b492b31d6e1cf47484c8199024acc39e88471ee6366c81c8849207a0fdc71490491d6e3a461fb819c9c53104475b904f290e410a424c03100de21c415d88489b37211c7b98c8125661cf43b3824907ce032464d8d9b207a02fc4384d9b87ce03246448233209e104475b819d209132266448076993708bc6aa8c89800a0862640d03503d23dcc5b4d031022a3adc0a64871a0620184064811500662da415f82bb057a0ae48289039208240ec0d2809310e24ea455c90491902104482785cd1f8a092420987671ee63adc6cd4c8187ca1724952932b1f892da6012802b00de03bc4eec10d2069212671490510be6089a393cf8b02911bde6bb903e8193032437b89dd20a105460a892b52b8d1bde06482a300621c9c12f903b055e1bda393c02b054600940648033003a00c46d38da329b61364113826b8bde1a6a0c0d30f0f3a0d02064c025005640e415982a7208240f40648e3f2069032681c82b520a212548238499208a0e9c24d904d055a40ec153903d0566410406480c305460454018825904be09f41908335206e40cc0e881810eda1c9c01f826a90070f9c2bc8479100e3bba398c05f0af211e455c87f91002218c5b4844924fa141406845519b4e368c4cc904d209615e482881e5207600d400f855107ca0f9c8218555258a1354979455588f6127c823895316d218bc1d288028aa3414481d82b101262ae406d849107b6411c3178551010e3dca2a8c57908f6017c2058c8911a2365c64d8c8109561554398421b8b9a0ad4119821b0f1e201c42485509d171884560904e9c5311ec242848120924114823809d070d36a615f80ef05d6126c9354da588f60adc9d4406380c640ec04987371c8a1fe26aac22f2b812da655c849f208e254c23a84a6804f40e40e89045004e1e3c3fb8fd2937b0afc9ff4659a06a26f481c8659168a40f24dec041074612141f585c907a21fdc3a0886f207a03e475b807490df2da481a46598b9207a47b99039056a1964115903f206e3b4413e903b03ae410c10f939f1379196681c903f25020ae481d886f2085110e22181a9208240d432c8d5488870fd455c848500ca0ac404984430eae4acc3fb9031079e57126d0c2b12ad124e62e48da120720aec17582e7068e24e43268621063240fa6d0c5c90bae414424d8d85857e19aa63cd03f1c5240d25fdcf0120712b26745961c958709247e24a19a0960ff4821422d8816412a0ced4b7208501be50c904900de11e482681af206901be81a8a1920922ae40379039033a08b40d581ad1ee640c48198e91208202441598eb71d192ae607d826a955b0fa460e4a1984d6286482081ad206928668188eb7033a053c037903901d21d9c1248a19045e40f4551d03f250240d250cc06f20720674074935f1b521fb407c9037207640f413e8d8493c707b412f49c78e6e230e75b807a87ef03e4135d03503d23dca0f3c2ab05b506ee07c95fe80df211c037411f8bd6089a037d0311ee63adc81a81ad208206bc82681ab206601bc1fb90510fa6121c15b8767023e10b407c88c280df40d40d69041035640cc0378da11b4a079c0ee81e5206e40ec1a08325138e06ec0dc8ac914322b0c29c819b0ef61de436a87dd04d62a8ca08829680df211c7b98eb700dd273e02982110b4a57c2423c1e9206901be0ce80e91ee601bc77582271e0240dc423903b046a414404982b1207a40c44f18d61209240d47ec80fb03563a44746406fa062273c82785e920a217ac822848500de3dca4f1cf73207e08d481e838f206901be82290510b9206740a787690fee0f541eb806f001e004c74689dd856e1bda4e7cf7301ae03a411d903f207a49fc81a43f781d2089c2f4904f2b6241142e4819d20960fdc818814f0ed21fdc4b0d0752085211e81b8239108e413a494c7690fee0f52461d3832079) (q (ReplayFast.packedGroup 6 0x413c2f584111ae102f6011904900d201bc05e904d091a5724077903b0012006422e40bd908e3dcc4f3847d012a008c824806900c60fdc4238f73017a006482882ab15ba0d640a485c9007e3bac81b40bd80c6211c7b9806f001203bc24790510b960aac56e8868804701a403182cf108e3dcc0378023209e002411d840d01de072c49b90450b32414424d8495209a411c56e903102a2571c00187f70e8202f20e5c8471ee6413c20680630476072c82283dd15bd072e2e48473108e3dcc206806304760fdc037859920a2125482393710fea4e843fb87b1100a1d04777960b0aee40d40a981cb06f657d416e903b017f09843ce402380c6211c7b9806f1b4e368c05f904508ee086c2e485e90bca414415582b5057208d481b903f1d3e0c2c3309041061240c437e869b034a41340119047092614749b942b9908e3dcc7c580bc856b211c7b987372686387a10dc0bf208a018c16788471ee601bc7759037007e08d405e873f0f621df41138bfb252502fe2f585510bd601bc24c929280c7211c7b9903d017e413c221821b2092018c81c82bb0bd62662031c21b209240f4221806b00de0ae4031847b08ea414482382bf013a03ba031c623056a40ec1568093108e3dcc10d9049157240f4031805f0aaa4ea2311d03f207a30b472242b9856a40ec0eb82ad108e3dcc10d9049157240f4221805f01da11cc24b849109324134823905115ba024ca1694650cb90ad64238f73056a08ac40d42b58436412455c903d088601ac031806f0c464c9415c8473092e124424c9037209a411c828809526120ad412486f68c47086c8248ab9207a110c0358063017e413c037903b01260ab49c793eb0492197c31180ef08e6125c82686f7a58640c2311d03b013a234c31190468cbf40ec0498ab9108e3dcc02f82bf057a41448208e451b49188e2f3845da0a218bc46a42b9857240f210dd03d00de02fc82784430916117481c821b00d64c9481d81d70032414403182eb05ca0af413090411f8a1e1c3c593b910323684432904720664144962865b0a0a216c826445d857617ac949421b817e413c221848b08220064828806f00d64c9481d83d51d921124031821b08ba411c82184810c5e0e9421985550ff9110e82280bf08860064828848500c6211c7b986f72082412c8219031074606941eb92b51dcd110e822904908ee211c7b983f51572110c031805f1bbe188c81d82eb057a410472289f11f69188e0379331264915569f58fc4888703b4551421b9b4e368c6ae903e817b0fd47bd4063843640e42e480bf209e377c05e90510bae41140318e4f08864124764848b05ca0f546cf44439bbe4f1c05f904f1bbe02f4828821b2072175c82285c900c6393c82388471ee640ec82183878c5e127c24080410802254c97e85b10c45018e1f3821b207202fc8278ddf017a414415a84112092410c1c3806f00d64c9481d88471ee601048248ab9043640e423d8443013a03bc15e8eb700c601d2221d04908f62ae44238f7300de411c4a98555074a18bc2bb8433206a1ff40e593dd02a652da1c3c4970922413482380950567410c82583e7108e3dcc56e8730853708ac0e8803f1ef6080c3c1873e8437172415d8efb1e02086c8248d6105ce0d1c14f864d25d23a2a10dc5c9017e413c780903b00de086c82882bb25260a6c82288471ee6110c49c904c84370aec94980e100d236a433340bf908e3dcc00480bf0b9227fc10d9039168a3bec6449037007e0a6c82285cb07f6414403b84950e6e39dc823429b8576211c7b9899916d1086e05f800900de17342e79051208a0afc14d40bfa07e086c05f80e528bd02fe4238f7300d240e411980bf20820acc557421b908e3dcc10d8233207221bc81f421b98f2414400488471ee601bc1c3903904364c94077903b15924e3c9a9873711850e1e1c3800900de4c7c23983e3208a26f48248489091a197c823904d108e3dcc04a83fb15ba02fc1ac49bd908e3dcc1fd904303d201043fb87411ef50e1e00488471ee601bc4de9039168a0aec77d903719122b5c822838713324122644c847017e3dca56bc8471ee60fec01f84731b7126f663c90510012211c037821b264a03bc81d8ac9271e4d4c39b88471ee6230e7f3884711863dca10dc2b50012211c7b9806f01da11cc4de8ad3208a0e1c24b849120924134823840d15ae086c0d181a903ae40cc820903b066a3b1c0e8903695a70fec39749bd908e3dcca5d89bc93ff211c7b98233047240e477d903692a3021c73a8950903740f481b82b98572206a32ec2e704c236820f4c47707d227fa013d045207207a481b8ad3004e41420f4c2a7157219748288495208e3ae481a81e91ee6571c3fa87f704921d046444bfba0a21254823849b209a3ae41d3809500ca2ae423981e520760a9456e933e926f40f41fb849909224144823822703ba079481b903b046e24da4ccc14f209a11e455c8efb206e00fc4cc84990aa2413c206823900ee1d0440384ab0af2412a2a8c551023d26664ee806f2525053e0378497029e0aec4ee9292829f369c6d1903d133240c475b8e910e6e4d7411382c7029e06948204b4580de277498f4b35880a412a4a1c2a727ba4fac64d4803a0860104205822f1286411c3a088070e6e4d74205822f1c9e410c401904d20623b9c066819f109240ca557d031034a) (ReplayFast.packedGroup 6 0x1cdc3a09353100e018c822883720a21c241bc87ed0191018e0019031206a3ab40d3904d033e40cc01188471ee6018c424904280c7000c81a8a191d5900be00190351d5a03c44238f73045a01ea013c019207a40c442393951ee50096818800301e2211c7b980c12651008e00188471ee608bc0124007a082001c81c90430006008c012c9dd2079008e01180912066025482380932076002c81881a500062c0c1679031000603c44238f73093e1004089802f26864d749f18153004a1cfc3a087b1100e009c827823b1dde0b6c2bb837b038d009e0f2800301b23c0408f8026804b000c06c88471ee600946d88235209e3c0481b92cf004d00be4238f730802000c06d8da71b461cdc4008db1209e3c0481f85e506121a6ca9685230892559a011d031034a000c07880d9108e3dcc02f87f927521cdc9d08023003240f482180251b6208d48279037259e3bac013d0450b9207a2011cb03000500664ee8002800f40c482081a5000603c44238f7300be001c9af822f207a044482480190ff21cdc0ce401980060444824903101e2211c7b9800b27c64acc821873d296d001e4238eb71ee5000e0019045000e006424b8b20803300648248003208a01ac4238f7300c6008c81c822f07ee01bc01390411d3640ec01785c9271e4d4c39b904b1d6e2c5a017c0192092000c82288471ee6018c0119039045e0fdc8258eb70816200c03d40279c5e001e00c9049000e018c0119039054e211c7b9822f07ee410c0208401004a052439b800d144d009602084011ef500660038003208a01ac031802320720a9c4238f7307ee017c037848b004a006400480ef058a40ec049802702a24ea2013c02500064114035848b00de006400480ef05963912012c003208a122c03588471ee6018c0119039045e01bc0398e451d3640ec01288730ff900960178003208a122c01285c907ca0e84013904720a201bc03580731c8a3a6c81d862f000e0c9c2194025804e411c8288003208a122c037806b005e01cc7228e9b207618bc011903903ae001c03182a7108e3dcc1178025271e1e1c9dc936704a20c8425f8449086a14140bb8e2880e7018c0119039054e0fdc0139047012a211c7b98007045e06dc393402f804e411c04a905100064114245800700c6008c81c82a7108e3dcc11783f700de0f9c20889430e4e413c3d788450b9a185c0f3866106a64102013d05100c6008c81c82a7108e3dcc11783f7004e2abc820402780064114245800700d6211c7b98063004640e4117806f1d36185c81d904f0822393c2e4938f20864d4c0208737166a3552003c003208a01ac031802320720a9c4238f73045e0fdc0378473155e3adc8208e9b2076001c8248027005e41442409043208e0104727807308221cdc82793530b9a4e3a003c007209a018c0119039054e0fdc4238f73045e2abc8208003208a01ac23d847520a2411c04e8bf8805f01bc001904500d6009c8288481208e3f7c9ad4027800e4134031802320720a9c1fb88471ee608bc5579041000641140358d9b17f1001e031802320720a9c1fb88471ee608bc557904100064114035806f08f2121c23f904920a2411c165935a8007001c0668002800f008c81c80072092009c03182a7108e3dcc11783f713ce1cba013c5d70b9e00648284003800e41241e58063004640e415388471ee608bc1fb9031004e17240179051003217fc00483fb15a6120c826800320822fe480593b2800708bcb0e878b26a64acc39b92a500063552017c063004640e415383f7005d009e031802320720a9c1fb802720a200be2428734804f001c8248063004640e415388471ee608bc1fb80190b9e0fec434904711ae40ec9c79353138d001e1e58063004640e415388471ee608bc1fb806f106e009c1fa847720a21cbc2e480072076026c16280ef2062086c43f802e8437069482081a70cde413205ec51b031100be02f8b10800f008c81c81d708ee211c7b983f500c6008c81c82a7045e08643c793530e6e35540038d788047211c7b9806307ee008c15182c920a20b0481d802f209202f4822847b0126248c81f40bd817a00bc8248023058240ec1649051108e3dcc10d85eb2086393c1c39046843702f4031802f2092211c7b9904f0476103456f40bd80460b248288063005e4124160903b01260b1c82082a304360f9c23d83f7108e3dcc05e88471f163dca10dc8471ee6018c01182a3058240ec0179049012608ec82782b304364112159c8471ee617ac159814f2099086e423802f0796106a017c0230592414403188471ee600bc10d823b209e40fc20890452096410c32c896084370a8c1649051058240ec1639041108e3dcc1fb83e70126017c821804100ee1cdc39f87b105b640d41bd9031034a1fe42438d1b2099072e01f823500ee1cfc3d88fda82a34f740a8402f80c600bc82788471ee608ec821840715bd05466d89042805f369c6d1802f208a17ac6b883b319025422017c8471ee600bc01182c920a2018c4b0903e817b38bc0a4402f80460b24828848500c60fdc4238f730b92410c02083a307de36f44238f73207e410c32c904a804701a403183f7108e3dcc02f806f004641249ad9047012a00bc82280bd08fa0e9c11d8235003240dc81f90511dd60c2c15585c9208240c40d2931c805f008c824806900de122c077802f0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41aa6e0c667228244ec3158be5109a30ca226cdc1089a25347d987b99f7e18ac5f2862b1bbe317c3dc8c32889b11347ba8f811efa377e192862b18651136829906120e241ac836862b0899370683b894d1f9d27de68d8a25119a27dc18f8167262e13ba6ded49f1b4a1bc437586dd0dca1bbcb0f829308e131d6a628da493ef233441748718de21bbc20884668e4f4df42b5855d0a960d142f6949f09aa1bc4aca83470b0221c427789f71e220ebc63a869708821c9c6d2ccf319c718f467e4c759c9e1b9494685ed09aa1b743808df1069633cc6d2863d19324f9c6a649f78ade15ac2ae85ed09aa1bac36e8521119a289c1d895530b4a1c04aaa84c31b8a3e5a438d37d0ade13541a283470dd61b7437289f7119a061c2778a270762554c43885e306221ae418f49f7a6fa1574a4f84d5068e1bc43728f1113ee36f435c86191c9e13ba4fbc34726fa15740e3949f13ee338c31e8c7499c705045f2943f218531d60a09295218527de4fb8ce309ee31cc31e8c7499c7338c31e8ce693ef27cc31e89f69b7b071c18f89a722fd36e6805909a989b03d40ba4c4b9896194c6264da983e21712643cdf1105d1f163e2957e8e031bac36e8fd7062917b626a86f10dd61b942b687010e1e321c1ba8525092a17b42794da78aba4df22f6c5ed0cd536966a7863d1a85368e2d286249b430c7c4174d9b89ce35e69b28c78991b135437884df1919357e58c8abf159e501458d4d5d8b02426a675d28d13f1326e9518524991b18fc67e4c898c7e2f92643c4d50ada3ebc387943303622332640c68d0d261a644f146698ae23aba295c6690a5531e609c813b006d21ce0878872908f1ab4423432785f60c9a616c43d271109de320827697f7043cb0d4b6d835e357a5b4c47b2a592d1629c8196966b11f48b74b218222216a556c47715592c5e2bb81e48c2b17cc30a4b1181f245da585c0f32bf92c0e01d951895e312247284add82ae574256bc0692b912b4e18b95e092b315144ac4ac98e324f6237bc7150ded2ae604795f686e30dc4ace4aaf868e5662551c6a116d929f61b3951094b71504aae4a278d9a53ea50cc34325b1256638e895893ff4eb40e649f18d3a1a845e7417d82fa4eec94c49e7820202ba4eec05925cd271e15d8ecc937b527c0a048df82c2237a4d4c5450b361b84233499983623a6a05ec1b3024202f237ec521116105e60d486fd02f101ee03d89a907f20fc41f5901a80f701ec4cc840507fa40824ccd2310816405a03dc07b246525862a2864b0966119a262c4f9098a4bc2413c69d0e5637f4413867724bd250e2d886208d071c5c34146b18d3a2b5233ecdfd0d6219f494849398fee07a249bcf01067120ee2d2931b107617d20f7c22303dd248e12a92bc920f151437d48d58a6a05cca8248d38b4a56b2461c3df2965224634e93ca90ff193c70841438d4a050a439c48f004921be6ad802511a101ee03d9240897f262425f859083c7078c2dc8dc090d334840b98a9e90cb351c3298d4c90b7123c261484982c6022a423c5a30ca6177213dc0a10a76499413d48458b5a097a41bc4cf0aba13b241ac713251920be1878311058e5822341c6830e1d206e1ae881985ee0c3a401c69d287120061b086831e7908b6983822d2a9256023fec1fd0b6d1fe62b6937c8f730bc43dc40a5808e0f04af980a48b6f1a843f886d5105e1efc2db478b8c8a07fc41587b70b6f2bc42db47839c3a1e0c430477d86a21aa43be933d25c51e0e3ef955e8efb152c709816f119d1d6e4838e1c8e6b14dca5247098e1244f2398c13114b51cbe0db85af25a64ae2393c6a52b5e426a37bc5670d83198c38546018c021aac9eb46838e2e0e641cb91ad0e190cae97688790f862044341832a8cd3061c0c681b30a49198680d84512031197e7b0912e8cbb09b413291b08cb30404059462388e2150479384688c2f1c749454603847216cc03c88910789179608c875a8b6b11fc75445ab81a603740e445998e5619f42da4555824a504a2a8c5bf0b4e50a2291c6430c7e34fa28ed62d1e2111767118a20888701547124435824206ac0c443f782020ece02a80ae800f001c1d9860d16150ece3018d40870f014c04443599c2a170a1a9c6a124e10c9e736830d86ba3c0418a42dd8cfa499a16dc5a50c36170a15cc6e308e10ad626b83e109dd0ace37286f12c9509462d583e10be908b602c805302d507960f2953684374854901832522bd079e327829705421bc41a293d308d907961948d08836f00cc334419d94f604c45e04177813a124c76540198032427484082632125054654e813117d1053e37086ef072d044e65b86431a21032680880c9215a056c7d440c982b2055c7ca407b9352100481140738c8e028429d947080df19342e2406394fa14e4675402f820a02b2013c697061900961658ed2804704840c440198032480413491c2803309b413291b6800f323475f8c9c800740d4001810d207a001c1549041054e3f52003c00313ba001c00c9039019a40c400180f1108e3dcc81e822f106900660018b03003241144238f7308f211ec82690510be6053a00cc00308ee2c0a003c0192072321c0034019908e3dcc75b8023000603c400c903d004a0dec3608023005d009600c903d0046001c818800301b2211c7b9806f004a009c0cf81a72066413481a8ead005e) (ReplayFast.packedGroup 6 0x158c38788d11afa38d41ba89891d6613b4278834b2b4212644398dcb26b6006c004866b0c2a17242f383df217a2fec043829703e20a0c125884d1f76453c11788ba849744e408c84a9029a3ec482e911d222a00f41178191049512a63b387692566092440f873d095217547e28ffe895347e43dc91f2850747648ae912124020ab47f0406981ca1b949468c1913ee00141a38d0300d2152caaf87d90fae1f0c92c919509522a740b98cde80d330644fb8d0306a20d1c1a280e5056601a4372928d000a1bc42c8898909da13c494e84d7091621a41418cdf02e6233c5f448698dca4a3454e86e50de21644278848b09da135c94e898906a20acc141c6a9050635c417a87270ca2002407785ff044a17da393c37f2892374a141c6e5251a1bbc1ef898f1582383a0e1c1c30ac60a0c681462b93b216fa2c0c2430b01113631f8bb2850730644fb80e503861b94946854b000a0d44171837f0fb21f5c3b9925925da11320e1c345000a0394159818b0dca4a3460c89f7068e1bc437785911312165475984ed09e24a74245828303860d44171837f0fb21f6c3b98859089a374ca73898f1cc911365e78a2114950a0e26c81530e1e23441ba886f1b96006c00481450cd6185400183df0bce021c8598f9d215e0bac455891e83872a7c5f582f106061ef43bc862a81cb306400283470de21b94141938b089a1c9c0e1854b0ac629fc5e280e519c11c9e434856313fa29fc0988bc4889b27dc60c8283271611344fd88690a961c9a434c3470de21b940e1444d983227dc1a3800505064e2c37886e5089a152c0e1c595038606b4af28932889b0b8c51f8351089a2f3c99e92ec889b0d440b98a210ee249643e0844c8c5728846904283a7160a0a1bcc02b02790a0e00286e50dba1bac37883470c56158c2a58c190506284c4348a9f17d60de46904283983227dc4fc819d050518ae2c885951a365794278862b0385301e619863f180d30b634b93ec98334e2c4424c178cf249ba607c16902da01440a249f7a71627da600d55320152c46946813c93ef0d1c62749d99c2a08242e3498f882216fa3bec8d1059619aa1bcc1310ef90cae0b98535065503960b9877c80d70b2418a406980d201ac07284ef06f20a4248ac4ef2b1e0b1c85e4885868a3052429c41112cd1ee6286847f0aad120624093848f67114423a81748efb14d40ca87750ee24b5496d93bc838726240e185948c57122c1d881ad2bb20c5420885eb07c917b69c581408a4f0aec18a44cb82163e62143c70f1afa21cc71a40059b4e0a1c1a383450bda001426a86f10996149c2a5862b0efa34149e885ed09aa2f146768c190d9229fc29c87fb1042215c6298c1925e2083c7a194ed0ce233ec57d86ab0f1308dc359462b8c561e223d0c6f11ad91e263be82871a0118ae1a3862b189e1df63788e528c5718ac5ea862b0de2135426585270a960d14002864906a2214c5d68539184628fa324cd6d171118ae37883450c56192429c85370efa29446118a4e8c931bc426a84cb0a4e152c3248727a67a4652324c345184918ae26a86f10996149c002854b10a60d442b5c6f1068a35b460a44cb868a00140b7937d0a9628942b5869d0c56192439384cb1c863052393c347068a0014143937d144a15ac315816f0a96192434e86c30ff621e49a086a909aa13bc72194a9187e0f7c6254649868e0d1437887270a721e243248e43188d1e267218bb88c9319248ca89d92afd1c9e3938e4323e11c9e3938e43147d1c9e3be86499c86303a315c34526fa28942f6862b0c92390c53f46498a72390c676462b868a4df451285ed0c56390c60c462b868a4df451283470bda18ac7218c528c570d142f6937d144a18ac7218bc48c571b2400283450bda15ac7a181f102de3814121937d144a390c53f869d10861de40cb8885013e160616782968ad70d149be8a25050e17b42b58e431a0915ae1a2937d144a152c0b78287068e00142b544cb86a21b0c43384cb0f8219ecabd456b9c861b0c9e880630ff6219c43c87c1182e12a66288351089b47fcabd4437980214e4527415182a22842147c5370a762a3a143c3450bda0d1c1a286e50de20a1a144c697105d0a1e6b6928d13f2067460a8d03189e0a0e1718bc0800b1b94a4f8727000a396c6d24005800a527c6468caa83771bbc7b440058de20d14616872726fa15742f6949f191a0d1c37586ef04c231d414186210cce0a242e2844d08ce11c445e8287051e02a4055855d0ade072434b85b10bfe0f9c2b584d52b2a160421b8db91c2a0a8c20a8115025604b40a08153000a06ec6af917b046a3f3a0ddc62b0c9205343b492b3100e1cf42548ffb037647f2254c47b16d212a45888ff48c933e9488b911b046a11ec3d9462b83a618ac12686490f4100167de8b11000a053487d40058ec24acc9dc873d00ea001402091c7236218ac126444d89aa104427742898dd61bc41a28c2d26fa15742f684d52b2a08242dc8d5c85071bac1a38345293e17b49be855d0ade1c9c63a86f1191a1354aca86dd0dde09846de8d1b13ee3c4422f8da50b8e16fc0f8828904120a0c34b866707ce321c18f81530b0213bc70a8789022a11341a5830b1b82377c3dc894d122a263c82f905520ba18ac9e7498f829a263c95990872116420c39e8db08f731ee47e74ddf9bbe1ee48004ddf929a)) (q (ReplayFast.packedGroup 6 0x43cc924804b074a0f1216bc0fd05b20b5c5cb860917d230e49e48d52847f1f14607823f172e1e4435587d50bbd3066277900b0d221a644274c0f9c0218245cb423f847e3802600c1dd169a014c11380d926a2558418b8b95119e24525fdc2d117052f3e049808f012a423a5dcc4d309c9290e1d18a42909f54244274b4d83ba014c9aa8a1288f711ec2f781dd169a55845dc816117292ee623d8b4d03ba55845ca8429221a11ec5a681dd0bde540caf8869509c633e4a008d00972f31746a48c2f27922f825cad5892be12d3623d8a129487019424293a2944b402caf8491f98f2138a23dc47b0aee077448f822701da03a406f88cf00a6143c03382110b72289448a830909ba15d4277950f2805289646784f088f7247c02981dd144a0844aa785b10e92233c20b83e7148610a488390ff21524414887910301fa012c1d1847b1c320f12521d127223e03f452187e7100a11ec8964a43a24a448c52190ac95fb012c1e24a4380960e8c1e24a2583ba247c11385ef119e058448a491f80a6247a4cbc54b132e442226ec6cd09b9287e38a95a289bb1a6c26dc4dd09b600da509c1dd139d247e0ee93548cbf3d8432f8a1f20b117be029935101b23bac0ee891f0bd217bcaf8491f923e233c509491f80a64d4406c8eeb03ba247a50fc4572269247e48f82109427014c9a880d91dd607742f895f093ef0774ab08f0100a627dc10544ab98b654cc631447b88f612aa4fbc3451cd127660928faa850f1c54143498f9f56171231ac6ef0dc218ec1b794bf0c6a1c324c4c057042125ee29b8a1e849b075c156824c92a305648d0434183120d02147c28f14da14e465e491f8c363242485c18509ba04aa467c4151f6e17ac01a895101b2089a466c09b22e10cce0d883331199130e06b80eb098522ce3538d12910b300494e4873a33215e48cf487180ce01f411280ee90df019c028962e90d314ec52e486588f64f92426c70d235a1c3a416d2b50fa5209e08884c28f8b21946a947b9966a4e1cae347b3a94214e471147898a3e289447484e48f071e0c662864716ed1e0e3228643169d181632286431699167e0fe90090c0a167a324c55f1f5918b62a5926e8b030dd4ad1456ba5ea1a54ad6406985f604aa002c6f11ada01a468086e5068a15ac3788d6d000a16046758c150bab04c4acf45818de235b453d40058de235b40028cdc8ad71bc46b68bc08a9b1a7c93641338366062a034c6f11ada04cc03480050ad650ac3de877914f6288466e44a982d2303c01884d9024619c4ab1444fa50a4dfc9d7434d8d3a43aa195c38128121f6433d933480d30d1437880690c91092e38788250a964bc2034c06917aa00145e686e5068e04cc0348a49000a290c0b986c90d3a288422e87710ef61de496d88290fba092c5cb832b065f152cb11432b8a2a15fc2278b94849705cc1bf838106960d3c1a6824b0a964bc427a832a8497588c387824a865714542bf8095089e11d407e890b15f90ace0d690888507041c2834133850604cc5e0424b978a0d44125832a837718343218826826704b437884e7068e313c254812d0d3a01a400286f109ce52542c0813319d206ec2ea817319ae306c57641bb825a1bc42738af7000a01a409684a9065e1bc42738581026633a466e800500d21b940b987b9069606ec107c1fd19e506ee3d587bf10c206ec26386790ce21acc307860919dd06ee3d587b50f824b6c0b98dfb292a20b428b854b0c5a1c3c3e24133800a01a4378812d065e139ca4a84a90d3a04cc790885703761bbc19784a90d92001403486f1025a139ca4a81331e8607c43c185810d3a3c8442b820f0baa05cc66c86ab0f122bb2099c5810266001403486f1025a0cbc273949509521b9413082b303e21eac3da87bd0f7e1edc96d8779104a21843ec81bb06fe0e041a5834d069e1ecc2a5955f0e1e33844bd8afb02e6153427682d3168a05d426384550a2d06ee0348aef03763394410c6ab0c121aca3d9c3810afe03f44b88cdd02e62d143d985148f07186c9bb42b38b021bc4096832f09ce12a403480050f06340c6748cdd06a20aca393c3510e4d1f1667f8cdb02e655fa3c1c4b50de2139c00287452c3e01bc80583b710e11d1667e863f19551606378812d09ce29ea1aac5a500dd0cbe378812d09ce29ec00286f1025a139c66e886909521f14099800500d21bc409684e7292a1a7413081730baa160463b81730f720d343068613065e1eac3de87b70ef220943ec8b452a960e0407a8744865f05cc3dc834d06961e0c17886e506aa1ad433c832f104215f42a5870f1a050cbe3e18811065e213428b435585e2215c42f88610ee61f0c41287df168a0cbcaa5838103a60d522c0c2f10d6e43f442b886103e21dcc3e187df168a0cbc1c0809f0b011f16378812d09ce12a403480050f8a33540b98a748f8b12a400280690de204b4273949510d231c43dc834b0f8a0bc436486e519aa33b4387854b15de184c35b94e310ae1f0c408832f0a2a18b4673486990d21bc409684e700d233a2434c6f1025a139c5a3484d8c5a22ca3dcd5bb06fd1756364820f1e861b5470282cf03e21dec1218297013e2d12254c6f1025a139c44242b38a9e0caa141c6f12955092e5dc854f176d070e2b284ec81cb025c14b4069a7160d1400280e50566062c0a98c190aee1bc437281c300d2) (q (ReplayFast.packedGroup 6 0x317460d8ade95af58dc0774451991e1a7c6898a6118fa2ff464584510ff2320a228cc77142605ccb118d6d0a96151c56b8c6d10864b943bc8813168a114428a4287850e1c2a63ec5390a6a1fe463e4c658c763144632834511651e7e3cf870c9b5703649434c698dca1c3256bcad718ca31a26c6c57101dd35c66b88d8d08a2112c84f4d8da42e115c85046618cc23e2422584571f0d35c6851922308a648626afc5690e1d1b062b886c09abb55b484489d4943f0dd450f4d29850e52d20ecc1d90531344e7ae8c769a0b0a547b24bb9820602ca4b9c973177123364b988cc80fb25cc03e4c1992e6306226ec97309b9136e4b984da8a5725cc295428792e60a1a427c973109d247e4b9891e93bb25cc4ee484d92e621324e3c973138d08b64b9822c933325cc4cc468392e61a0a1acc97306b105de4b981768aab25cc2aa4a1592e62852012c973004933fe4b9955a989325cc6244ced92e63852675c9732c69339e4b991ec99cb25ccad04cdf92e653a216fc97305bd0da64b9836899b325ccaee4cd592e65522257c973095d33164b9925c991b25cc9924c8792e63b32642c9731d3531fe4b98e3e98f325cc6e5424792e6091a5fcc97317f1099e4b9826681df25cc07744b992e612e201bc973006d134e4b984d298eb1514582c9730ac62c12638c5411f5d12fe46885630e2a35f424784be98cb190c6364c5d8c7a3262628c645168514a62af95e92a7a14a247ec13111f9312e1a589f6988f36342944c3f8c9e4aea607c56d24d530063278e608587097c8fa82c30e192e5e18e89e8972b03a406b82e715a52e1694689e8969b05cc0509062960b0a1c4684aef8d56200a56bc643191d284e3618c9f0ff2284a555c55f1d05284e3638c8293ef15b4a1049cf87ee04f40a0812525e9265e088931e8cc319847c1497f87460f02480c63f120125ce9b28972929308a46ba492985ee0d7418a4915a1a23e4c11590cc8df71a9c2a186fa919f0d9418a489f8a921bca439cfa304523e82438c61f2bb121be9a987371aa920062ae92688e0325fc7cf81571f1918ae36395aa817702ec03a45f18a8616422b7c2351fd90cde34d83372c0914ae1a1836129ba2002289c2c3190112de78091628923187c35c86e10dc63962239c61f29ea396a140c5a903ba1702107c051010d02fe5558b0480fb02649e64067844a02fc084945105ce021c00d805100fa019c1f182df037205a205fc225253e01f42f9806d119e381c03380bf0502041c44381ad010e1af400d829501de11cc2458497041d0a5e36f86e90b21083e916920f214a438c895820f24560aac0478117034e4e12140c5f3017e36fc111807d0be201b44678e07052e0a0435e83ed852a3c3214bc07d02d1083e10790a301fa4252107c0f501ee483205fc20f0be617c403e822307c60c3c05f868d02d20a06028886f01a6021a107c22500fa019c083808700360f8c7659590817f36fc99b407d82c20c5c18d807d253e01b44678e0728a20a5414b8019050101f603e80050f3901f618b83ed096e01f494f816100da083c37680bf0c560a0671b8b5a841f0c6c18b830b02c605840a9806d119e083c140879c852b0a54a9c8c8f0c262c3214acc9d2c222c62140c6e1253e1c02107d3c10d221a2c37982810be61c342738e070d32131c19d816f0f1a165424885130f3a21fca22829528de575c46c852b1cca15bc8b4820f15dd15be8c28997218645e40d2811705523a3407e91968a5753b4674919b2309144e31d879d0b2a21fc8cf829528de2e84a76887311221b0c69487fd161112462ca863b09ce1e7443f91a31cca463ca37852b2846210c409919d0a264df4248452b8d8653b47b1449188063be46428c1b18fd0fb625b801b07da124496284ed0ade21c21f6c3ed0616020c1848fd687db12dc185807d003a006c94f816302c201b44678e0700ce1b9c375868d0dd214ac48a829f06724b140c6942907da36ac44f8e791d123a142018948922b4a7c18b879d0dd61b9c380c06d0c575144150452b8dd21a3437586e70c560b04380852b0a4a3fc48ba47018922595456b462b867214aca22937d0aba4a2423844b7a53e058c0b085f300da019c04380d301b2035c06d810b021218ac26c830b09da552499b870102563f5c37386df0dd212dc150870d08e215d445e818504b60fb43c8c1bd1cb918ae04380d300ce088c01b43ed9bba37b40018de92c323762036c05303ba01b404380d91dd618ac46789ce85d30fb41744749a47a49141f4924e8c570774029806d010e034c2878067183117be326829c88f7023c04a9068878b464422b907680db08fc02981dd26aa01b216bc92927c501b60ee85ef047e01b40b088cf122a089a11fc06d0bde05840ee8a132ac22e520a6cb8505a23192036c1dd169a1d2478095612a9e01b438686e100a6089c10586e5053a1b8c38886cb0422037c287806705ae0c2411f8c190826053216bc1dd169a5584029822701be143c0338b95119e306211fc3b50d36169c70a86fd025505362338aca822b0d1419c406d980207745a6954f00a6089c06c9351042216c40a982a301be55843a4847b07ce143c0f8821700da019c10582610c9a30641e58881082627dca818b952be218ac214859d185a4a7408a816f0cb605343b087670fca1ec411f91a5078a0b5c8bd43c5a476) (ReplayFast.packedGroup 6 0x29a429d8cb29ca31c74a254ca18a6a3282717c53114cd380651f853b175132a653c853b195132be29d8a94994b1b8c5a24b7394f614e46744b51995614ec53d48c1854e2302572d445083d27ce6528a76921734bc27c8a0a85ff0bfc48549a1934227ca53fcb510a6e2dca50dca7f0a7632ba4bdc97b15ca14e450d4da181b207120bcc48702f134fe3208d3e95af14f456b4d499cee0a626a2c101053931ae636853b14c12d0628e8e42967b31ac59e863f168131ae320864718d534b632788b294db34b4b038a6c9a5b14ec29a8cb69993157c1998fac940b13ec27a8a0487f7554480783fb24392a0e082946c94d32a0c2998a68996714d46594c9b8d4a192c48349598d921b1461943699ab6158c4ac8368965f1b243628b2e916322c43854c91ab360c5256bc6950abe326c55542279e02089a467ce512635183e16f81c1068e0e6a226c44d17c9181e01b8ced2a1108fe11f860729ca2afa035cb4500d61c32303cad729ce08fe11f86cb0c1e1a9435785ff0c0e13346b68eb725961bb495386970b4a39cc3658da1119e553c89f4b479ab623441ba84b50cd51df63be8d5a8c0f3a7c3038ad78c1e17fc551c5a507be4c6c1118e072be2107a506c4d92b25181e5068606919f1b2c4678da0941b08fc365860f0d4a1694aa08a0d099a16942ff8e070b7e47bc5514a0d801208fc30785ff0b4a16fc3768a0d160a289e5a38ce8941b183c2ff85a50b7e538411f86ed097e183c2ff85a51c0e07c451348eb8c9a49ca41dcd97288a2b5a35aca0d0c82274a304d52b19d108fe35a938b15ee182411f8cf88c274a742df423f95ee184c35a860f18ee17fc1ef823f19224c6c2588f0a84cf0e642ca82670b351d6e571853b14391ad641d860f1d5e23ac2ff8e010c1234b435a84f91d6e282471781611c6d1ad6700883b0c1235243548d2d0c1e3abc47586af0d3a17fc35a8857199201b47178e83063e1d6c71b4cc99a8a1b14b0f85c7199218ecade4e019d5e23ac3078ebf1d06272470084f9160d3806307883b11d63abc75c806d1c020d2c2ff84cd2b6a4b2a741c1611ce61bb42734e2f80da1a947418d63217a5852475c83b0c0e183c75785ff1d723b1c475475b83e220ec30785ff00b21d6c7178e6d06ba513cada91868eb701640f8860f0bfe20ec700834b2b6a16fc326944f1cda1d6a475c6a5099a38dc6118d6308464a9c3cc8b131d1623aa763ceb31ce53afe75c860f10763abc75f86a5099a38dc6b18799105d3afe0048e8304593ae630785ff1d5e3ade2e38eb38dda35b23adcabf16361d6c5674e838bfe193474185be9d5f20ec74f4e019636380492d4e8d99aa0c4215dc03300424c1c3268e8c844f089c15d82989d5b1aac6a44e9f95ee182467c4e9b8d562dea717c609185e2f843ad8d489b7b494c5594b1381b203b426046078c0e2b7c3048c948c0f184c3038b129077183c74d883b047f16942ff83df263608fc2e1483b9076183c2ff8d1d8b4a461a41dc60f0b4a3ab46e4930710761334551c6a5001217fc2df86d90dda36f241dc83b1d5a1abc4d381f129ce183c2d28a278bfe16fca70863b15463abc68e483b8c1e3a7c37685ff1ada20ec7568e9f0c1e1694a7381f10c9618ec34e85ff144e17dca58831505de0bdc61b830125aa38bc757c61315ed289e75680091d3e183c2d294e703e2192c377863b0d5e1e7451394ed045a1b0c184830b067251bc7a18bf6944f183c32594e70d4a07c431d8eaf144e328c5514eafa9ce183c325863b0d3a0bbc17b8c3728de3db241dc3e3107613c2756c5ff1c0e183a74fce9f0c1d3aa627a8ce89d3717fc3078ea91d36531426093f329ed3aa6245848f19213a7e2d285ff0b7d3a6e2ff84bb0b4a5382745cd6d0a7e3a2c2764e91836a15d2746c0090bfe33b42df4e8b836a50ea741c5ff050139dea36829c9ceb335476c4e738bfe562c00485bf1cd31a542d4891e85031a5c1404e6182d60a0c0b44e5b8b4e221272cccd5006e213c26c80cb02550a06ab182810621072606d80eb0391357e1bb8d5e9ca718fc21594749ca301b420f493785ee24da727c53d0de524de49b8314994b14ec6524c298d9230a2722ca310926147271fc16902da0144a0d4e35837e57ea28ec4cf0a7e1472717cd1d0e5538a606b80db0ae9389617b835d2a5e39b2711c6a70d36387e36d84e484e705cc139423f847e107270ec37501dd0dae1b5836d01dd386605594289c2b001414f4d9b8a8e137c2a384d11b35384e14c8989053918ae9ea862b14e536f64ee84e48c1f1abc5608dbd0c1e1abc14a83df26c22bda2fac4f120161354ac78fc70be9245e37b8a1f122d3816935849b227d37b636492aa9bbf0f7c9b08cf295af1574a35427b8c8e09ea48bc715122e12e456b4ddd85f60c42507c7ab1ce6283a143c715050d372e332866301dd31961b28c649b831b0c3628d3e98531b146144dbd8d5e0a5467986af158236e61ef9360827f048409f486990d2319a6d8c71d1ea531be6378a5c98a331446474c6f8a6a31ba689c1ed04b9060617b81b303020c5263ec361068649ac89f96311cd9245e2b48916901f04b471b4517901e145a632c3170d052d1691f870c88a331dc2288c7d14c111465a292ef0bfe31dc38984510d96284c6478ba515be31943fe4c7d8a7214d4645883719052d165d28c9d191e)))) (q (q (ReplayFast.packedGroup 6 0x19640e086250116016c193835892a728a44a948018a7a2002520ca410b8d2ade17b8ab69f6f0c5c6d84ab7868624a64fe89288aa706fc0b44201847e41fc4bb90dd1f36433c86c80f9046a08042a99405156d3ed60fb95429f670c5c0b549d58bd20c4a206c40d13a93ec61b286829dcb3b945f24e2f9c5e28d27d7c56d1e793ea614794e29f4b04241504fa38c9a0a820a3c1b7028d3e8651694e29f3f1c5c1b0839b256e58cc63c44a3851e2ecc5ea8ba50d6e128c9704f998282067400146118c223e624e1c99b13853e7637882a09f3314bc58242218cea45b20eccf0104420762651cb6b0766036412f4c7b994627d24fecf0129fd27464fe8c7a939b27344e845c38c4a170a727c71d1c9d3046a6b8385067127fe0d389fe886f304421b483faaee2cc220ec83f083a11425fdcbfb163127d64fa94e29f2b12bc2384f919ea62c5226ecced09b9178e2f1900a95df1f3c265846893eb2bbc4fa4f3b8136025c06980df1e753e3e0748377168939ce11f8e729c3b0ddc70e4a8395063e2c14e4f8d8f9e0eb414e4f8b962635827c4c6592052166a4f3cacb13ce059a5fdcbfb18c53e1637085c4817b4c3c05e870e9b034a9c6c040b180ae02c253acf8516190b0e36581ed05850d9e38b83672b4526fe4df84f914e93e1e0968a3c9f0b190c5744a3d9c8628f27c1cab30c8e2ba26acd1f72392560c1148d5924253e0626a94329eeb17fc7ba445d8a6a11727bfc2cf28b5110ead3866a87ef0fdc221859a986b1b243628c348a131424554870c8a3f55b428f87108363062c0d881b30e1d3df62aa84ec997b349c3218cbc995350a402a802f015a119c06d83b68c5732a442b88590c553deea3794e296a72bbc4488cfa945719dc7ba4953a26237f43558cfa8cc328ac29a8b528cbf03a412c944082ab254c33081550cbd3dce7b98b828cfb19d433e4ce1a86211ba639cd0327de33f23a4cc732c8e33d237fc6c30dfd0fce36186c719c10ba617494a31ef648e41f8923485d31d24174923707e648ca7bdc3fd07d6490a5b5cb6b053127b64f68643140d3de61d784f29c9f1b347274cb18a6a14e46584f758d3e50d2302c60516ea191c6614f738c8a35027b8c4c108313db602892829ed30ec42774f618c4e3d8278bc0971e2e027406980e107aa11a250aca150bf93d8614a870289f713ec7b0440d836613c2205c0a126451026205840d081e100c204901a92af045cae581cc92a7254c4ab90e69ec73e3c1148f9088171034205840507fa40b2205d01f081648e27b0c89113f93d4e31e8b0c9e8f2c1c2518ae89e87137c37685c49e67396c037440d881a3ccc1ff8401205d3cce8158407249d3cbe97a889509a52d265a48c989e57150c93948c9a3ca056488945cb8b9617342e792208b97477c2e591ea881b48f491b840d203915be2b788c91fba08bc8e0456fa3ae15bc8d54e75a352421413491ca9b13036407481c4994309f479748278916209a637c1111b112d563aa874f07d21d421fdc3fb16a9311e085808a96ab404c91383f5243d2d269f88c9e9557128c6684a81a44247ac2e7922c93df558418848b38c7622cc66544fb93de13ec6374a6399da39d251eca3d276d293e29b85330a762a0251ec8950a8e192cabe942900ae25cc59180ad01b6041479392cc8c5718ac6508a62945b28f429d8b54945328a429d8533145928a651485351691157e2af853b0a66294a2afcbff0a6a293a294cd5f0a7a19242af8aab188e125422085290066061a790ca3f0a6a2eda324c36f0c9118ce99095070c653c6666b853514ed299e29a853314cd3c4635586a919f52e9e2288ba69e1722549db95ad027204ec67645998d66215c42c882b0b313c1e04d8ef9812e3cca77ad29f05413bbe9db8b23041225ca765c09b012e0a7a315c63f0c550cc68fa83310e192236451888c94831abc3124a3d947a14cc5204cc999921a6a17ec34505f90cfe3628eca85fb0bf412a92bd067e008a773c64b26de587a772c6c510052736320863f13993b4e3258a5a9da3169476c4d8d932a37bc45449e1853e507415047318e622782460c22f11812c7629c94e2954b2a9446d81f9163906760ce89f89673190459c477f8ae63632101c77f04053b362288c7a9d97190456a4ec982de5282717c63f145129967178a649cb7169472d436d8d424f520c0c36d03011a16350868485bb19d416e4877818621da763c61b29ed3afe30d8f709c6b1c7471a4b6d821e2db2649c4511925357e38a8d5e8a27169ca70447b812211ea198c3310a253ae62688b62823b1b7436c82a1023a0a7a757c6a1282d3a0e35094569cef0cd4b1842718d4209c246ac6c911a939163628f2a8b331a7c2cc445d8d92117266cd65b19b1180e01f8602903b126440e4865855621921b8c0e906e11546325855085bb1b4416e45e582b6179243bc0c110ed3126206846491c7238c624424f821e093a66fc6c91e852cfe59f8b5c9757537466f4b558a6a2eaa59fcb3f09ea2d5228ec23f29de538a0a3c51d088203ac0a38e449ce73014a714cc98d323324af44a93847e200a4fec4fb13f92a2e54585310a6a2a4a6e7cc3729c50dce1b98ff10e1d301636486c5182529ae6028a850a6629aa602c5350a7632d2597c6c90d8a2cbc6e78a5701423012145c9b11c8e2672058c28b016132ce2a588c294d3) (q (ReplayFast.packedGroup 6 0xd8eab58e3905310b8641d851c80b7016c11f87f9051e332ca77946f10060b663558cf8851f1c543be85630cd213c2144d4e30a3a1b24362856d289a304a02dc23f0512332c02d4289847e332c41d8cbb1e22051e34e86b30c56200a02dd46f1e2254d440140198032051c02d8ec707be1c242784147828e016c1b1836506ba0b6426541478952016a07ac6950d1e0a2202dc2d90032170416d8eb7073a016c07a8391073e051a07ac5c301ea532c37086ef1c160e620a3c05b00321704a4f82db05b208fc1c58205028e193403782e10d2a16a427183b3155d051e27d88570d66374c756405b803217041ce82db05b2016c38b828f1689016e2e0801900b60e7416d82d9047e051c42b86b31ba61aac485439d9d6e0b6c18b839d01ea1bb4ac784de81eb14242e2405b8032170416d82d900b603d438b913f1c0a2d146c2828f9b121e841cd40f5847e016c00c82db05b21adc42b8147051e139c07a864d0b86171a07ad47d01e9139e00c823f00b60b6c35b8857028e139c326806f0b8e2224ada44e780b608fc00c82db05b21adc42b814707160a3c07a820585ee139a0a3c01905b6051c1028552828f170416c823f0d4a051c27d864d068e0a8414c806f0d2a1a3c4f180d91b120ecc1cd86e32b6513ee61b869d09f62eb4538843712f63ed4514420585b60bdc1a184e680b700642e082db05b208fc18b8eb7073a154c2e1805b051e08122e1c64d0a1201ba1cec39d029e559426f45c180320b6c16c823f0b8617046078e05227e1c5c5a28d851b120b141cd8e6d068e30145928c7a8b870b64173d53528de08fc17345c19c0a44fc38b8317247e3614164814f004e17122a9ce6d1e020c4a27dcccb0ff512a61ae8365047e30dc3a28b5116a50b669c582d885cf1d145a942d991ba08fc6818b5105371d1444841c1aa6a0702084c317037e12a202dce05227e3614022c5a5099a3d0a00cc6af003201141b2913f0212016c4d3831703b74bdc189958f2b6213ba084c8dd008b1abc16c804480b7133472d8f42808b0424022805b2996132c72d94908213011402d85430e3a3c0c63781db0be2166c4e38389071e0c4a022c019047e1abc59280450536269a022c019144e011402dc6af05b20424357805b099a0b9c2d28f4285cf13341ac86250dda562cac9405b82122b4c02d82e709974d8405994451681128e5a584f516790b9e18b947c80b70c5c02d41099e661abc00c8e250d3a0424a3790e1134e2e8459f8bf7062e0bc472d8f1b0696053c2e2410980322c9411f8109053720ec4e8889109f621a2084c71d062e3edc0df86f11c7e166a022c3170401006602285a500de01142d2823f0d4a1abc2658019283e1bb435b88570f6e3d74266918909ca0bbc09683030945006600c8045099631bc5dc913f06ce16947129575047e16c478182e719d604242a981410b8620742f4819d1f32433c86c8f9b21e24354876826907ea0a6a2a9c6cb0d4a0c5c63281650dde261c4c744cb9c4a332c11f8c371f524e2c7128c37199608fc0e04201837e154c7b6816c808b1abc16c80190996332c11f8045051e0804a3e8dce8403011400c823f0716200449440f59b9e333c3548200808b03d42e0804484034bac10040f58032132c022938b047e332c1478659186e03d232cc3171035011635782d90089170e0a0920b2392429c87a826912ed1426444802689971c5c1b2839fa27e0afc91f42018f021eb2022cccb003201145dc823f0d5e189459781c196a2538a022c0190d5e39b4a6b85a90b85006600c85a500de00641008365227e070400c85a5040238943658045199608fc35783170d6e215c3db941f028e1bb44b284cd1db21394177812d06063e82100c23f1c4a30dc1008ccb1f5108069c58044828f051c721405b837e38fc71a40458032011402d8365227e07060a789d526ed016e7128ccb047e30dc7bd8e25008a1c741bd805b0dde1e747db839f02820702022c0191c4a0dec18b82010e2e0d94284936d0dde0e6c32c804484033894665820128de39ca100c0191c4a016c3768e070f3a1ebc38e831702820dec2cd9029099608023d7ce250f3a0c5c0a0837b038319640e0808b040107be17c81ee8f3b2aa43ce825d03d60c5202dd36d00331abc16c805b00321ebc4a98365073a0d624a9c01928fa08fc494805b0b821ebe00c805b0f5e2b4c02d938b1ada14fc05947af86ca0e746b640b3899a50ea00cc23f0d5e0c5c31287af0e2e0d9489f8b4501b20b2416280b3011600642fd8ab28f5f08fc3d78ab71253332c61b8fa890030bdc49444e793fa0c521acc4cd06b2139a3d7c3170b82016a3d6cb1f1c5e20fc7a789cc8f032c7c41f86410c8e555c57345c19c5a13341acc1b72b250c9e1ae956a80b71abc02d82d98c9a507a140c3651689081661b8ccb01eb44c47568dfc80b71abc02d832728de03d43128205199608fc37086ef029e0e7c1b28aa90cb230dc00c91311d3637f2102c2810b8103d611f86af062e0504312819d21e901160a0823f0b6241fc4bb8003219e436486e804503a60a9407a82d90f5e1eb43c093b9040a3d446eb43279c4a39b412a864d06860d7417b82270629016e3578a410dde3edc0a0805b100225942e186a50db2193434a8d130c4a1bb431d871d11ba3e2411f801912a5016e3778fb70c9a1c741ae88fb0736) (ReplayFast.packedGroup 6 0xe64546834d025a0efc7219520877f051c1c884b70732011411f80bd151a224425f83bf1006538c35584f5192636e469c43bf847e1a7469286c52c461fe4401854b182e341a1ccc23f017a01147168837025a1df21c8c23f028e02f40228a45293a154c1c88bd317ca1b1411f84fb276213d46dc8ba287233d744488bde828f051c11f80bd008a27cc357869d072233c444886c519ee538c40187490cf21aac67787f907be335c31684f0872302f402284a8828f08fc05e804513e61a7425b883b2a42051c433867710620e443648cf08723224467b4363800a0d22139c36313c102f61398391096e02f460d897b0cf902f605e8bb284431a743ec87db04421fea1c8d38b04e702f45d480451f2e306c57140bd87220e64139836f05ee35b41df8e370dc602f21dfc6a706de0bdc2668d6d0dc61bc43cf439984e60e441cc853b0a6651bc3248a7287332f0411f86432a36306c139839106de0bdc34e8599154e4c3c08a816f04860e6457a86c51c621b54229877b032d0e6660d8a1c87230e641c885330a76527c543439187221d6a1ccc23f008a0fcc1cc864311221a742cc83bf174e10dc40186790d562f8ca4f88c317a2152c9378be4886f1b1ca4f8bd087e708fc3ce823f0c86224460d8afa84e7190c2a6855f0d9609cc3938533086e0fcca4f8a4e87e708fc2948b1714d61acc2d083f28e4f09cc2a683998c8619f2139c55f04e614ec299946f0a5229ca139c54d047e190c60d855f0dea1a742cc8399180a2b144018e830cf22bd45798fb9143a09cc57646c98cf21a742bb87150a520794215947b24dd157e2a6823f073e1b243d78801293e157a364c23f0d921ebc29d8a1b0e4e2942364c64318862244629454d847e01145f28b8f0d921e6c2a68bad0a5228b22a6c643047e1a742a688030daa0efc33c86ab0ef61144a4f881d1b721eb240ecb8b171a32cc937479b8dea190c34e8e010a9a200c1cc86790d562e2451f8bbd1f7209cc5db46c98c861e6c3ce86c9293e28b221bc6a70abe10dc2678ad7199119f611f867c90034e2c5388a4f197250123d7c643183608fc1a6812d1c6e190c11f889115f51e863718d6c8d931b2434e88910daa29343bd949f1c6e1e845e847ada93e1aac5238bc91c6e1e860968a208f3b190c700889117891e6e51d95db172519f6407834c8b331a742cc86770cea3cd20ddc4f50375154e6448bae8377190c0dd41b9837202ca0ddc1bb077e19f2100c55317b504260df81091c7e080472886f11b611e06565841a8efb29a41a6c34d0cea19fc9cb43998b620e6239aca4f14c90cc60f583308e1300cc50641ef8b5a07ba381c53114cd134626892f484cf1b34962933901061b2c24b8e910dae1b6c2cd86dd0d9e0af4ac3838504ce00243498311003657b43818411255217ac312461b8d8a394a307c4cd1d15180e069860e8bc3186c46745178a6a145a19bd419066d05e615b81788b8731f4a3945c180aa273a273c4070c05072e07c81ca873f08fc1cf44cb8f360c521cfc39f008a139c1a385c314ea132c4bd85e10bf617041a6812d0c5738dc57b45fb9c0a49ac89f8365068e1c5c36588e71cda0bdca39818118ca094c3c682df1f3e48fc15086e704d60c522f0d26b0a962af450b88bb098a31944e245c3808a170c7cb8c1b073e139c265834724d6152c5ea890f1492319426289da8b870e7c2738347008a237454685c30bc217ec33a94e3133e349c63284f9140d17ee61488028bc332f4935854b133e2a5463284c513d9170e702926b227e0d941a387170d96239c73682f728e6060463282df04a623343c68f9f073648fc08382a10dce178413585fa8b831b2456745538c862eca28ec6a72311139e02284e70996181428e8c1b0a47546c559451d975a2afc3028b2703f20b72273c39f008a132c2738b0d008a18145468bdb1856337c284c1f716e913ee77286ab17b1139e935913f068623ec736947318ca39dc35389a102824a546f944cb91ba0e7e11f839e897f29c46638dc11a562a5c2918b1d100613d435584cb19250fce42b8eaf10a90e7e25f83f3073e139c60d8b1a89cf190c66944cb9b7234ea25fc3f3008a350a25bc0451f2d12a6a4b8cf087e70e7c0228f9707e612a460d8ae88953306c448853b14450fce6618caf0d521b0c7cb8802873f2fac02286af1cca0e7a1cecbb317ca1a741ce439f97ca374c42b869d17660e769ea8a4885bb0b74515880287330efc76643919a1a3802173c4f50e690706165839a808b00641aa8019008a0702170d44527310a262f59398838300642d285c50dda1b8416d823f1996070417384bf144d07060e082e128de0a22173c2e71076289a173cccb07e6051c3548d0285c30704170852f097d07660ec822680b70bdc1b7806a80330b9c02d823f0ff200646b68e370dc61bc4297812d1f1e008ca608965069a200c3558be086c7015465142e780b608fc34e80191ada38dca4f852f025a32ec1a687fb10ae53aa00cc05b099a006435786a519963d0c79d85a90b4e0d8c147c4cd123d070e1a2836f096e52fa02dc05b03860a3c36580050c9a1fe42a481430b8a1a5c2d4929d044e1c1c18a428f85ce070e14781c286c70c7c07a41c38032016c002864d0722171434a86970b52089c0e1836306290e4602d80050c9a08fc2e2929d126e152c1a588751a05))) (q (ReplayFast.packedGroup 6 0x3bc0bb8439145604ac391874d16aa1d54a2e886482574d440ae812a818f02a407586930c9a28fc50980c700da0c520c7c18f00da1d8a158cc3b0561284e36d8467265a284c6df82150d9a1b6c23392c50d1e1b2c34885fd09be31ca509c6cd059654ea4f4cb5510ca1d52075c64d0db61b3407589e900664cdc79381ad147e119a4f4c64d0db6565c51589e9142628fe3b280c694271b6c23383af25f127a60d681af0d223de404149d58fbe1dec1c08f7f0335271635285c50db21a6a424c107109124a6977892909e1267e2f482c91dd524a64b384d709d920c65758bb503ee2d3a34fc69f106121f667694e090f3083474487d5956a1f545ee8a9116511f565878bdd16ed181e69f8b788a571a94303445d848618e21a8cba508ba0d4464e852b017a07c4635869d14261f54423c6d5291e200a3eac52b18da18fc64c452b984631da22ec351047e32721a8ca130faa323c34f83510a56322c22e8c4114c2317445b445d94c22e9438d887918ee151c42389e90faa323c34f86a3026221f4494887f19062ff462e845c90fb211c4f481310a56322c29c87d5191e1a7c5098b4318a2522243cd2e918da14ac6458c410a6e1f54647864306a21a7c5098924908f31dc3ebc7a1251914ae3eb8a6106a21f54647947713d22e940988adf06fe07f4a3f435186a22ff463b87d5191e2e9456f81fd292216743ea8c8f142631746b686e30a5e3dd435c43518a56327c1a887d7a5d231023eac7d5069627544f48a3f0a56327c187831d05ee31041a88bfc8fab14ac64f89d513d228fc3ea928d063a53346208adf192a291435692e310f221f43db87df06fa2d0c4e28ba52ac2267ca41812d28562ff23eaca3f148231043ea881917f91f562958c9f0faa1f5caaf47d5947e14ac64f87d506261af4a6682170bfe32544238c98948b152c2958c9f0dc61c64645854f24d2320a520cb9713ab2e942958c9f14822ff49748c41148a0d2c1bf87d724b227542d28c9516923b72522ca4117fa28fc40c4a41947e31dc52086bb188129062958a40947f14ac64f8ba506320c6c62089e9148a28fc5fe4a45948a16944ea4a458a56327c64a86ad063231045a482f517fa396c4ead49118ed14ae5d28a4517fa14ac620859713a914ae18c852a93ab1c4c5c28c8b13aa04c453049d58e2629145fe8adf14920c143de87b70ef21f644ea87db1d922982524c2f706de11440f881f716860d141aa8df4948f1864aec4a45906a27a463b8ba514c204c4acf949f1905290664f8a3f86a223f4530427785a209da343c23f295909de0fb82770d0e555a51dd4bf06de31a24e3c9c718b528b65b382d1160128ae1048207006d132e34b84ca94530404a3642b181260ac45214a1b854e08a49d3494387d21d1c3f393a1074607a41e185c91285236e11f823116310ae637082b88a9b153446d8b9903ee2cda50bc61923a9283604b809d08d9281e0ac8fcc93cb08fc35488028c3714cc30d49d38e3a274635289d0930f1a849cd448389d24a9a1e7c3cf2a6225e223ac9871ba10f3e23a844b10c504d69ae934309060f3c09a49cb93ca274c4e549f3835a06bca10446b82b611ac0ac90aa8e031c047e549d385a2274a4f6cb5b05a2313a4f2c2d113c927563ca8b42829727840a58298864703b4191465f8cbe06245e349d18c96498a4e7c2bd2325273624794b480334edc00c49b5a3be120c8f349b3922226d447886a12ab125764ae863f1365271e58682d116e9233e6de872a8dff1bfc467427b85a209ea0dbc4d3036e397a4d3c25503dd263e4c789a68f3f1e7c55049c5800a0be4ac282070c9a18640ec8310933f558c17b80052c424a7c730899e934f39842e2499f8c9a278219ccf012ac20ce24bdc6a50d2a1a3c2d3897a8a27144c384897fab0a00dc104961e92f7335441744d38c9a16a410385c4836f1a545e184d2805306dc01449779a8a35223c0c4990f01254e94f846892531b342a08c00923f4d841ec8d7892170bec9f4479d9a8e354c68f8cd10c363532031c79d00c51c9e38b8726919f35445c38d4b0b463912461c31325ee0c3caa785e92add22ee7858044899f133c36686a72936530a444c26923f521a630f950290cf2ce462f483b8d422f02418c6a1177520765f9827718c12006560862123851f6e1a294c08f5f0b9414a8627238504269c581088f5b17fc56084b305291e7e61e88d51a451e765448e5719811e6e0fe943c8efb0d1c7d8475b85a22c9a0fcc1f926d22aca0fcc1f903fe2afa3a4c69909bd1cd667084ba8e4f44fc1b28e051f1e2d146c28da107291b260db8eb88cfb4afc2224677853a0a840ef83268c932a7429a8d1e8c5b0bdc1a294d506de2d122faca9d0a7633422f8cd35155632722d0c1ed16d5154e52785528b3302cc0edd13f06ca076a2afc6af174219c45de455399621cd22a6c5b1154914a6b28897e851b193c14680bc89f7026c04b829c82db21149e085f882d305b41078168897f042c23844b789ae00da259c3df0bea19c2254d43d17c9039604d80e487bb189c31083dd083510de01a89dc87e7189c7b24035806a4f821dfc20d073d0ed6a32824c873312cc2a285f11cbe38b42cd83b5281a11a21c8c3910a6214d454743919a1214e45434201806606220a3c20105b902f605e8147008a330a0a3c0bd008a051c11f8391096e) (q (ReplayFast.packedGroup 6 0x4ac3e98769101a13f2011c06123ba008c8f381a722d610d4a4f814102ba3f9403e91e308f204fa03ecd93086a527c0a0815d1fca0c84282818f23be0174245807d028a0a8c02385770256015402c90852352023c58580f30e6e03443cb84871d0e05fc8f54023808e06cc06a878d0046478472f8505028245ac8ee80470aee162c0ae91e3079e3f920c7c0472716444c0d0805d031e4214986864f07964774023812b1d2a3a64278855d0aca0014011858922920ed48f1418f8796011c0c791e3034613c20d0c05d076642140c791e30796011c88981a1136a068e2c5916a834347948ee83eb008e15dc0958c1d0fe64acc40587d30a06452405e81211f55063e8f291dd07d6011c2bb8477074203dc2ac84a6827f011c2bb812b0345011e09f81a100ba011c22f83b2808f011c7f2805d053e0684209841723d204fc24484c10d7a402ca7087ac808f4214023812122920a7c1f3812b16161cdc9ae8332808f068409f8489053e011c7d583e7210a04ac5858739278601748d484c10892253494282611cea474ca658c8c827f47840d0829f07ce04ac02e9113027e104420b91df1fca063cae390850fe60ecc95984490fa61ee48a482b122d504fe8f091dd053e0f9c8f4813f00aa014402c90851fca46a448c85b3117104fe88991e1042a04ac14f83e70342104c8ef95c70fe64acc3e99149008e0b3409f4215a226477414f83e7008e04ac7f2804108721cdc9ae87d3042910e67f2812b00f22c2c4778919265a42120d0c1a123b910de24d80ee8563141421a41a1834245aa0d1d64d0e82201c1d088628343478c0d091e708f247942bc812b00ba444c0d181a7229210d40d58505038a155c0ae88171fca4f74b2641a38342479c8f291e3222611e42bc812b03461f4c1da876923be207c2ab85050a1a4b148f041a1a2d6221c8b5911323c604ac7f2964d0e6e4d743f082b103410ed64168aac8743017422484570766421214fc29f066f47748f28fe504fb10141a8420f841e3f9210ad3bf2291011e0238fe5042a478c889812b23ba527cb26873726ba09f2023c047053f0174107427da2d61f4c21a9148808f085413e829f23be308c1f391e300ba0ecc842804723b90cce3e99112808f2ab402384570a510a7e61183e723c604ac02e84151fca4774a4f80412c9a49f41d9873923c235c43f281d684fb0f9c8f2821523c604ac02e91e9001209f461183b3210a10641ec8d79053e202c39e8b0b1fca0b360ae916a853f04ac74a8e9909fa14042bc80bd0906479a13ec215184647948f1812b23ba108ca4f841924fa478422589eb0af245ac8f381af2369095eb26844b074a4d6439c4215984612ec10a91e107ce47741d2812b1ada2cac842804708a60f043f187eb26861d04ae38b0b23be104c7f242159846017424484c083d72aec28041d7874a0f020d0c7d32291063e1d3847d11062c2a095c1a122d604ac44390d282ff0b148e54125828204f409284de825747940ab911281e33cb421b40eb80e20d42053c18f0fc5029622b80a480bb45ac02e91e70622036c06b80d918f2043484291d3014e434c078876d01d6098413281d7239645240d181eb04ae064408c8ac681d703c43a380d701b2036c63c908501d6478c6c791dc81e3029c86980d701b2036c63c9085020e3f9409593dd1616056c8f240a781ae036406d8c79210a041c7f2803b06221a6409580eb23c6034c74a8e990246085405381e113ba0e84108820b0b6209848ee84571b1e57cc1e140a781ae036406d8c79210a041c7f2803b021a474c07591e3025603c480191a9160609b439c93c302fe029a10ac10d23a6035c06c80db18f242140838fe5025603ac8f18059200646a48ee8b0304da503c6c741d786221a5c34c80d91d2a0984132821480bb03ac8f191dd053e09f47f2964d0e6e4d743f0911303ae1f4c8ed914900ba434c8b582b1886a1414290897923c10a7e0d0827d820e45aa10ac3372395075e8b583110256036c06b80d918f24214585873726ba444c3e98333229106864648fe4831f4d0c556417f88ae4772095c0eb23c647941fe91dc81d7043c8b540c79bf237dc37940a38cee0e5a041c23f10e90096103820909b90046347864d0b7e1b6c36686cf0892193413080252782020c103827d050a55ac8fa8d9f08e2529c21292c5093e1d94008939d0e9e1c8c3a687290ec6121402386311899020e349868f0d222712012c68f2b5e1b7432680251cfe0a7a012c6dd0db61b34347864d2b2e03ac012829d1b3e11c40bf92c5091204443b287630ea203bc4cb87230e760af439685fd0e0a175c1928c02804b1b34365844904c24cb40638025116a1d9493b80830e9e1c8c39d87530ebe502c6df83a50b6a085439687ff0c5e0ed2012c0c701524cb432686db2b2e0984233812b031e009494f94c524ae509a012c6cd258a4e7421287230e761d343aa801126c61cb43b1847703ae12540128705064a0684051412b8d9a1b6c3268467258a1094063932d01d619440958dbf00da1d3c391873b0e9a1c145aa801126c60c940d082b082571b3436d864d08ce4b14212932d0d26112409582cd0f4e0c42166c6510d1e17f49ce80cb1bce1b3c391874d00221cb44f484ad0bae4ed2095c6cd0db6193423392c5273a1944054932d2b2e1a3cad780cb1bce1a4c3488449059a) (ReplayFast.packedGroup 6 0x674871403d88521364019802b00da014c011803d07b6104c66a84ed062a06d4024808102c201a40778c850dfa37241ba82bd000a193414e89e7135212742a08e9080931f3c1d6831f00620c9c1c185ef1b91011e11f8d00807b00c4512402380461ae4370900b0b7d008e01186b90dc2184a012d5030339008e35e831b004607c427483df07b20f6caec849116e61ae437286e30dc21c6c97786a50b7e1a5c012805900a6015c104842316da1c0435a803d008e11bc2908ef113be337c4ed404785ca2c4c775804b139100f671494290981009635c86e3024a1ae438d802300921b8436b86e507b213a42df86970d4a120c0f8854b07be57642488b730dc64bbc023943b2b2a009461682ff02de22f40e3803d093a11bc24f8413013e1c044ef89db0f561ef44128779032e15fc4e0404b833a22aa024c6b90dae008c35284830415011e06e81b3185a00da01ec6970282082c01e809b1e0200dc18a80b9185900f67c68a830845008ea7a86b88027477402583e70046434c0238fe5007a012400991e10256095c8f18411009e1ce421c404f8046434c09580471fca004c8f083a50092012c01e83e704ae478c20891e909ce46a402e87e507821124229946d2109012e19b8047a3ca011c8f180490026478401190d30256477402583a507fa112c1e087e91016013c20a80cd23d1013e8ee801323c2011c8f1844b23ca0ff4027895318cd013e0118e36808f444c8f291dd0092104c02e85072352011c01190d3022e018400991e1074a012c8b58095014a1c943b0804e814b004c8f083a508a6008c869804b014e0f1c08b916b025607d409b80a50eb1029e01190d322d61f8c052d35d009f2b7409a4049a226477c02491e70046434c8f280f723b901268ef801323c20e9c23e9113014e02bc1eb80b10ec24d9c59a85050ece10b42e495c722d601740d78049119a472c027866f23b602948a4818902660074019834317550296157837b0b92067c19283570dea199a024d1df002647841d3847d2226029c05783d701621d849b384330b462cd43b3842d2b8e0f9c052802321a6045c032809500ba3a4c74b91eb20ae195c2e986290ca6141c8d480490e4a075405d84e12291013e027916a8177019400991e1012a008c8698117074e012439281cf22d606bc9b38b350a0a02e48ed81a50176013e68d804f23c502ee1bd83570642062a05cc3352ad502c6889802321a604ac46340af8046434c09587f32566231a052d11323be004c8f0802321a604ac7f2803d20b60294ae340a78046434c889801323c2477c23e812b08924774229908515963f9482d804b183a02963f987f725661d0405d81cc80fb162c25e404f87e24792023d29f2109004e009908500fa013c02391e723ca04ac02e80af08be478c8ee83fd0af213f401190d3014a202203ec04723ce004c84291e51fca034409f80f923c6474c22f892f0162477c1fc812b017a47740f595ce808f008c009908500ba3a5474c80a708c2118c05c804722d606bc0b583ba808f029c009908523ba117c8f1844923ca008c869804700fa477a023c0a70026421405c80ab08be118c0239149075e04648ee91e523c60ff4224809122d606bc8898061033e051420a83ab12ce474c43291ea828b008c8b591a923ba4d1402e91e90b8e1afc2d9823f19e904660538013210a02e401191e523ba117c8f183fd268a1184249805d1d2a3a64149888123d245ac0bb81af0b1a1afc6d5871706a234042ba84d50ce23a7a05cc02321a6004c84280a723ba117c8f193450892011c8a4811900ba02b401190d323ca012c1fe812b009e015c7f291a92c9a1ce43f288f3079252149c940a7814e0084a7c40a78026421402e80ae80fb029cae14047808e479c06a80330df9011e03e8013210a011c8f1813f00462b2c9a28a7a80fb004c842804723c604fc8f2857908f2008c8698acb089247741fe80b9094e20149a7807c8173011c8f191e500264214212813f159647741fe802321a6012c224936b0af211e40b7812b017202dc07e91d304fe4cb488991cb2352074c4ff84c90a2d04fe7f280fb01a1011e009908500ba122422f80af00421102009d16b23ca008c86980131fca03cc09f8047229104fe009814523ce148409f81af0ede13ba09fc013028a479c7f291e5027e196c8a4413f81e6008c86980478322011a009c013027e4b1200bc01701aa4df40c440178252196c2764013a3ba477c8f280172226008c86983eb01ee004c09ac78523cd005e8f283e70026127c20b91dd23d2005c88940cd847e140200bd1df0746008c86980650086023c095805d1d263a5c08b80f723ce06bc09a930b20ea03342e581cd12ae005c46687610ed20bcc8e587e5101a074c57e86010a0104d602187ef0fe61f9440583c109fa14dc22d92e481ef2b7495a95ce8027477c8f2802321a604ac8f1801301ee06448a4911302ba479c2bc813482bb1e34277413588ee04d4605413f827e4df20a2cfe501e6034209fc5050046434c0958521222645240cf817c81a347947f2802321a600f409591dd080a01d439b80a5a6ba01f656e91128027478c8ee801307fa4792009d1e323ba04ac01190d317de1d1c3ae80f71d46004c05240478bca4772011d1130046048c1884023a3ba479402e802307ce10141074023804645248f280470aee))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0a12bc1cf160e2afc51185390c5604b412b8f13159d095e56c81cf160e288c315812d157e14e43dd94a102de066c3508b150d8a22dc138834b26262aca0e6ca23039a2afa041c2350105013e00e804e84971a9c79540d78e3a035a03ec10f00f908f60918faa845b169450b4165912a059210ec0d117d108664468b72842b0e2c608420fab2e3e520fac4d71ed107ae9c5860e81eb1a2407a41e1861227f2094c1290a3d035e06b860283ab178416d41cd826207320e9c6a10ff6215c0d392e9163107360e681cfa7162bda0e6caf714462c1c29c815306f6071c0ea8acf05ee073418287bd0f6e1de43ec94a103360dfc0b7834b261e2acc13886c71baa26f458041cd8a721a840f881cd07021f643db83030cfe1fec0e78b14839b07c40e681d315650756511819305c6175447e8b1b18962c020e9c5390d420bdc58a86c5039e24949fb87b2839f3e442b58742839b14e4136826f2971064e5118b19157e04c457b823f039a2b640c98b070a7213e435b834d1ea24d5c19588610c7609bc56781f115660d144ea41939632064c42b8dd30d660ca458d419395b2288c55f8b190ee61edc1828303285607c4177867b159e02f43598e0f089221841a587df07020aa4227819302de0cec98786e500960e6477341cd9632288c55f813115ee08fc0e78b1b034e501442b8acf0ee651cc0b781d3160e073471641d3826252820e7cb1914462bdc11f926b0a9613147ae8b06839b054c2f641b58d3a211a0d9c03f10de286a0d3c23f1ba5068e89981888343168c480418f97ca1b14a21417f8e2618b20bec6a5084105360a68b1a82130424054843b06d505de97f84bf011505962a38eee82bb1cc44eb414f863e27ba0a3d5ad0089051652a94e2827f1c5c99740238c3e008a09bc54510fd04d65f2865317d904ce4c2890912aa24ac2998cde825714ec323872a823306f47424109868a370c34c892309b5036e11f86b281a302e45e040cd8d4a23aa064c5410d9a0bdca398e6d030a060c12a82530a56192c01080ab2b5e25fc7ca8da281770c5c08440b998462ecc9c58bd50a6e02f40f8823f0172051c5ed40b9984602e455f80bb06a256fc5f08821073a215a05dd38b17aa308c5d9823f09ea1adc42f8825065e0b9a05ccc23017a4c1c6e486a7121e13346b68e370db62772058c49f1da502be4d786b70696092c42f408381f239f401f898280c71514a0a404b841a0b9402589c716ea2c345ed81f71002377c3d7404b80c6012c0fc8083164e52bc46240838096018c04181f9041a0b9432280af173a243c3ad82dd237220043d7852f063e02c46e98beb122e36e45b940b1a9022182057c04b00c6546a052c5450179020e2918abe80c708fc025cb8305ca2fec10687d5009639c47b994230956018c2fa86491cae3402031d50d1631012e172820d17f61f5473887af10023dcc0318d4100962e0c2978bfb05ca46e418f89b917d2318c58c89170f16354c3c987d9141e08f41be8c39042e0d2c993406380c63504172820d17f61f547388f73009716dc5f440498b6e12a201ecb6f1a6100ee5848c591a662dc4613827717ad0056041805d004637740528015047e0aec01e803b006e016471b8af8807b0054041801300463afc11f8d470b9e173401e88ef0466403480a83db1b0900ee0f08310802b00ec0418013007a0f9c8098049002a429405792028077020c02e80a51bba015c6769187260e3a3200ac049007a404c0418ebf00ba004c2d883e728aa429490d803b1606328445c87370e72483c91293530fca0a9c10e8219002a0f0c224944511ae012a024c083007a23bc02e95b906220c4c8c382f92ade082c6b386ed00b205946b68048814b020c009803d0132026c0468097013a00248529013240648948af80f3055a0294895922d033e046c24040af95622c0a052c0e101be020c75f866a81072a8c041805d007a3bac06f86a501ea16fc32693f5045a03244e4408380ba00f477580df26063bec04185bf0dda19340a78d6d27ea08b406489cb033a436a041c05d26065622034c36f0e1900f601e805dac3e011401185c70dda35b46804047800a3e8a01ec047007a01b475f805300d233b402e918704160784041866b05960c52041c499091e1062034c05300da00b404d8f3f000a193477c95f1062e56e202ec047010200f40368ebf00a6008c3528ced10fa461c2df86d90dc21bb46b68069014a104c040805d09821234278405da60e518c029820b03c24f442098ccb010201b40f884b11b2e13bc2788315098e152c1a5836b00ba351c653808317c6337c618405d9996017435586ad0f3d0176665805d0f8a32b437f405d99760172052c6a50046014c0368ebf008e020401e887d19da461c2df86d90dc201a43768d6d08320f6437086ed0db2014c01b84830b222dcc9e892a709aa32ec052879d014f332c3558a92814b2dcc9e88ccb1a8e08fc3fd88571ba633ea034cb470e16082c2b884831ee1011e01e806d1d7e014c352935101a6036406d810b19da461c2df866b0db21b84023870b0416120c20c4047807a014c9a880d319da16fc3768d6d0dc2036443e806d1d7e036c335810b1d861f3c011859b008e08fc304919e808f1f14034804724a101a63e283c519a1017611f8b511005013e01580311831012eaea8a80807b01b401e8ddc8093) (q (ReplayFast.packedGroup 6 0xf64962841109d20a8c0b393d1014e17144e2863b0c960bbc36a80450f7e087418081cf03ee2e0a053c7f912ca01742ff95130b3a1a5c03583150dc6085c41180451996351c5fd87f10ff620cc3ec85df0cf20e0462b4081800a01bc326869705fd011e25a801505b6544c1b7837506ee03bc335808100ba17fc023841b07b2029c94e8f851235029e3fc92c506de25941a586a50e0e13a41618167014e001432684d30295059e7348f42814f0a8c9e8809f008a192c23484670b0e059c09694f11006538c1a686ab0abd027ea678bfb05ce49c456d4047802a12d41bb837501de01743fc836f12ca0d2ca898411095e3e2c08284ef09e24d840228047098e152c5b993d1299e2fec9388c56802b027c1b280152a260be40ee8311063e1a940ef86cb254e0ae44ec80a682d705ec5ea40158d961a94a8982b9013e0d9418c836f2ad6029c181954106ee071c0c3816b002a15b47c082e10a5905ae1b295130d4a5314325814f06ca0c7c1bb8375095e0dbc3659541030e0d8cab595e50ae21dfc0b5802100ae188a0b5c20b1f1a02a488089c2802b027c1b789650d961a94a8982b906ca0c64ab580a7060655041bb8187069600542958e590d320f641dc950b09e500560e393d116e607c41048057063e332c00a899b05ce17fc4df94e2814f544c15c93d116e6027c1b2837706ea0dbc1a581f10d961a943fc84b503aa2594077808102d6059c183810d0202043c9fc8363084611a42ff85bd12ee332c1738925014e06d45cd43198572027c1bb837506de0d9436586a500b2155418c84ed09de1fe43bf83d90102335434d85b9084612bc38385bb06c6227a18cc2b9013e0d94a8986cb0d4a0c0c23a42b9813e0d94a8986cb0d4a38dc26692a703aa247c3cc814e813f0ae434b85a5013e35b4371806a813f027c15c85a50d2e544c181871700d50c0e0f882f3043a4f445b981c702820c0ca6789fb060a1efc6ea86d4860708fca7881b5069a1b145df42f38b4a082418f897a813f0ae42dc85a70b4a16a434b869503e2544c14784ed062a1fe415185731dd63c04aa7806d0e1a28ec21186e31626154404f805719da062c485812d043a0c143de87bf0ef2218416c819b15390b6611f82d90d650ae6181801f00a6016471b82b9227e49ac7d9854b2a2607c435281d52a9e0a44a198d0105de2dcc11f86090d6e215c42f87b7104a0c042be8bd48573016471b81f12a26340411f82b9063e0c3c30483188573544c10480591c6e0754680823f00a6015c0f887f902ce12d418e831505ee57946d58d1b0cd62dcc38682b912ca029c66582f2863b36ac77543198d6e215c3db82ef06390c0e18c83028643071c4fd90b8863b0c04068431987b2135c27743099c0a49ac38b86cb0d4a0d1c16f864d053a31941cd810124f10c0e36586a52a82335401b81dd06290bfe0ec831485cf2fec17342f3836a2ef2173c7f124e2176440e8b3a83ab0f7c0ea42dd87b6577c25b84ee859f378c6f286f2859b06bc21b42cb83ba262215dc54510e2192c0bb42b1871a49e2156c7cf14060a82153d1331ba10a8e29784df16e50a7e63f884c84ef13d41a8421585ee0854a3e42498d9232a20abc24d08d609240ab8872849b24547b18235045e432a124c46b1f4d090615f89ce833f3f3c4a8910e82f71eac61240719eae3832021c2d100e209043998794805744dc04b90a70136482c04c9161005648a443687612772010c87a817b061648bcaa682af1d0e47243e8919e82f702648b0886d0ece09243b093c32772067c08d809d2496025c853809b2416034c046802d23ee0ab43f68d5910962b34130902f049a03cc2e884272709010e04c916110da1d8408d809d2496025c853809b241648a40c8804302f6553418591f707260e9491e42718d420d4c66f86d5059e07c43e58bf5053109be30c8d1c84af18f44f2423d8ad601120e9c6430a6e1ff20e7c1cd024218ac18c81cf0d7605020e7c121063a07360c98abf1446073c58385390c5604b458c8af7047e0d346118f828327048455f8a23039e2c1c29c862b025a0734a15830506062b3c0f8867f25d217ec58c8193162a2c6c4f289c91ea622ec57b41cd95ee288c315812d039e2c1c29c87bd0ef2066c04f8121047a074c2a381cd003e04ec08e89c91802064a0e9c7bf0f7a2afc51181cf160e14e435080bd1632095c53a81d284af048438d862b025a288c0e78b070a721de40ca8825068e1934248962906a22c047a381731c6615fc56794df163508f6315812d1446073c58385390f7a1de40ca816f033620943da92db024201640e68ae9047a115422c857f0a9628c458081730a9e142c5678511163508f63df8abf1446073c58385390d42074e36a86c5162907363538121157e288c0e78b070a72151c61f8b1b0d86074c7c88b231e5d048651181cf160e14e4315812d15b2095c31d826f162a36f47c88743068a0484a50819b02de027c0e687b70fb20e041bf82cf06960a849878059040e3cbc11e41cd957e2b640e68257162a18ac09687431f22272418281f11e162bda090c26f04ae36f41a28b150e863e4431d8abf15b207344e4862b025a1dd43bc92d50fba0c141c0837f03e20b3c1a58f0b05424c4c090894a84df2b3c55f81cf160e288c56c862b025a095ca1587bd0ef252840b7959f16020b8c58d8b1518e2) (ReplayFast.packedGroup 6 0x267209dc71913290496361810d12b622a431f8095012637bc3bb877b1072059a084c63f12b502c626a80b1136e15041a2808d0122023c018801d0066061447181091216419c18d8124816305a42a589b70a82032c1a2864f282a02c45b984d1027502c604a8093132a26c46c6813b0ef638c4414899d016215fa0b4c9b70a82032c1a2864f282a51a4292843d027726dc0468095012622a44ca89b11b1a14e43bb8e31107226749ef8a2b0275059e31b86730da9053e1bb809101262ae463c913a829704cc489413b845a2692065c0cb1bcd04ce715917c823b4ba44db410d8a7214dc44e40f18d5e012a059c6af047e546c10e40ab862e076a051c35f1b12431a04fc01b06f1020617792df043901a65d58201067900a6a3082a0804f0c1410e4005805202140138ed90e5e00140428027099a1a9c27286db006a3602023c005008e016471b4047899a1a9c6b18085165a0012014c005010a009c2668029008e01a4037c6db09bd01a69b083e1099a1a9c9538f2d051d011eb119361092e1a9c6b683e50db60ec2014d62326c2125c0028085004e13343538c230ce20f646c086d70d961a3c36686db04ce4cdc0408e22800b308c0148027000a13343538e3709be04ec37686db1d962dac0fa81ed1af100a626684df005238dc6118085004e001426686a70dda1b6c29f8ed9008e0bf46dc81f50b5d00a60148e3680b701a416140299d6602140148027000a1334353805b003e008402a8e1513c20474a4885af26c23f5cadc8315064e0c7a02dc085004e1334353809f1db2028c02d92f30b5e3f5c277405b8146009c04f800500de0c549b080ab004e3b6404285af07c6133435392af000a4e2c02d840906a1016e25d84c3104e016a055c027013e3b6405185ad1109028e013809f0d4e07d204fc00500de02140148f60808f011c1394085810a009c6b18e5b1db102160138d631db216a42668df1005200143538e371cbe35b400a949f0dc60214a1d81eb09da03740d784cb0736247c17940859c6e308c04280271ac63b642d484cd1be2193401480051d96089c139891f264e0d7418f4085804e358c2668df10d4e20ba040ce9107ee4d2a023c01f0b4100a601384cd1ada38dc37186db0d724a3476c81e30052011c2f1872e808f37c42398884804f1a5c17d80851786009c6b686e3162238da01bd50b24f6125401b4027810a1a5c5e18081008e1a5c042864d0b7e2f0c0139361000a18941f08cd501a63c1c18b8168808f1a5c0428bc327160bec17c8e37027a011c48f408585f60be417b8693000a13343538c231c6e137c07886ed04e5011e45180df01ba034c00284cd016619c47a682eb0e2e0a02013c2f905ee009c0238005099a193c0558b6300b22782023c0210036001426684df0dda0a3c71b879904e5009e01385430e91009e7598026806f0be417d803707c209441448a14804f011c0138693000a1e8469682f71b560724b118c81190e25da023c0270d2600143d08d2d05f20bdc02380850efa3accb1481b91b1232041088b6a810b011c17d8317071e021437684cd2849021617c82f70d26001426686a71c2636244f140478d2600143d08d2d05ee1a5c32685c51452021418b838f1b12011a042c6970c9a009c34985c5000a1e846968a292c521a9c3be80a3021a06e493c95e4804f001406e88a3010a16ac013864d09f6382c8728598804f1a4c00287a11a5a02142d592e911460bdc04f86271e9a0e241c78026814f1bb41088eca813f228c07080df01ba133427684cd0aea44fc338866a810b1a4c00287a105f638b42a18143010a06fc09e408585f61a4c26686a701e23cea040c2fb027a38da037d2ff1f4a0212035c2fb0062053c499405da33e281c886405b8c9e0a8470980a91909011e640829c802b544c00a866d1e4a016c1a58365112e017410c895d008e2514488893513660014326827080bb5314325889511ee1bc44dc805d1e0e3c7a02ecb730012088440186ab06fe24fa02dc01501be016ca628ca511ed016ea8980151e4a19b44dc804792ba075410c8897001201140f888030d5604ca013c009013a026c04c821b117e489200ac01505b6009c38b8365227e2d141648047062e0c4a023c027002a0d9416d8717168a036489f8e051b0a49ac36586a50e4e011c37686f105620e6a023c02706ca1c5c00a82db168a29f47c7830900ba544c6b693d116e6303c1b28717168a29f473689650bfe44fc1648e051b0a36241cd86ef0b8a0edc02380450c122bbc35b856f10b2233a023d3d116e6533c4fd821d00771b5496f87bf05e20c1456881f71665009ea898047063e00ec40c8015008e544c18f803b004e171431d86ed0c9635b4022830f16e630d410e82ef13f64b7a013c01505b6011ca89831f0076016c02e85ff0d2a16a4013954f0e1a1c44371856d1ada25941518141064253c44fa405b800a01bc32681d9004d00ee023801505b6544c1a5836f00761934269956b00d500ee02e85ff063e00ec6118b7300b602044ac89f481031ad401e93ab10cd00ee172804500762fec02d91b90a6e20c2035c0050295016e61a82e517f63b5404f4047802a0b6c023806b00b61b8437285c5126e020494e405b802a0b6c023806b0e1e016c040406ba01613bc2e286990dc201aa040c54b002a0b6c02380810ff2259402e95130796))) (q (ReplayFast.packedGroup 6 0xde0c58189003a01a2017c6c304f5003e5da8a4b01422ca2006cd89048d002e960802f015a3714081839a800326c4005800100b608fc05881f10179002e000805b1362391c41e8859034e308c00580a512f9002e04a809316e638c2000c9b10002016c005883d10b2069c4dd400b80b603241bd8001001626944ce89bb034e215c3e1817b0d9e0bdc76889748017025404993df1375000604880930002215c3e1800b06960dbc19689308017002c4d2800110ae4c843e18773001e032c00686510e1a1c546c6400f80162694000885726421e8c3b989b1121a04744ba85a311da18d41a286fb1b19003604a809301cd002e365800b05ee0dbc18a89750d4e4d842668fd68017002c02d800110ae1f0c0478093021a16940848085028e308cab8918b2121002e0008857011a002c58285430b2e0422005c05b001a002c13b89908017016c3fc85c90d961a942d29541001e02143d09491028e55c46ae800a801f289c02d40018d96016c11f80db0d6e1aac4d280a50ff2000417b800d001e3b44513400f80b60d444c892551195003600a8db912d1000602d80c906f6036c35589a50d5e02dc00780c50182030c0488093006e00040f78057001a03a4027915122aa0c7c1eb90f702a64dea027c1270dbe013a074c05b047e025404992c5023e481a006c05b01b61aac04a8093001a049c36f804f258a446443b91ce801b00340618091012a023c049906522ae451c962843f043e454c8aa915912721e3a02bc05b01b61aac4d28091012a024c07480ed06ea19941128c910252455a000d3c10002015c07483751921015e9e0825f190200c4ab6831480034f0401b805b01b61aac4d2805704b6211400092c527a617f2000c261001a00040618091012a11ec8a2914d04fe087c8ad87870452080a02bc05b01b61aac4d28091012a03b43328129229a21dc87c403780b6036c35589a5006e015c0ef93c12ae24d1c8fa956b050a03a40768c9108f604a696283b70bf9015e052805b01b61aac4d2823f0d6e1b2c0468095012604cc36f800b009e0f849629207179e178c2f38057025233fa027c04f0819002e02d80c906f61abc00580c50182024404a808f01264544832915715e24b1418f915322b245540a983fd05ae43da099c05b01b61aac4d286cb0122025404780930d82049c713906522ae0a4c9838f26824f016c11f80db0d56269436086cb012a024c6ae81272bbe00cc26c92c507be3b144359206806f016c06d86ab134a1b8c2c0934703621ba402d80db0d562694365808d01220254047809320ca455c02b8461006e19f2052c05b01b61aac4d2808d1eb2356c6af8b050b2e287c37b818b014a4d240a740c98192016c357899d121a04cc0fe81cc8267016c064899d047e02c44d840c98266032402d81a701b60ca44dd4133839e032402d899524aa20841a881d5134903264a0885726420324145410d920a45f449341098f8624748be88fe8193043442b932110221edc3d1890d1362047447680c903e202540498301060a25d4340812d0c6e059408440c986861b3c02d86af011a024404a804513a617ec4ca89bb0192052a08ec05b0d5e023c049864104f207dc0e6410d9262215c3e1917d01a2016a073c5a30c71032e5f2917d125902c69bc8e4d1c8d016e08e89410162016c47640b1816224340fb81ce8163243405882d1039d02c645489b7011e024c13a87a50f524b543bc83051bde04c409d928d1125016e02388ff01ce2dcc4db810d0e2602c435180cb023a024404a808f0126228409981c70282258c674888b1bde04c42ea87710a2e42c485b90bf123a4b6c2638b5927f6016a099c9b7106a0432073c0b101ce059c09988a10a6a258a0b3c9030a6a2262099c08d136e0434073852f050e152c38980b10d4604cc0b3887f14d9059e44d8535124104ce4db8091012a45f409987c9025a204c77084c70a3222940989477111d039e4db810d0e2602c4351808d0122025446c89750a863844143854b02ce205428a89031242039c0994167821a23644ba89b70e261a8c2a18e110122023c3bd87cb02ce45f40cb889882cf0244047889b01ce0662086c167021a26544db871911520254049816910821f2c0c281b9037e14d49e241bf816226dc351811d01220254049893b130238ec71889210a5e14ec43f894e837319344db871902d221043e586a3023a25d42a18e1102f50616023896c82d30a2c4d889b7012a024c9ef8a4713490436454810d02cf011c4be414b9c42262a086c091012a37bc3b892db1c42262c058c0b11376052c4db8f59021a30941b789f6821b011c0a5891d021a14e446c89b70e261a8c1a28166821b052c05889b70d4622bc44d8f590e260d14453810d16e623640b3ce112982146ca26410d819658a4696810d11b1052e0a588a10296061444c414b8162059c0b481b91c8604b40a541b99eb22f540c2ccb9026505a60b381691eb233a20b4c0b112f9059e05889b70122024c6f787710f8245f4196834b13ee244a092c53d282902c64d880b1023a04940b3816882f7024404989311c7625020b4c091012623d471d88f882cf0494058917d12610496058809501261f1c41c8e4727be26944868931133a26dc04880930c9a57bc0f88dfa816302c44d88345024a256c4db813b0196025404988a9132a14ec29e8e310286) (q (ReplayFast.packedGroup 6 0x1b1c1b48c2301a2303c01e8c6510ae18240ce87b7285604ea006c00d0e2e034c7818317073623740e2400d8e2e0e5c7818682801700dc79e857106c2596c2b982df06861c5c1cd8c0f06e21dfc0808d17001a01a40334007a27e046cb00802b000e02f40058283006a4b4420e400b891e10ba003c02b02361abc003800b068e580422887170c9e02941c78f0d120e2c8403e8017056619a416f40a58016193c015834709f602943c2848f021e339a052c00b068e193c27d802b2c0211446329515081100ae08d800b068e1c5c0158e050cd501f61a3802d0036029c506402b857e0702006c71706c2336409f807d19c9002e08d9601047e49ac46e802b0206002c04486f1014a00348cf8359134502961b28e05062e0292044d26b06ca1c5c632800d0735002e1b2823f2c021c5c1df8145004202241d7800b08d102260108451002e0c5c0448408828b1144b00811b1c0a0f941744017802e0fea081d13f057e0d9408d8717168900ae46e823f2c02114408184f50055046e46e960108a2303c38b837b06ca49ac89f854b029206c40a28615062a0c4c1988317140a046a0a2c717181e58040a481b108a200f442f882524d6152c1b2823f06ce0decadb93c1028a0c5c90f80170436404c6128a5507ea0fe42bd4149a4d638940c080690bf505162288a050a9606c40b6811b847e48bc89b91612a9a482c08d8c2513be0abc2629458827708fc0a24135963e1eac41f413397da1ab45cf8b91026a0bd2094c23f01d1047e3638d56821304242d282f711ce1b3c352811f109d030e07e84790185049e36594c2822f332c0744109840e269a066c641186500462a280110199036e1c385c4817300f442b823f0d3a1fec44886c71a4100f6084938b047e374c01e8d370172042411f86b709ea36e41a840b9807a042402384cd0d4e08fc35b80db0d56374c4d68b7b1a5e02cc27a84f91a76325c505823d1ac638dc953891e807b045c05c8109008e1a9c2e18c25047e1adc06d869d0cf2303c0f280ab140a49ac2a586cb099a00f446a812701ee308c05e4127802a297a08bc0b90212011c11f86b709ea0d4400a8c23077d02e608480b9047e1adc0848117047a07c400a8c23008e1fe42a984a301d1045e084804701e1042608482d9047e1adc0938117144d049e08480d116e633cc11f86af039a04363cd8cfc82130424086411f841256bc022411d87be58fa08bd5bf00ff01fc086c23f1ba6340a03fc0db065201fc11f86b70d5e289c00a804a82130ca406d407f821a0c5c084823f0d6e036c3558dd30d5e02aca768cfb07be12cc33881d509e2577c26a84d72b1e42f47488223091a4ab403f83dc821b042411f86090d6d042611f8dd311ba340a081c8e50166264a07bc6a7254e4b7427140ed8c9611c2074c1b50cea19fc9eb40378e2e0d0c79e8a1906c23ebc1b885730312523401b40018002290a073c00102f1035600088648197000499d40c980020522062c0010ead030e000942c8183000498840b7999a2d3c1228c088163135c1ec84ea814b4ff41ca408793e615a42c94043a5d231546908bcd0e262c040488b6703ee021c50080612a4a010a04ac563011b24a44684087906a3482030cd2100c2347c1a88087179a187468a95131a222c044c685971842167c63a8112810f021ca898d10810f4ba46848cdd25de17fc5e68b0103fa31542d88c23008e32dc172820d145a39c40e9407dac6604fa030c06124d608fc2a588dd1a122a1c26280ab1401018603e8087179a30841a88061162e02340528d11012a2f32052c04503e202c2046cb17131a32dc0898647008a2d9c0f881b7047e0232030cc21179a0294089804503e20184058c7ab0f7e218406d40a5996e342429b8cdf03e20114688809598360482043c087012202b2043c07d179a30841a894c51a2a08fc35586b310ae1edc3d581f1010e005203ec0a5012a01f41a28351298a134c1b782f706724c9a03ec0a5012a2f34688823f0b2e346431e839100f9029605280ad847e024a052c09506a2531468a86ab047e1acc42b869d150e5344a8e8ad50ff63424950871507310256048835101e201140f8836f05ee2d9c65b8c550c8e005458b8d5f01b6215c3d18dc9145a549c1a04093979a2d9ca8d8d108123011c66e408f8d66215c3db808d060a3e1c045408d8d66215c3db87ab1819022e11f86b310ae1edc3d58a53183e0db45ff40878e2a1a943658147008a1a5c2d3896127f622c203ec345297e09541b794dd0c9e0d3460d812d15da151c4b98eb91c3101a60d1947280cf079c05e4061962e005202dc26504da46ca02bc05704d209b475a40579cd60994737401d9356374200bc017020e460200bc08700a2486c87180572456005c90f922901ee44aa00bc0572456021c028801d01164a7c90d90e32452054c852918122562b743b0936711e64a648af81ab0312005c282922508a60e9423f843080af021c0288021003a022c94f805721c6486c8529181032206bc8af9229030e062406a8505244a114c02d921f07d61ee202dd55300ce520a02bc001010e0144871921b0a0e471401c80210036007c045815300ae487caa9828f2256381c0338061022e3a8c53b801314ba1d640e883bd0e41015e043921b0036007c0458057244e460403e92291b36584a02bd21b07d20d42027d5ad0c41) (ReplayFast.packedGroup 6 0x33c2428e8f0bd23bda03cc3e7001601dc03c80bf1c96054c0ad85c11bc103a61d1803f07ce172411a80f900ee1cdc9a183d281cf0f9c2e4800b1eca36547768f41007e08d407c8f3100ee0e8c39b934326a60f442428f670bd23aac067c1d1019d038606186a50d460fcc1a880e11b160fac6c340e186a210141fc8f28818702bc06186a50d463a02061cd991eca0f7c061835081bf06f406340c986a2030c7b240af815e007436f870f2c8a36647b280c30cce0322069c1bd1bc103260058d991de63a247918f6b1ede03e411a803f055203060d48487019102fe00580f901e636ea057c48d003a002c02696451e6e36647798e8901f208d4057810f0f0a162c26083e7089201dc39c93c30fca4a146e68af103ae3d52057d6451cc5013605f8d87009a35ca020c00b046608c46bd401d803a1a943518ac1003a03041ef85ff083d007606083e7015e002c37486a50dd61b7c35386e701a61044b278d991de6010406f80c72c563ac4070801d04c22302070c15f1cc5037e06080d3082224f2069c0c101a6107a06bce130419034e35186a50c42047406040cd9b2a1a9489986a7037a3eac6b440c196ae0d440628d9901860302062c6a50d460a52057cefd00161a943518ed71afe01040628f0d0c4e188420883e70b923bfc78480af00263554065c737268641d2057c00b1dae03e437486eb0dbe1b9c4cf80af1e1e0b3c242815b128d03160058ed70476073a061c40f080a3cda060cf31080e3d9205fc041007e39e2057c0590a1d02a678e830b1e11029e2fc8ac0814b1a8c668409d841e0e7a005c00b013a1a34a1783108017002c34580a50bd613ba052c09d014e0e3c73186a300161a9434580a4814f002c35286a30d163c34052c67105290276346809d057a149a04ec00b1ac23a9408e86a30d4a0d4431382951ebe11946cc400b8d4a1a8c310800a81131ba436f85612c9101fe35286a7134202ccaf1400b8d4a1a8c560809d1e1a0e1403f86df00164224044400b813a01fc0528f0d070a01a436f82df00160222052c6a50d4621e204ec0690d4a1b7c3518ac10646027414f8e62813b1a8c3528ac100fe022635186670f8a3dba03fc6a7002e08fc3338c731edd01a6353809b013a037c07080091d9e3d543358f6f0c5e25ba033c7d51bb101867ae8017802e018401e885716e601a4362806728a62f92030ccf30d5e087401e88610fbe001c627807f06fe0e04154834b10ba20cc42b87b710aa08fc030812f19fa048467c89710b460b4c4f686ab011230543d581fb069e1a140f982290bba177c32a83a9019502261a28205038501fe068806100fe0dbc17b83151e0252fc51d86e5059248fa03fc017002a1abc01e88570f6e2dcc34e8c050ff618ec52c87ab03e2507a030c6af043a005c030801506a2005c754800700c200f443087df10be209442b87b70ee62dcc34e86f500fe33a462792f106fe552c1c0858303520aa425284a112e233f406180c5067e10b440f80c106b6156c0fd817302ea065a03fca9b007a215c3db85a516e61a7436287fb0c7619045ad810914b236a43d5406199e600f442b801716e61a740c7803d10c21f7c42f882510ae08fc00b806108a23aa42e48b73000e33a462781bb00fe4bc41bf80af0b061b84371849f094a32ac4b88cfd01ce18ca03fc017047e2dcc53c879b1439018603080bd03e2005c7cb803d10ae2dcc34e807d8ff6019e36886c502522f92030c00700ce301403080f080cf005c01e885716e61a7403487fb00ce52ba034cb730d3a338c3fd40678d3a005c5b98061007a215c6d2806680c3005c01e885710222dcc1b782f7022a09540308069002e2dcc01e8857102201841b782f7022a094c336864f280e1c340c086e3095e11b4054877e80c30dbc17b811504a61f6c0b7866d07ce1bd4212807d280e152c290851500c101f61a2864f092a01f42578dcb015237ac52d862280fb1b2c1b981830dbe4fea034c069264e56c4278406986de0bdc08a82530fb619b432786cb03021e342578dcb015211b4374826b264d019e61487fa809f0334598403792ca53ca01ac6611e42546c78c4017800e005c35780350b2e0d2464d804a806b03442cb8f590c2208fc00b80bd03e200d43df886100fd00d609a80e8802f00f442b87b71eb21a742cb8965002e02f40f8802b0c221fea015c44d0f56301a00bc5450c9e2c142a29596800f2374003400d8d5e011402791d4800f00341a380070e2e0d9400b82f729aa04245a24017802e001c006817d181e02142a4401786ca1c5c8448007002a003432686a5002e3c5c184401785864f04148400d800e303c00b800d12ca0d9489f88dd002a192c611802b062e230a015cb73047e268ca7894e28033192c46981471e16151c1248018802f2374607800d199625942a9869d286e00f2006c0070d4a170a005c70f09361c32003c0ab007a215c3db800d1c0a44fc6c2871706ca2d1446e800b181e1bd400383e700c21b1c34e8d8907360d1c00b94af2a45005e05f816a801b0d9438b90890e2e1c343318007001a0d1c00b8dcb05be035c1cd8089020e0f7c20d40179e9a3cb41468eca801b003437886ef077e565c1df94af0e2e1c343318c0f0dea001c1f380610d8e1a741b48c2316e61fec42b807e801b52bc38b870d0cc600341df800b181e1bd400383e700c2)))) (q (q (ReplayFast.packedGroup 6 0x4bfc15089fb007e019a026c009003a01740b1810700161ba435286eb0d461b9c026805f047e0ab43e7831f077e11c420b8f6480bf002400e884900b901360268009003a01740b18065052e017c6234065809a002400e805d0852058c00586eb0dce1a2c03f856109d60a8414c8499058a31e202fc01d0d164c0414b404d8ca2152c026823f10f5013600586eb0dce002400e805d0852041c0d788cd05321a9c02f84470099017e00b8b5e80bb1e44004801d0dd21a9437586df0d461b9c02e835100be05840328627018d019635286a70c1a33ca02fc01d0dd21b9c1c381770179017611f8009007e007437486eb0dbe1b9c345934d018d00fe00e86a702c20502004c009002725acb218f0c8013002400e80131e1a0174782805f1dfe00fc784405f9e0a0d441f48efc80bb042c42d401386a23bf42018f0880130174782800906a2004c1ff8efc802713fc004c01d00123c3420a963e8013002c76b805d0012007437486df0d46166c2c88107059a0b2446d801280bb007435286890d46010420b84131e1a029c00e8041082e3c3400482c9011212e2020c6a50d46189c35186a507d900fe00e84151dfa0ff41a8401d8d46073402e803f003a017c02080cd0d4a1a8c353823b045e3a9c758862700ca054c1538ddb02b63aaa032c5c91d3a593439b934303d20f7c750404180ca002c352803f00ba00743518ee91d6a3a3c0208ef30c4e3b7c2e4800b07be3b8c0f48ac30fe9019600e800b0d4a019410681df28aa09846da805900d23ba46bd8dbb1dbe378422b8401129a056c7764069ac7201940ef8db500b200e4352820d04c2515402e803f003a1a8c034823b045e3a9c6d98e9d1bb63ac46c7845708021d2c4a1894d100e3a840ad8b690bce3d9a034c01d00ca5154b1c81df1b6a00e4352820d04c2017401f86a31b2235d46b28d870082363c22b8d990e96250c31388071b160f9c5b485e71b390196351803f039a017e02f80651ae608bc7334065846a252202fc00b1af639bc1158e8e80bb00fc00586a50d4618845608d991de63ac411781cc807f002c35286eb0d461b9c01f862115823c046cc8ef300ba017c7448299046a2aca02fc00b0d4a1bac37381dd01ad01763528261041a002c7798e8904c63b3a02bc21d039e07e4284403fac7e015c01f801d0d4a17ac2f98d991ebe3dbc02f81cf046a3c347448c4905960c2c79b8dcd1e46386c22b81a501a9015e01f85c9003a002c7798ee91af617ac2f480fb1dc63bdc1fa8ed706163b6c70482b7034a000476f403f803a002c37486a50dce015c774805d05963b7c238803f1b75017600580571af61a8c73782390399015e02b823b2c71015e00e8d910dd21a9437381cf046e35cc16584711aca361c01fc457047e029200ec057003a17fc20f83df007d015e062801c809b002c02b8dbb1b5e098c6db403fac7a0076345801d09164e0200ec09b003a1a94351803f1eca3a1420880e70c4100fe057809b07ce00fc00e800b00d201740268065010601dc03a873700f239bc6aa8e6680f30f9c00580bf1d1e08ac03c407580164d0c9a9809d00ea030a04ec00b1cde399c735822f271d020e1f3809d0e6e4d0c9a9808307ce002c06080c39dc63a3c76f83a30456033a060c3e700eb08d4b29807520ea3a72032c01d013600fc057806900ba01341f38065061601dc04e873726863bfc83a8efc813b002c72580bf1c8101de0878cc480cb0b1c1f3800b0dd61b9c14c80770e6e01941f3800b0dd21a9435186e7017e392c0d68c790faa027402540bf846a570203bc00b0dd61b9c14c83e72686020c03b8ebd20ea3b02041c3e71cf641d473c4077a6860f9c00580771dc641d476f407787ce1a94351823501f20a9413180770e7e1ec416a837b0095017603480af01360f9c01f801d001610447798e89009a08d407c80770e6e1ce49ae93532786594c758805d1d9e020c30a80bf1ede18bc7aa405d80ba043c731405d998a266470d805d0fa638f205fc00b08223bcc572892f08924a146e6406981360f9c00e80bf009a02bc2088e8900163bcc11a80f900ee1ce49e185c9007e1ba437586df0dce01a40de80c70186015406040c39d12002c77986a50dd61a8c37382a11b9a012c3ea83bf08924a12060c0c103663ac2060c2c72ac2093c018830b272102fe04d841f0b925912057c6a30d4a3664310811d01371a9435186270192366203ac00b1dc6594c750403f815e172400e80c301c20f9c01f8d731cf63a140268e79019601960058e6f01f201d40ac8e02807f03841f380c3015e1724005868b007e35ec6cc8d831b1601946c383a3017e08a404d8d74817f00fc0708d991b0e02bc0618d8b001635ec1f385c9017e35d457f9652817f362c6c383a300ca360c1f385c90d16026e2f48d9d090a0f449d084eb001635ec246809b259235bc6b281af044a31e204dc1a51ad500fe07083e7018602bc2e4800b007e02fc7718f491e2a08d407c82a900ee1cdc9a996531d4217a47a581cb01823b047a2809b0582091c72a40bf807e02bc06180e101ce0f9c2e4800b083e02fc76f823501f201dc39b934326a6594c74e85e91b5a3ce205fc3e70b92002c1d180e91db603c41158ed71d1e17a477b8e4b01e602fc069815f0b8103ce15b800b0002069470440f1807e0f9c2e4800b00f21cdc9a1935307a2) (q (ReplayFast.packedGroup 6 0x14ca57889080a714e429a800300a6017441b8d2680c300f442c805d1b821a74303872a80a70174679404d80ba014a00bcdd30d62215a003c05d0099000600b80010d5e001c023804a8003005c0238001002e08f40f88067099e000c030823f17aa1c0c08b4001802e08f451e8059008e13340004067802e011c01e8859002e1a740338003023e01a66118cca80cf005c00386af099e02f42b5804a80cb42d400140638f5607c411e405d80c6011c02e406381a200f442b882b047e01740c981fd26f233f202fc54708e10176059803d10ae20ac11f81f926f22df2029c043009b011c6794043809a0d1417b808500860f9c0298ce92b7e33e42d1805d1a0208fc01e80170d56215c42e88551a0631cc990883324b2214417685db2c4e0d2c31f87b908ba045202ec0852b7e014c974817f10d2199c639805e80a702144388d010212021467c834505ee340411f803d002e215c42a8d0318e64c8492c885105da0d2c3a2811512c2090c21293de80870134042864d068a1b3c41d804300a633e402e8d01047e005c6818c7310a20d2c49b405d8052018c0928d031956186c0014053821209bc6804043809a021402986c500ba09bc021817f0cce31cc02f82f70636558a02fc141033a432202ecce916e60d143678d01047e00f40848017144e538c42a8d0318e61c7c3a292592c4e1be40014053810a239c1a282f725d2340401e8109000e215c42a8cf90c4a340c990925905da144c3a240438c9a0d1417b8042809b34f40428cfc8087081c12a94d91cda076201acda7000500a601a88e125de4ba40148f5900061b1c0219477039e0b949c585631ab62344026809506960c2c30f80b10ade13c434f860510a635f42978141124a09340ab815c809b158c564809480872384974804313e605c2021d2ef2b52105c5e5810b00362c142c289cd07a900d6014805d041900a6365871900860134014809700a600d2014c8d10ac6017c38c8595009a23847d68d770dda1bc401496252b4e513412f405f809a123c02187190b16163cad38d291e5a459c335404d809a4bbc2b194b50932179c221405daa260252026c04d00f6106c1a8404d8086238497784290eca56a2021c043009a158c75d404d8086090497482ea8087039402680431609013602686ed0de20a642a280e500a6021c02f805d0ace52d43c0808c80bf03940268053020256a202ec0ef190a547a029c1050b0a3eb4a5a848f1c3901360728b0480871bb47ce40018002049a020c0011c9d00fe0008616806f00040f6403580020a4a00ec001254d004e000869a801753c43fd400989ee0d42001c00327163372001c003179a30840048d1f19ba002c0f8823d008e02b2005c7ab0f7e218401e4009979a30840048c5500860b8c0968e3719b9000e0488b67001231545438bcd0d42000c69081cf03ee00bc65b8c2319b9000e00186f50086347a001c003002e011c01e88570d3a34245b38a87067e3462001c23f0006024c00080090d5e1c7c001800b017218ec70881130a8e3372005c0010a5e21fc2a940038d5e002c004871f0d9e0d140a1852f1a42346466e8d2d0005002e6908a871a121b0c01e88570d3a534456a40098012342401f8bcd01224ba468f803d10ae27c4009800b254200da009c01d01224ba468f80071a4208fc00980b9271600d201fc03f0e3a2f3404892e91a3e001c69086cf06862744020403f979a02449748d1f007a215c3db80071a421aa405e81f10602022c17783431cda077c6e4865e803b007404892e91a3e001c69086c3007a21644f88b65150a04ac65a401d979a02449748d1f007a215c3db80071a4200fc00e404196ce1a1c688403f800215143258b67039a185caab8c20803b2d943438d0e8033000409b4009a5d2347c068857725d2347c0038009072202e2004d2e91a3e001c690803d10ae1b4c0048cdd008e002c0098c1f16ca37b468740138da61b0c12b8b6080174ba468f80071a421aa411f808f03e2006405e4009a5d2347c0038d210d860bdc1ae834310360c540f09501008e042466d825719ad000e11f94c91121000600480010dd21a9437586df0d461a9c373868b000605040058671007d002e6ff801c8007002400e868b269a007400981610006002435286890d46002c5d88ac08027004c004403f9582037a004c6a50d462d5c14a8041003a002446f800b80021ba437586df0dce037a004c35100021a943518b57052a3cdc1fe8f5e80031a9435180011a0a2d5c000c3e700063d9c0058eed0556385c00e86a50d121a8c0048415082e3d047988f5b01fa18842e485fd0002069405440098d463d943528ac10006002c7768f65003a1a242fb806d1d0a08dc0e740038d1613b400e86e70dd6000c352820d00a636d4005802901fe3cb4036868d17f20c52001c003037a0134004801d00161a9437586a30dce3a143ea82a1088e3972001c003003a1a2c9a686a7007e0504373800b0dd60174150804d0d4a1a8c033405d807e1f3c00e403f809a002400e800b0dd21a9437586df0d461b9c0b08dd91bc2031c11b8b0f0b6637a2001c01d00161bac373803f1dea000a01fc76b0039000e00e929f003a002401f8161009a01740018119009a1a9435187d48007002c6ec8de104da000a02ec6a30d4e2d7201fc04d0012007400586a50dd61a8c35386e7070e) (ReplayFast.packedGroup 6 0x20c3338063034210ac0384007800e4e2c000801f000a011c266802d0dc21b8ca4c941e800f000400380591dce4e2c029804700f604b402a800b0d8a12ec045806100760872003c047003e09749c5800100420244266934509ca12ec3768003013a001c2d285c500c6462c06d8154800f18940538092800b00040238005003e006c010938b051e024471b805100b201540e3800f000e127c033831f011a03ac7e1400f8002001400d801f00420a3c9c5804703aa00540418667063e02241729210800f071c00586c5007200842d8807b001e11242a3864b00be234cafc8735011e036408893db002202b400383c701521f9c7e08f771f7a1d1c9424007a2e641cc32e80068023016c003400f80a612ec030918d1f9209f40204005800a4d147168011001e071c25d808b010a4302002c001008e13340028123002616946e489c48027001403580119c6e04e4002d623099a003c0008e5b000a1e240238c2300a604b400880650a3a01e4363808080231334037800f0002396c266801305de01f4096800500a6308c023801114c60ad47a1808f03e201e44c3809480231f3496f8074801f00042668e5f1c6e35b400a86db0006003cb1193610272125c1ec80a501ba298a007c00103aa38dc035813c8003011c6b686e30a5e000c2a380010d7217fc007860503f21b1c024400f9ada150c00092e90dc64a340e380470db6133407b80030d8e151c29782e50c0a271c8b28e49297a1532000c0470096003c018801f099a35b436d80470a8e02d400e8037010e00040018e6d0136005a007cd6d008e1b6c26680f71ada151c02380872846000400186c70a5e1bc4013816f108600443bc803d05ee003cb11802b1fe2580a015c02b00660a3a007c091032e0654098800e807b23a4b11402d8cb239b410a80a304b1009e6b68547008e009c9c68e368023011c00840279ada151c02380870002005e00b80118022009c0274017808e015c00b402783fe000c363852f0059005e6b68547008e021c00186c70a8614bc3788027002e00b64078986804f021ca1180010d8e00b401382f7067651cc95e834b048601cc02e40278d8e013401e803f20f601140488317004e09ec03440458262028496b9478805b021c0b9906319be003a015cd6d0a8e000c3788047013200b400d809711f6084c0578045005601dc03f8b4d00d902be6b686e3099a4a3404f84e28083038c02040438b62010a049c00b011612ec90492470856024a050ca21033600f601e80a1007d029e0538be114122a642ea8c2e814f029c0e740ad879a0d42054c3ef06a1029e3058350814b14142ba409d8a0a111204dc5050319000e29f800280cf151c07640618d42003c6e3405b80c2016c8468263212d016e02d888880a7019c001853500a5019e0068837008214e40294061a36641f413291bc80bb019c03088b700b900060008d40812b00040994093800202da007c001001d02460008a108077000401d408f8002351a046c00115c1022e00085f0811300045fd408780021e0a042c00102a1020e00087c480ff0004b07407d800253f203dc001299d01e60008b7e80ef00044af407580022442036c001115901a60008bf280cf0004622406380023342030c001197d01760008a6e80a7000454e404f800228da026c0011721011600088f08083000469a403f8002302201ec001166500ae0008934804f0004568401780022ca2008c001149500360008d00801700046a6400780022e0a002c6cf05ee004a000c0010022002c00380050b4a051c0f8803f009a30dc042803d10ae1edc11f869d099e05ac0018531008a034444887ab009d00160058007010a002c0028053000d0016002800100222a2c0068017199e02e200bcc230015001600580170d9e001402e40178082000465d803d10ae1edc0058011000e08fc357823d03e205ac00b802b1f0e009a020c003007a215492c80110002073c006804100ba00f442b87b710b21a740308641023e05ac0fb8bd480bb389401f400d80160214003400b807e001c005800d009b0424712400d807e002c73682f70619002e01e885700222dcc0008c370d3a002c00380d10f6e30543d5942b03e206741aa803f000e003418b80f4808b534c3fd4041946a28e45178d0b146500fe01f803d10ae1edc3578007043a01040268bf100c6313a015c04503e200aa020c001000e1abc10e803d10c21f7c42b87b70082557c0318d028083001c01f804d00d900fe01f94f100d200fe11f803f002222440208b7300ba154a020c011008100fe008803d10ae1edc0008007039e1a74a69814d007e019c3fd804198462dca01fd4d3007a215c34e804503e201f402281f114fe00fc66940118082308c00840678cfe1b145c094c717cd004600080111a050106000803d10ae00446698d4f17d60db454f403f807a215c3d1840b153d004611f86c30d5200446d3803f199629b4401403f8022369c611823f29e24a844484011800e1934033801100821b3c01f824b0a5e08fc14d4041800e019c008804503e219341a38041047e374c42b87b70d8600ac02281f101a229b40da4067800e0344026823f1ba621843ef88570f6e019c036c0851829019e031955f189d018651a8be52aae295a02ec007010a014e267823c800f001c02e8a94800f019c029800700020182033c007047e))) (q (ReplayFast.packedGroup 3 0x73c00195d90bfe0432003c007000600142bb85b11a062f040e7871303fa4a340e38141033a37546d28986800f16c46d28bc10d86073c00181fd0ffa261c2ff8024800b4ba4001c00d0003000c3eb80010006124400286190e1235b471b86ed027a396c94d400580061e8435c4003800e588c9b08497000a011c05d80ab1ada000c5ca80a4800f3acc26680470002001c00585c50b8e16a42d28d6d1c6e000c9c580070122000409e809f2bbe1c247be82dd002a105405280830cce06bc0cf400b9b92082c09e8e1f0039001e9c580010042011c0298007184635b40ea80150dc61b6c3788003011e01f4459809d0016) (q (ReplayFast.packedGroup 2 0x2dcc29a80348007001c67980050006073c011800b028227e40ce800d19d2071c00490c2801b000c0028023001627e4075819d10762f040a08719005200d4681959f182a003415d801913da0b947c9400d800a313c0218cab16b607dc017400b8006008c18d928d0dc2533438480f5131d001e0038ce91782) (ReplayFast.packedGroup 0 0x8a7b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38778 : (runProg 6 (evenMask 217) (s38778,get4 s38778 0) p38778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h42 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38778 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z6828,(R u1 Z4 1)⟩,⟨Z885,(R (R Z4880 u56 56) u120 120),Z7641,Z885⟩,⟨Z1831,Z5535,Z1831,Z1831⟩,⟨Z2668,(R (R Z6176 u16 16) u75 75),Z2668,Z2668⟩⟩,⟨⟨Z185,(R Z3976 u78 78),Z6957,Z185⟩,⟨Z1106,(R Z5029 u78 78),Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R Z5683 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6382,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4276 u42 42) u90 90),(R (R (R Z7192 u16 16) u28 28) u75 75),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2266 u42 42) u43 43),(R (R (R Z5786 u42 42) u56 56) u120 120),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R Z3233 u64 64),(R Z6544 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z625,Z4627,(R (R Z7451 u16 16) u28 28),Z625⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5309 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5992 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3491,Z6722,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,Z6864,(R u65 Z23 65)⟩,⟨(R u91 Z954 91),(R (R Z4915 u78 78) u84 84),(R Z7753 u28 28),(R u91 Z954 91)⟩,⟨(R Z1869 u108 108),(R (R Z5563 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6236 u16 16),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4083 u42 42) u78 78),(R Z6995 u28 28),Z267⟩,⟨Z1128,(R Z5056 u78 78),Z1128,Z1128⟩,⟨Z2035,(R Z5709 u42 42),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6422,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4391,(R Z7246 u75 75),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5198 u42 42) u90 90),Z1447,Z1447⟩,⟨Z2336,(R (R Z5836 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3317,Z6592,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),Z4688,(R (R Z7485 u16 16) u108 108),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z5353 u42 42) u90 90),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6029,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z6750 u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,Z6892,(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R (R Z4944 u78 78) u90 90),(R Z7823 u108 108),(R Z996 u28 28)⟩,⟨(R Z1920 u117 117),(R (R Z5595 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),(R Z6294 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4138 u84 84),(R Z7077 u16 16),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z5737,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3124,Z6466,Z3124,Z3124⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4459 u56 56) u120 120),(R Z7306 u16 16),(R (R Z489 u78 78) u90 90)⟩,⟨Z1499,(R Z5254 u117 117),Z1499,Z1499⟩,⟨(R u126 Z2382 126),(R (R Z5860 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,(R Z6638 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z804,(R Z4744 u78 78),(R Z7518 u108 108),Z804⟩,⟨(R Z1734 u42 42),(R (R (R (R Z5379 u42 42) u56 56) u90 90) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2608,Z6068,Z2608,Z2608⟩,⟨Z3589,(R Z6782 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R Z6917 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R (R Z4999 u56 56) u78 78) u120 120),Z1076,Z1076⟩,⟨Z1959,(R Z5648 u117 117),Z1959,Z1959⟩,⟨(R Z2850 u56 56),(R Z6340 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4197,(R (R Z7133 u28 28) u108 108),(R u71 Z326 71)⟩,⟨Z1222,(R Z5136 u84 84),Z1222,Z1222⟩,⟨(R Z2185 u108 108),(R Z5767 u42 42),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3201 126),(R Z6504 u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z586,(R Z4558 u42 42),(R Z7393 u108 108),Z586⟩,⟨Z1583,Z5286,Z1583,Z1583⟩,⟨(R u107 Z2432 107),Z5942,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3424,Z6688,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4828 u42 42),(R Z7591 u28 28),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2640,Z6126,Z2640,Z2640⟩,⟨Z3620,Z6806,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,(R Z6835 u108 108),(R u1 Z11 1)⟩,⟨Z909,(R (R Z4895 u56 56) u120 120),Z7680,Z909⟩,⟨Z1835,Z5540,Z1835,Z1835⟩,⟨Z2675,(R Z6190 u75 75),Z2675,Z2675⟩⟩,⟨⟨(R Z191 u84 84),(R Z4010 u42 42),Z6964,(R Z191 u84 84)⟩,⟨Z1113,(R Z5034 u78 78),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z5689 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),Z6394,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4296 u90 90),(R (R (R Z7198 u16 16) u75 75) u108 108),(R u71 Z366 71)⟩,⟨(R u91 Z1369 91),(R Z5176 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2304,(R (R Z5820 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3257,(R (R Z6554 u28 28) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4638 u56 56) u120 120),(R Z7458 u16 16),(R Z647 u78 78)⟩,⟨Z1640,(R (R Z5330 u42 42) u90 90),Z1640,Z1640⟩,⟨Z2488,(R Z6000 u98 98),Z2488,Z2488⟩,⟨Z3501,Z6726,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,Z6869,(R u65 Z27 65)⟩,⟨Z971,(R Z4926 u78 78),(R (R Z7764 u28 28) u108 108),Z971⟩,⟨Z1876,(R Z5573 u117 117),Z1876,Z1876⟩,⟨Z2722,Z6248,Z2722,Z2722⟩⟩,⟨⟨Z289,(R (R (R Z4111 u56 56) u78 78) u120 120),(R (R Z7038 u16 16) u75 75),Z289⟩,⟨(R u7 Z1137 7),(R Z5065 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u56 56),(R (R Z5713 u42 42) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3019 57),Z6432,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4400,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z5206 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2345,Z5841,Z2345,Z2345⟩,⟨Z3322,(R Z6602 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),Z4704,(R Z7491 u28 28),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R (R Z5363 u42 42) u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),Z6040,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3533,(R (R Z6754 u28 28) u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z6896,(R u1 Z43 1)⟩,⟨Z1041,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z7836,Z1041⟩,⟨Z1924,(R Z5611 u42 42),Z1924,Z1924⟩,⟨(R Z2795 u56 56),(R Z6305 u16 16),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4162 u84 84),(R Z7081 u16 16),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R Z5108 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R (R Z5744 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6476,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4504 u56 56) u120 120),(R Z7322 u28 28),(R Z514 u27 27)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5260,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2396 u78 78),(R (R Z5867 u56 56) u120 120),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3378,Z6646,Z3378,Z3378⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z7562 u108 108),(R Z808 u78 78)⟩,⟨(R Z1738 u42 42),(R Z5392 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,Z6084,Z2613,Z2613⟩,⟨Z3595,(R Z6788 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,Z6926,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5006 u78 78),Z1082,Z1082⟩,⟨(R Z1972 u98 98),Z5657,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6352,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4236,(R Z7147 u98 98),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2226 107),(R (R (R Z5771 u42 42) u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3205 126),Z6514,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4567 u42 42),(R (R Z7407 u16 16) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1589,Z5291,Z1589,Z1589⟩,⟨Z2437,Z5958,Z2437,Z2437⟩,⟨Z3430,(R Z6700 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4846 u56 56) u120 120),(R Z7595 u28 28),(R u65 Z853 65)⟩,⟨Z1819,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1819,Z1819⟩,⟨Z2646,(R Z6138 u98 98),Z2646,Z2646⟩,⟨Z3637,(R Z6810 u98 98),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R (R Z6844 u28 28) u108 108),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4901 u56 56) u120 120),(R Z7696 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1850,(R Z5545 u42 42),Z1850,Z1850⟩,⟨Z2682,(R Z6208 u75 75),Z2682,Z2682⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4038 u56 56) u120 120),(R Z6978 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5040 u78 78),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5696,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6408,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4308 u90 90),(R Z7204 u75 75),(R u71 Z370 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R Z5183 u84 84) u117 117),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2316,(R (R Z5825 u56 56) u120 120),Z2316,Z2316⟩,⟨(R Z3263 u123 123),(R Z6568 u28 28),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z657,Z4651,(R (R Z7467 u16 16) u98 98),Z657⟩,⟨Z1650,(R Z5338 u90 90),Z1650,Z1650⟩,⟨(R Z2501 u108 108),Z6010,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3508,Z6735,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R Z6884 u75 75),(R u65 Z31 65)⟩,⟨Z977,(R Z4931 u78 78),(R Z7798 u98 98),Z977⟩,⟨Z1893,Z5580,Z1893,Z1893⟩,⟨Z2738,(R Z6264 u98 98),Z2738,Z2738⟩⟩,⟨⟨Z296,(R Z4121 u84 84),(R Z7053 u16 16),Z296⟩,⟨(R u7 Z1145 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,Z5725,Z2061,Z2061⟩,⟨(R Z3092 u64 64),Z6442,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z452,(R (R Z4411 u56 56) u120 120),(R (R Z7267 u75 75) u98 98),Z452⟩,⟨Z1484,(R (R Z5232 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u62 Z2351 62),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,(R (R Z6614 u98 98) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7504 u98 98),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6048,Z2560,Z2560⟩,⟨Z3550,(R Z6762 u75 75),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,Z6900,(R u65 Z63 65)⟩,⟨Z1049,(R (R Z4969 u42 42) u78 78),Z7848,Z1049⟩,⟨Z1928,(R Z5615 u42 42),Z1928,Z1928⟩,⟨Z2825,(R Z6316 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4171 u84 84),Z7096,(R u7 Z317 7)⟩,⟨Z1193,(R Z5113 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2117 121),(R (R Z5750 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),Z6488,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4524,(R Z7333 u28 28),(R (R Z519 u27 27) u43 43)⟩,⟨Z1557,Z5267,Z1557,Z1557⟩,⟨Z2411,(R Z5871 u117 117),Z2411,Z2411⟩,⟨Z3385,(R Z6660 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4780 u117 117),Z7577,(R u1 Z814 1)⟩,⟨Z1788,(R Z5396 u90 90),Z1788,Z1788⟩,⟨Z2626,Z6100,Z2626,Z2626⟩,⟨Z3610,Z6793,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z161,Z3878,(R Z6937 u16 16),Z161⟩,⟨Z1092,(R Z5011 u78 78),Z1092,Z1092⟩,⟨(R Z1976 u98 98),(R Z5665 u42 42),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2877 u117 117),Z6359,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z334,Z4248,(R Z7163 u108 108),Z334⟩,⟨(R u57 Z1242 57),(R (R Z5151 u42 42) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R Z5775 u42 42) u117 117),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3209 126),Z6524,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z606,(R (R (R Z4577 u42 42) u56 56) u120 120),(R Z7427 u16 16),Z606⟩,⟨Z1594,Z5296,Z1594,Z1594⟩,⟨(R u107 Z2444 107),(R Z5972 u16 16),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3451,Z6712,Z3451,Z3451⟩⟩,⟨⟨Z864,(R Z4861 u42 42),Z7617,Z864⟩,⟨Z1823,(R (R Z5518 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2655,Z6152,Z2655,Z2655⟩,⟨Z3645,Z6816,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R Z6857 u98 98),(R u65 Z19 65)⟩,⟨(R Z938 u27 27),(R (R Z4907 u78 78) u84 84),(R (R Z7743 u28 28) u98 98),(R Z938 u27 27)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5550 u42 42),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2694,(R Z6224 u75 75),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4059 u78 78) u90 90),Z6986,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1124,Z1124⟩,⟨(R u71 Z2022 71),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z6412 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4380,(R Z7232 u75 75),(R u1 Z392 1)⟩,⟨(R u91 Z1427 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2321,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2321,Z2321⟩,⟨(R u126 Z3302 126),Z6580,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z677 u30 30),Z4676,(R Z7481 u16 16),(R Z677 u30 30)⟩,⟨Z1655,(R Z5346 u90 90),Z1655,Z1655⟩,⟨(R Z2505 u108 108),Z6022,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3519,Z6741,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z6888,Z35⟩,⟨Z986,(R Z4936 u78 78),(R Z7810 u98 98),Z986⟩,⟨Z1898,(R (R Z5584 u56 56) u120 120),Z1898,Z1898⟩,⟨Z2745,(R Z6280 u108 108),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4126 u84 84) u90 90),(R (R Z7072 u16 16) u28 28),(R u7 Z303 7)⟩,⟨(R u71 Z1158 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z5732,Z2074,Z2074⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z6456 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z470,Z4420,(R Z7290 u75 75),Z470⟩,⟨Z1495,(R (R Z5244 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u62 Z2364 62),(R (R Z5854 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,(R Z6626 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z790,(R (R Z4724 u56 56) u120 120),(R Z7512 u28 28),Z790⟩,⟨(R Z1706 u98 98),(R (R Z5375 u42 42) u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2590,Z6056,Z2590,Z2590⟩,⟨Z3566,Z6772,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z6911 u75 75),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z4976 u56 56) u78 78) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1940,Z5636,Z1940,Z1940⟩,⟨Z2839,(R Z6328 u16 16),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7114 u108 108),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5763 u42 42),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3197 126),(R Z6496 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z555,(R (R Z4542 u56 56) u120 120),Z7338,Z555⟩,⟨(R Z1578 u27 27),(R (R Z5273 u42 42) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2426 u43 43),Z5910,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3412,Z6672,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4795 u90 90) u117 117),Z7586,(R u1 Z828 1)⟩,⟨(R u107 Z1793 107),(R Z5403 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2633,Z6114,Z2633,Z2633⟩,⟨Z3615,Z6797,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z165,Z3882,Z6948,Z165⟩,⟨(R Z1101 u30 30),(R (R (R Z5017 u42 42) u78 78) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),(R Z5670 u42 42),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6370 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4263 u90 90),(R Z7182 u75 75),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5155 u42 42) u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2261,(R (R (R Z5780 u42 42) u56 56) u120 120),Z2261,Z2261⟩,⟨Z3229,Z6532,Z3229,Z3229⟩⟩,⟨⟨Z618,(R Z4582 u42 42),(R (R Z7440 u16 16) u108 108),Z618⟩,⟨Z1603,Z5302,Z1603,Z1603⟩,⟨Z2459,Z5984,Z2459,Z2459⟩,⟨Z3456,Z6717,Z3456,Z3456⟩⟩,⟨⟨Z877,(R (R (R Z4865 u42 42) u56 56) u120 120),Z7630,Z877⟩,⟨Z1827,Z5524,Z1827,Z1827⟩,⟨(R Z2663 u123 123),Z6164,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3661,Z6822,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R Z6829 u28 28),(R u1 Z5 1)⟩,⟨Z887,(R Z4885 u117 117),(R Z7650 u28 28),Z887⟩,⟨Z1832,Z5537,Z1832,Z1832⟩,⟨Z2669,(R Z6178 u75 75),Z2669,Z2669⟩⟩,⟨⟨(R Z188 u84 84),(R Z3978 u84 84),Z6960,(R Z188 u84 84)⟩,⟨Z1107,(R Z5030 u78 78),Z1107,Z1107⟩,⟨(R u7 Z1995 7),(R (R Z5684 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6384,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4283 u90 90),(R (R (R Z7194 u16 16) u75 75) u98 98),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5171 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2267 u43 43),(R (R (R Z5787 u42 42) u56 56) u120 120),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3234 u64 64),(R Z6548 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z641,Z4630,(R Z7454 u16 16),Z641⟩,⟨Z1633,(R (R Z5310 u56 56) u120 120),Z1633,Z1633⟩,⟨(R (R Z2480 u16 16) u64 64),Z5994,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3495,(R Z6723 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3760,(R Z6865 u108 108),(R u65 Z24 65)⟩,⟨(R u91 Z958 91),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R Z7754 u28 28),(R u91 Z958 91)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5565,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6240,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R (R Z4084 u42 42) u78 78),(R Z6996 u28 28),Z268⟩,⟨Z1129,(R Z5059 u84 84),Z1129,Z1129⟩,⟨Z2041,(R Z5710 u42 42),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6424,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4392,(R (R (R Z7249 u28 28) u75 75) u98 98),(R u65 Z421 65)⟩,⟨Z1459,(R Z5201 u90 90),Z1459,Z1459⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨Z3318,Z6594,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),Z4692,(R Z7486 u16 16),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5357 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6030,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R Z6751 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R Z6893 u98 98),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z4945 u78 78) u90 90),Z7825,Z1023⟩,⟨(R Z1921 u117 117),(R Z5598 u42 42),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),(R Z6296 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4140 u84 84),(R (R Z7078 u16 16) u108 108),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R Z5102 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u120 120),(R (R Z5740 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6468,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4460 u56 56) u120 120),Z7309,(R Z490 u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5255 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2386 126),(R (R Z5861 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z6640 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4748 u56 56) u78 78) u120 120),Z7520,(R Z805 u78 78)⟩,⟨Z1735,(R (R Z5380 u42 42) u90 90),Z1735,Z1735⟩,⟨(R Z2610 u98 98),Z6076,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3591,(R (R Z6783 u16 16) u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,Z6918,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5002 u42 42) u78 78),Z1077,Z1077⟩,⟨Z1960,(R (R Z5650 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2868,(R Z6342 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z327 71),Z4208,(R Z7135 u28 28),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R Z5138 u42 42) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5768 u42 42),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 Z3202 126),Z6506,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z589,(R Z4559 u42 42),(R Z7398 u16 16),Z589⟩,⟨(R u91 Z1585 91),Z5287,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u107 Z2433 107),Z5950,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3425,(R Z6691 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),(R Z4834 u117 117),(R Z7592 u28 28),(R u65 Z847 65)⟩,⟨(R u107 Z1808 107),(R Z5411 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2642,(R Z6130 u28 28),Z2642,Z2642⟩,⟨Z3632,Z6807,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z6837,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4897,(R Z7683 u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,Z5541,Z1836,Z1836⟩,⟨Z2676,(R Z6192 u75 75),Z2676,Z2676⟩⟩,⟨⟨(R Z192 u84 84),(R Z4011 u42 42),Z6969,(R Z192 u84 84)⟩,⟨Z1114,(R Z5035 u78 78),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R (R Z5690 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),Z6400,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R Z7199 u16 16) u75 75),(R u71 Z367 71)⟩,⟨(R u91 Z1372 91),(R Z5178 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2308,Z5821,Z2308,Z2308⟩,⟨(R Z3258 u123 123),(R Z6560 u28 28),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4639 u56 56) u120 120),(R (R Z7461 u16 16) u98 98),(R Z649 u78 78)⟩,⟨Z1643,(R Z5332 u90 90),Z1643,Z1643⟩,⟨Z2489,Z6002,Z2489,Z2489⟩,⟨Z3503,Z6729,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R Z6874 u108 108),(R u65 Z28 65)⟩,⟨Z973,(R (R Z4927 u42 42) u78 78),(R Z7766 u28 28),Z973⟩,⟨Z1879,(R (R Z5574 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2723,Z6252,Z2723,Z2723⟩⟩,⟨⟨Z292,(R (R (R Z4112 u56 56) u78 78) u120 120),(R Z7040 u75 75),Z292⟩,⟨(R u7 Z1139 7),(R Z5066 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),(R (R (R Z5714 u42 42) u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6434 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z436 u75 75),Z4404,(R (R Z7255 u28 28) u75 75),(R Z436 u75 75)⟩,⟨(R Z1470 u30 30),Z5224,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2346,Z5842,Z2346,Z2346⟩,⟨Z3323,(R Z6604 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),Z4707,(R Z7497 u108 108),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),(R Z5365 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),(R Z6042 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R (R Z6756 u75 75) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z6897 u108 108),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z4950 u78 78) u90 90),(R Z7838 u108 108),Z1044⟩,⟨Z1925,(R Z5612 u42 42),Z1925,Z1925⟩,⟨(R u126 Z2815 126),(R Z6306 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4167 u84 84),Z7082,(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5110 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2102 57),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6480 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4508,Z7325,(R Z515 u43 43)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨Z2401,Z5868,Z2401,Z2401⟩,⟨Z3380,Z6650,Z3380,Z3380⟩⟩,⟨⟨Z809,Z4771,(R Z7568 u28 28),Z809⟩,⟨Z1765,(R (R Z5393 u90 90) u117 117),Z1765,Z1765⟩,⟨Z2619,Z6092,Z2619,Z2619⟩,⟨Z3596,(R (R Z6789 u16 16) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R Z6934 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,(R (R Z5008 u78 78) u117 117),Z1083,Z1083⟩,⟨(R Z1973 u98 98),(R Z5659 u117 117),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6354,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4240 u117 117),(R (R Z7148 u98 98) u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5772 u42 42),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 Z3206 126),Z6516,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4568 u42 42),(R (R Z7413 u16 16) u28 28),(R (R Z596 u75 75) u108 108)⟩,⟨(R u91 Z1590 91),Z5292,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u107 Z2438 107),(R Z5962 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3443,Z6702,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),Z4852,(R Z7596 u28 28),(R u65 Z854 65)⟩,⟨Z1820,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1820,Z1820⟩,⟨Z2649,Z6144,Z2649,Z2649⟩,⟨Z3641,Z6812,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z6846 u28 28),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z4902 u56 56) u120 120),(R Z7728 u108 108),(R Z915 u90 90)⟩,⟨Z1851,(R (R Z5547 u42 42) u117 117),Z1851,Z1851⟩,⟨Z2686,(R Z6212 u75 75),Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4039 u56 56) u120 120),Z6980,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R Z5041 u78 78),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z5697,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R Z6409 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z386,(R Z4311 u90 90),(R (R Z7217 u28 28) u75 75),Z386⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2318,(R Z5828 u117 117),Z2318,Z2318⟩,⟨(R u126 Z3291 126),(R Z6572 u98 98),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4652,(R Z7469 u16 16),(R (R Z673 u16 16) u30 30)⟩,⟨Z1651,(R Z5339 u90 90),Z1651,Z1651⟩,⟨(R Z2502 u108 108),Z6012,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3509,Z6737,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z6885,(R u65 Z32 65)⟩,⟨Z980,(R Z4932 u78 78),(R (R Z7799 u98 98) u108 108),Z980⟩,⟨Z1894,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1894,Z1894⟩,⟨Z2740,Z6268,Z2740,Z2740⟩⟩,⟨⟨(R Z297 u78 78),(R Z4122 u84 84),Z7066,(R Z297 u78 78)⟩,⟨(R u7 Z1146 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,Z5726,Z2067,Z2067⟩,⟨(R (R Z3093 u28 28) u64 64),Z6448,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z457,(R (R Z4412 u56 56) u120 120),(R (R (R Z7268 u75 75) u98 98) u108 108),Z457⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨(R u62 Z2356 62),(R Z5848 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,(R (R Z6616 u98 98) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7505,(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6050,Z2576,Z2576⟩,⟨Z3551,(R Z6764 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R (R Z6902 u16 16) u75 75),(R u65 Z64 65)⟩,⟨Z1051,(R Z4971 u78 78),Z1051,Z1051⟩,⟨Z1931,(R Z5616 u42 42),Z1931,Z1931⟩,⟨Z2836,(R (R Z6320 u16 16) u98 98),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R Z4172 u84 84),(R Z7097 u28 28),(R u71 Z318 71)⟩,⟨Z1199,(R Z5114 u84 84),Z1199,Z1199⟩,⟨(R u121 Z2119 121),(R (R Z5751 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),Z6492,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z546,Z4528,(R Z7335 u98 98),Z546⟩,⟨Z1563,(R Z5269 u42 42),Z1563,Z1563⟩,⟨Z2415,(R (R Z5872 u56 56) u120 120),Z2415,Z2415⟩,⟨Z3386,Z6664,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4781 u56 56) u120 120),(R Z7578 u28 28),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),(R Z5397 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2630,Z6108,Z2630,Z2630⟩,⟨Z3611,Z6794,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z162,Z3879,(R (R Z6938 u16 16) u98 98),Z162⟩,⟨Z1095,(R (R Z5013 u42 42) u78 78),Z1095,Z1095⟩,⟨Z1977,(R Z5666 u42 42),Z1977,Z1977⟩,⟨(R u57 Z2935 57),Z6360,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4252,Z7166,(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R (R Z5152 u42 42) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R (R Z5776 u42 42) u56 56) u120 120),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 Z3210 126),Z6526,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z609,(R (R (R Z4578 u42 42) u56 56) u120 120),(R (R Z7436 u16 16) u98 98),Z609⟩,⟨Z1595,Z5297,Z1595,Z1595⟩,⟨(R u107 Z2446 107),Z5974,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3452,Z6713,Z3452,Z3452⟩⟩,⟨⟨Z866,(R Z4862 u42 42),Z7621,Z866⟩,⟨Z1824,Z5519,Z1824,Z1824⟩,⟨Z2658,(R Z6154 u108 108),Z2658,Z2658⟩,⟨Z3647,Z6817,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3755,(R Z6858 u98 98),(R u65 Z20 65)⟩,⟨Z940,(R (R Z4910 u78 78) u84 84),(R (R Z7746 u28 28) u98 98),Z940⟩,⟨(R (R Z1866 u98 98) u108 108),Z5559,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2695,(R Z6226 u75 75),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4067 u78 78),(R Z6988 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z1125,Z1125⟩,⟨(R u71 Z2023 71),(R Z5704 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6416,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4382 u42 42),(R Z7233 u75 75),(R u1 Z398 1)⟩,⟨(R u91 Z1430 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2325,(R Z5833 u117 117),Z2325,Z2325⟩,⟨(R u126 Z3303 126),Z6584,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4682 u56 56) u120 120),(R Z7482 u16 16),(R (R Z678 u16 16) u30 30)⟩,⟨Z1656,(R Z5347 u90 90),Z1656,Z1656⟩,⟨(R Z2506 u108 108),Z6024,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3521,(R Z6744 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z6889,(R u1 Z36 1)⟩,⟨Z989,(R (R Z4938 u78 78) u90 90),(R Z7811 u98 98),Z989⟩,⟨Z1899,(R (R Z5585 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2772,Z6284,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4128 u84 84) u90 90),(R Z7073 u16 16),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5078 u42 42) u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u120 120),(R Z5734 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6460,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z481,Z4439,(R Z7295 u16 16),Z481⟩,⟨Z1496,Z5245,Z1496,Z1496⟩,⟨(R u62 Z2368 62),Z5856,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3353,(R Z6628 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z791,(R (R Z4727 u56 56) u120 120),Z7513,Z791⟩,⟨Z1713,(R (R Z5376 u42 42) u90 90),Z1713,Z1713⟩,⟨Z2593,Z6058,Z2593,Z2593⟩,⟨Z3568,Z6777,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3861,(R Z6912 u75 75),(R Z87 u98 98)⟩,⟨(R Z1073 u117 117),(R (R Z4981 u42 42) u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1943,(R (R Z5640 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2847 u56 56),(R Z6332 u16 16),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7118 u28 28),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z5125 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2126 121),(R (R Z5764 u42 42) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),Z6498,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z561,(R (R Z4543 u56 56) u120 120),Z7347,Z561⟩,⟨(R Z1579 u27 27),(R (R (R Z5274 u42 42) u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2427 u43 43),Z5918,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3413,(R Z6674 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4796 u56 56) u90 90) u120 120),(R Z7588 u28 28),(R u1 Z830 1)⟩,⟨(R u107 Z1796 107),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2634,Z6118,Z2634,Z2634⟩,⟨Z3616,Z6799,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z166,Z3883,(R Z6949 u28 28),Z166⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5018 u42 42) u56 56) u78 78) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5671 u42 42),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6374,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4264 u90 90),(R (R Z7188 u16 16) u75 75),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5156 u42 42) u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2262,(R Z5782 u42 42),Z2262,Z2262⟩,⟨Z3230,(R Z6536 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z620,(R Z4585 u42 42),(R Z7443 u16 16),Z620⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,⟨(R Z2475 u64 64),Z5986,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3458,Z6718,Z3458,Z3458⟩⟩,⟨⟨Z878,(R Z4866 u42 42),Z7636,Z878⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨(R Z2664 u123 123),Z6168,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3663,Z6824,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z6830,(R u1 Z6 1)⟩,⟨Z889,(R (R Z4886 u56 56) u120 120),Z7672,Z889⟩,⟨Z1833,(R Z5538 u117 117),Z1833,Z1833⟩,⟨Z2670,(R Z6184 u75 75),Z2670,Z2670⟩⟩,⟨⟨Z189,Z3984,(R Z6961 u28 28),Z189⟩,⟨Z1108,(R (R Z5032 u78 78) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5685,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),(R Z6386 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4291 u90 90),(R (R Z7195 u16 16) u75 75),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5172 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z5788 u42 42),Z2295,Z2295⟩,⟨(R Z3235 u64 64),(R Z6550 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z644,Z4632,(R Z7456 u16 16),Z644⟩,⟨Z1637,(R (R Z5311 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2482,Z5996,Z2482,Z2482⟩,⟨Z3498,Z6724,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,Z6867,(R u65 Z25 65)⟩,⟨(R u91 Z961 91),(R (R Z4921 u78 78) u90 90),(R Z7757 u28 28),(R u91 Z961 91)⟩,⟨Z1871,(R (R Z5569 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2717 u84 84) u120 120),Z6244,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R Z4091 u78 78),(R Z6999 u28 28),Z269⟩,⟨(R u7 Z1132 7),(R Z5060 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,(R Z5711 u42 42),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6428,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4397,(R (R Z7250 u28 28) u75 75),(R u65 Z422 65)⟩,⟨Z1461,(R (R Z5204 u90 90) u117 117),Z1461,Z1461⟩,⟨Z2342,(R Z5839 u117 117),Z2342,Z2342⟩,⟨Z3319,Z6596,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4699 u56 56) u120 120),(R Z7488 u16 16),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6031,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,(R Z6752 u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,Z6894,(R u1 Z41 1)⟩,⟨Z1032,(R (R Z4946 u78 78) u90 90),(R Z7828 u108 108),Z1032⟩,⟨(R Z1922 u117 117),Z5606,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2790 62),(R Z6300 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4150 u42 42) u84 84),(R Z7079 u16 16),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R (R Z5105 u42 42) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u120 120),Z5741,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6470,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4464,Z7314,(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z5257,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6642,Z3373,Z3373⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4752 u84 84) u90 90),(R Z7529 u28 28),(R Z806 u78 78)⟩,⟨(R Z1736 u42 42),(R (R Z5381 u42 42) u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2611 u98 98),Z6080,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3593,(R (R Z6785 u16 16) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z6920,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5004 u78 78),Z1079,Z1079⟩,⟨Z1965,(R (R Z5651 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2869,(R Z6348 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z328 71),Z4228,(R Z7145 u98 98),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5141 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2187 u98 98),(R Z5769 u42 42),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3203 126),Z6508,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z593 u75 75),(R Z4560 u42 42),(R Z7400 u16 16),(R Z593 u75 75)⟩,⟨(R u91 Z1586 91),(R Z5288 u117 117),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2434 107),Z5954,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3427,(R Z6694 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4835 u56 56) u120 120),(R (R Z7593 u28 28) u108 108),(R u65 Z849 65)⟩,⟨Z1814,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1814,Z1814⟩,⟨Z2643,(R Z6132 u28 28),Z2643,Z2643⟩,⟨Z3633,(R Z6808 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z6841 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4898 u56 56) u117 117) u120 120),(R Z7692 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1837,(R Z5543 u42 42),Z1837,Z1837⟩,⟨Z2680,(R (R Z6196 u28 28) u75 75),Z2680,Z2680⟩⟩,⟨⟨Z194,(R Z4012 u42 42),Z6975,Z194⟩,⟨Z1115,(R Z5036 u78 78),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z5693,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),Z6404,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z7200 u16 16) u75 75),(R u71 Z368 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2310,Z5822,Z2310,Z2310⟩,⟨(R Z3259 u123 123),(R Z6562 u28 28),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4640 u56 56) u120 120),(R (R Z7463 u16 16) u98 98),(R Z650 u78 78)⟩,⟨Z1644,(R Z5335 u90 90),Z1644,Z1644⟩,⟨Z2490,Z6004,Z2490,Z2490⟩,⟨Z3505,(R Z6733 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z6876,(R u65 Z29 65)⟩,⟨Z974,(R Z4929 u78 78),(R Z7768 u28 28),Z974⟩,⟨Z1885,(R Z5577 u117 117),Z1885,Z1885⟩,⟨Z2729,(R Z6256 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R Z294 u78 78),(R Z4116 u78 78),(R (R Z7043 u28 28) u75 75),(R Z294 u78 78)⟩,⟨(R u7 Z1141 7),(R Z5067 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u56 56),(R Z5715 u42 42),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3029 57),(R Z6436 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R Z4407 u117 117),(R (R Z7256 u28 28) u75 75),Z440⟩,⟨(R Z1471 u30 30),Z5227,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2347,(R (R Z5844 u56 56) u120 120),Z2347,Z2347⟩,⟨Z3325,(R Z6608 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z739 71),Z4708,Z7499,(R u71 Z739 71)⟩,⟨(R u1 Z1678 1),(R Z5366 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),(R Z6044 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,(R Z6757 u75 75),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,Z6898,(R u1 Z45 1)⟩,⟨Z1046,(R (R Z4951 u78 78) u90 90),Z7841,Z1046⟩,⟨Z1926,(R (R Z5613 u42 42) u117 117),Z1926,Z1926⟩,⟨(R u126 Z2816 126),(R Z6308 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4168 u84 84),Z7084,(R u7 Z315 7)⟩,⟨Z1177,(R (R Z5111 u84 84) u117 117),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5748 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6484,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4516 u42 42),Z7326,(R (R Z517 u27 27) u43 43)⟩,⟨Z1555,(R (R Z5265 u56 56) u120 120),Z1555,Z1555⟩,⟨Z2403,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2403,Z2403⟩,⟨Z3382,Z6652,Z3382,Z3382⟩⟩,⟨⟨(R Z810 u78 78),Z4773,Z7571,(R Z810 u78 78)⟩,⟨Z1768,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1768,Z1768⟩,⟨Z2620,Z6094,Z2620,Z2620⟩,⟨Z3608,(R Z6791 u16 16),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z6935 u16 16),Z141⟩,⟨Z1088,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1088,Z1088⟩,⟨Z1974,(R (R Z5660 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R Z2875 u117 117) u120 120),Z6356,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4243 u56 56) u120 120),(R Z7154 u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5149 u42 42) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z5773 u42 42),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3207 126),(R Z6518 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z4575 u42 42) u117 117),(R Z7416 u16 16),(R (R Z597 u75 75) u108 108)⟩,⟨(R u91 Z1591 91),(R Z5294 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u107 Z2439 107),Z5968,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3445,Z6708,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4856 u56 56) u120 120),Z7612,(R u65 Z856 65)⟩,⟨Z1821,(R Z5417 u90 90),Z1821,Z1821⟩,⟨Z2651,Z6146,Z2651,Z2651⟩,⟨Z3642,(R Z6814 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R Z6847 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4904 u78 78) u84 84),(R Z7739 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1854,(R (R (R Z5548 u42 42) u56 56) u120 120),Z1854,Z1854⟩,⟨(R Z2689 u56 56),(R Z6216 u75 75),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4040 u56 56) u120 120),(R Z6982 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R (R Z5699 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6410 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4312 u90 90),(R Z7225 u75 75),Z387⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2319,(R (R Z5829 u56 56) u120 120),Z2319,Z2319⟩,⟨(R u126 Z3293 126),Z6574,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4663 u56 56) u120 120),(R (R Z7470 u16 16) u108 108),(R (R Z675 u16 16) u30 30)⟩,⟨Z1653,(R Z5341 u90 90),Z1653,Z1653⟩,⟨(R Z2503 u108 108),(R Z6014 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3510,(R Z6738 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R Z6886 u16 16),(R u65 Z33 65)⟩,⟨Z982,(R (R Z4933 u78 78) u117 117),(R Z7801 u98 98),Z982⟩,⟨Z1895,(R Z5582 u117 117),Z1895,Z1895⟩,⟨Z2741,Z6272,Z2741,Z2741⟩⟩,⟨⟨(R Z298 u78 78),(R Z4123 u84 84),(R Z7069 u16 16),(R Z298 u78 78)⟩,⟨(R u7 Z1148 7),(R Z5071 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,(R Z5728 u117 117),Z2069,Z2069⟩,⟨(R (R Z3094 u28 28) u64 64),Z6450,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4416,(R Z7278 u75 75),(R Z462 u42 42)⟩,⟨Z1487,Z5234,Z1487,Z1487⟩,⟨(R u62 Z2358 62),(R (R Z5850 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,(R Z6620 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),(R Z4716 u117 117),(R Z7508 u108 108),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5371 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6052,Z2581,Z2581⟩,⟨Z3563,Z6765,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R Z6904 u75 75),(R u65 Z66 65)⟩,⟨Z1054,(R Z4972 u78 78),Z1054,Z1054⟩,⟨Z1934,(R (R Z5629 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2837,(R Z6322 u16 16),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4176 u84 84) u117 117),(R Z7103 u108 108),(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5117 u42 42) u84 84),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5761 u42 42),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6493 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z548,Z4536,Z7336,Z548⟩,⟨(R Z1574 u27 27),(R Z5270 u42 42),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2417,Z5878,Z2417,Z2417⟩,⟨Z3388,Z6666,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z819 1),Z4783,Z7581,(R u1 Z819 1)⟩,⟨(R Z1790 u43 43),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2631,(R Z6111 u16 16),Z2631,Z2631⟩,⟨Z3613,Z6795,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z163,Z3880,(R Z6939 u16 16),Z163⟩,⟨(R Z1097 u30 30),(R (R Z5014 u42 42) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),(R (R Z5668 u42 42) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R Z6364 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4259 u90 90),(R Z7168 u108 108),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5153 u42 42) u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z5777 u42 42),Z2259,Z2259⟩,⟨Z3211,Z6528,Z3211,Z3211⟩⟩,⟨⟨Z612,(R (R (R Z4579 u42 42) u56 56) u120 120),(R Z7437 u16 16),Z612⟩,⟨(R u91 Z1597 91),(R (R Z5300 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2451,Z5978,Z2451,Z2451⟩,⟨Z3454,Z6715,Z3454,Z3454⟩⟩,⟨⟨Z873,(R Z4863 u42 42),Z7622,Z873⟩,⟨Z1825,Z5520,Z1825,Z1825⟩,⟨(R Z2660 u123 123),Z6160,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3649,Z6818,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R Z6859 u98 98) u108 108),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4911 u42 42) u78 78) u84 84),(R Z7749 u28 28),(R Z942 u27 27)⟩,⟨(R Z1867 u98 98),Z5561,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2700,(R Z6232 u75 75),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4079 u78 78),Z6990,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1126,Z1126⟩,⟨Z2024,(R (R Z5705 u56 56) u120 120),Z2024,Z2024⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6418 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4383 u42 42),(R Z7236 u75 75),(R u1 Z404 1)⟩,⟨Z1439,(R Z5195 u90 90),Z1439,Z1439⟩,⟨Z2332,(R Z5834 u117 117),Z2332,Z2332⟩,⟨(R u126 Z3306 126),(R Z6586 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z705,(R (R Z4683 u56 56) u120 120),(R (R Z7483 u16 16) u108 108),Z705⟩,⟨Z1657,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1657,Z1657⟩,⟨Z2507,Z6026,Z2507,Z2507⟩,⟨Z3522,Z6746,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,Z6890,(R u1 Z37 1)⟩,⟨(R Z992 u28 28),(R (R Z4941 u78 78) u90 90),(R (R Z7813 u98 98) u108 108),(R Z992 u28 28)⟩,⟨Z1902,Z5586,Z1902,Z1902⟩,⟨(R u62 Z2777 62),Z6286,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4133 u84 84),(R Z7075 u16 16),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2078,(R (R Z5735 u56 56) u120 120),Z2078,Z2078⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6462 u98 98),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4448,(R (R Z7297 u16 16) u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1497,Z5247,Z1497,Z1497⟩,⟨(R u126 Z2377 126),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,Z6632,Z3355,Z3355⟩⟩,⟨⟨Z802,(R (R Z4728 u56 56) u120 120),Z7515,Z802⟩,⟨Z1715,(R (R Z5377 u42 42) u90 90),Z1715,Z1715⟩,⟨Z2599,Z6060,Z2599,Z2599⟩,⟨Z3569,(R Z6779 u16 16),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R Z6915 u75 75),Z88⟩,⟨(R Z1074 u117 117),(R (R Z4992 u42 42) u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1953,(R (R Z5644 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2848 u56 56),(R (R Z6334 u16 16) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4184 u84 84),(R Z7124 u108 108),(R u71 Z324 71)⟩,⟨(R Z1208 u56 56),(R (R Z5128 u42 42) u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 Z2128 121),(R (R (R Z5765 u42 42) u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3199 126),Z6500,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z583,(R (R Z4544 u56 56) u120 120),Z7351,Z583⟩,⟨(R u91 Z1580 91),(R Z5275 u42 42),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u107 Z2428 107),Z5926,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3415,Z6680,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R Z4822 u117 117),(R (R Z7589 u28 28) u98 98),(R u65 Z840 65)⟩,⟨Z1797,(R Z5406 u90 90),Z1797,Z1797⟩,⟨Z2635,Z6122,Z2635,Z2635⟩,⟨Z3618,(R Z6802 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z178,Z3886,Z6952,Z178⟩,⟨Z1103,(R (R Z5019 u42 42) u78 78),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5680,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),Z6376,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4274 u42 42) u90 90),(R (R Z7189 u16 16) u75 75),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R Z5167 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u42 42) u43 43),(R (R (R (R Z5783 u42 42) u56 56) u117 117) u120 120),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3231,(R (R Z6538 u28 28) u98 98),Z3231,Z3231⟩⟩,⟨⟨Z621,(R Z4587 u42 42),(R (R Z7446 u16 16) u28 28),Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5988,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3488,Z6719,Z3488,Z3488⟩⟩,⟨⟨Z879,(R Z4867 u42 42),Z7638,Z879⟩,⟨Z1829,(R (R Z5529 u56 56) u120 120),Z1829,Z1829⟩,⟨(R Z2665 u123 123),(R Z6172 u75 75),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3665,Z6826,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,Z6832,(R u1 Z7 1)⟩,⟨Z897,(R (R Z4891 u56 56) u120 120),Z7676,Z897⟩,⟨Z1834,(R (R Z5539 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2674,(R Z6188 u75 75),Z2674,Z2674⟩⟩,⟨⟨(R Z190 u84 84),Z3996,(R Z6963 u98 98),(R Z190 u84 84)⟩,⟨Z1110,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z5686,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z6392,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4292 u90 90),(R (R Z7197 u16 16) u75 75),(R u71 Z365 71)⟩,⟨(R u91 Z1368 91),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2299,Z5817,Z2299,Z2299⟩,⟨Z3247,(R Z6552 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R Z646 u78 78),(R Z4636 u117 117),(R (R Z7457 u16 16) u108 108),(R Z646 u78 78)⟩,⟨Z1638,Z5312,Z1638,Z1638⟩,⟨Z2484,(R Z5998 u98 98),Z2484,Z2484⟩,⟨Z3500,Z6725,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z6868,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4923 u78 78),(R Z7761 u28 28),(R Z966 u84 84)⟩,⟨Z1874,Z5570,Z1874,Z1874⟩,⟨(R (R Z2718 u84 84) u120 120),Z6246,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R Z4095 u78 78),(R Z7032 u108 108),Z270⟩,⟨(R u7 Z1135 7),(R (R Z5063 u42 42) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R Z5712 u42 42),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6430,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4399,(R (R Z7252 u28 28) u75 75),(R u65 Z430 65)⟩,⟨Z1464,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1464,Z1464⟩,⟨Z2344,(R (R Z5840 u56 56) u120 120),Z2344,Z2344⟩,⟨Z3321,Z6600,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4700 u56 56) u120 120),Z7490,(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5362 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6032,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,(R Z6753 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,Z6895,(R u1 Z42 1)⟩,⟨Z1038,(R (R Z4947 u78 78) u90 90),Z7835,Z1038⟩,⟨(R Z1923 u117 117),(R Z5610 u42 42),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2792 62),(R Z6304 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4152 u42 42) u84 84),(R Z7080 u16 16),(R u7 Z311 7)⟩,⟨(R u71 Z1172 71),(R Z5107 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5742,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6472,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4474 u42 42),Z7320,(R (R Z492 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5258 u42 42),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2391 126),(R (R Z5866 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z6644,Z3375,Z3375⟩⟩,⟨⟨(R Z807 u78 78),(R Z4754 u84 84),(R Z7545 u98 98),(R Z807 u78 78)⟩,⟨(R Z1737 u42 42),(R Z5390 u90 90),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2612 u98 98),Z6081,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3594,(R Z6786 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R Z6922 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1080,(R Z5005 u78 78),Z1080,Z1080⟩,⟨(R Z1971 u98 98),(R Z5653 u42 42),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6350,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R Z7146 u98 98),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5144 u84 84) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z5770 u42 42) u117 117),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 Z3204 126),Z6512,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z4562 u42 42),(R Z7404 u16 16),(R (R Z594 u75 75) u108 108)⟩,⟨Z1588,(R (R Z5289 u56 56) u120 120),Z1588,Z1588⟩,⟨Z2435,Z5956,Z2435,Z2435⟩,⟨Z3428,(R Z6698 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),(R Z4839 u42 42),(R Z7594 u28 28),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z5414 u90 90) u117 117),Z1818,Z1818⟩,⟨Z2645,Z6136,Z2645,Z2645⟩,⟨Z3635,Z6809,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z6843 u28 28),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z4900 u117 117),(R Z7695 u28 28),(R Z913 u84 84)⟩,⟨Z1838,(R Z5544 u42 42),Z1838,Z1838⟩,⟨Z2681,(R Z6200 u75 75),Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4019,Z6976,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R (R Z5695 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6406,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z7201 u16 16) u75 75),(R u71 Z369 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5181 u84 84),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2313,(R Z5824 u117 117),Z2313,Z2313⟩,⟨(R Z3260 u123 123),(R Z6566 u28 28),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z651,Z4648,(R (R Z7465 u16 16) u98 98),Z651⟩,⟨Z1649,(R (R Z5336 u90 90) u117 117),Z1649,Z1649⟩,⟨Z2495,Z6008,Z2495,Z2495⟩,⟨Z3506,Z6734,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R Z6879 u108 108),(R u65 Z30 65)⟩,⟨Z976,(R Z4930 u78 78),(R Z7792 u108 108),Z976⟩,⟨Z1888,(R (R Z5578 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2735,Z6260,Z2735,Z2735⟩⟩,⟨⟨(R Z295 u78 78),(R Z4119 u78 78),(R Z7051 u75 75),(R Z295 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5068 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,(R Z5716 u42 42),Z2057,Z2057⟩,⟨Z3071,Z6440,Z3071,Z3071⟩⟩,⟨⟨Z446,(R Z4408 u117 117),(R (R Z7266 u75 75) u98 98),Z446⟩,⟨(R Z1472 u30 30),(R Z5231 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,Z5846,Z2348,Z2348⟩,⟨Z3326,(R Z6612 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4710 u56 56) u117 117) u120 120),Z7501,(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z5367 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),Z6046,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3547,(R (R Z6760 u75 75) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z6899,(R u65 Z62 65)⟩,⟨Z1047,(R Z4968 u78 78),(R Z7844 u108 108),Z1047⟩,⟨Z1927,(R (R (R Z5614 u42 42) u56 56) u120 120),Z1927,Z1927⟩,⟨(R u126 Z2818 126),(R (R Z6312 u16 16) u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4170 u84 84),(R Z7091 u108 108),(R u7 Z316 7)⟩,⟨Z1182,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z5749 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6486,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4523,Z7330,(R (R Z518 u27 27) u43 43)⟩,⟨Z1556,Z5266,Z1556,Z1556⟩,⟨Z2404,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2404,Z2404⟩,⟨Z3384,Z6656,Z3384,Z3384⟩⟩,⟨⟨Z811,(R Z4774 u42 42),Z7572,Z811⟩,⟨(R Z1787 u43 43),(R Z5395 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2623,Z6095,Z2623,Z2623⟩,⟨Z3609,(R Z6792 u16 16),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z160,Z3877,(R (R Z6936 u16 16) u28 28),Z160⟩,⟨Z1089,(R Z5010 u78 78),Z1089,Z1089⟩,⟨(R Z1975 u98 98),(R Z5664 u42 42),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2876 u120 120),Z6358,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4244 u56 56) u120 120),Z7158,(R u71 Z333 71)⟩,⟨Z1235,(R (R Z5150 u42 42) u84 84),Z1235,Z1235⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z5774 u42 42),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3208 126),(R Z6520 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,(R (R Z4576 u42 42) u117 117),(R (R Z7419 u16 16) u108 108),Z599⟩,⟨(R u91 Z1592 91),(R (R Z5295 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u107 Z2440 107),(R Z5970 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3447,Z6710,Z3447,Z3447⟩⟩,⟨⟨Z859,(R Z4860 u42 42),Z7613,Z859⟩,⟨Z1822,(R Z5517 u117 117),Z1822,Z1822⟩,⟨Z2652,Z6148,Z2652,Z2652⟩,⟨Z3644,Z6815,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,(R Z6856 u98 98),(R u1 Z18 1)⟩,⟨Z917,(R (R (R Z4905 u78 78) u84 84) u90 90),(R (R Z7742 u28 28) u98 98),Z917⟩,⟨Z1863,(R Z5549 u42 42),Z1863,Z1863⟩,⟨(R Z2691 u56 56),(R (R Z6218 u75 75) u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4056 u78 78),Z6985,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R Z5046 u78 78),Z1123,Z1123⟩,⟨(R u71 Z2021 71),Z5701,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R Z6411 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4376,(R Z7227 u75 75),(R u1 Z389 1)⟩,⟨(R u91 Z1426 91),(R (R Z5189 u84 84) u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2320,Z5831,Z2320,Z2320⟩,⟨(R u126 Z3294 126),Z6576,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4664 u56 56) u120 120),(R (R Z7479 u16 16) u108 108),(R (R Z676 u16 16) u30 30)⟩,⟨Z1654,(R (R Z5342 u42 42) u90 90),Z1654,Z1654⟩,⟨Z2504,Z6020,Z2504,Z2504⟩,⟨Z3517,(R Z6740 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,Z6887,(R u65 Z34 65)⟩,⟨Z983,(R Z4935 u78 78),(R (R Z7808 u98 98) u108 108),Z983⟩,⟨Z1897,(R Z5583 u117 117),Z1897,Z1897⟩,⟨Z2744,Z6276,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z302 7),(R Z4124 u84 84),(R Z7070 u16 16),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5072 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R (R Z5729 u56 56) u120 120),Z2071,Z2071⟩,⟨(R (R Z3097 u28 28) u64 64),Z6452,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4418,(R (R Z7288 u75 75) u108 108),(R Z464 u42 42)⟩,⟨Z1490,Z5241,Z1490,Z1490⟩,⟨(R u62 Z2362 62),(R (R Z5851 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,(R Z6622 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4723 u56 56) u120 120),Z7510,(R Z754 u75 75)⟩,⟨(R u65 Z1704 65),(R (R Z5374 u42 42) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z6054,Z2582,Z2582⟩,⟨Z3564,Z6766,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R (R Z6909 u75 75) u98 98),(R u65 Z67 65)⟩,⟨Z1070,(R (R Z4975 u78 78) u117 117),Z1070,Z1070⟩,⟨Z1937,Z5630,Z1937,Z1937⟩,⟨Z2838,(R Z6324 u16 16),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7105,(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R Z5121 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5762 u42 42),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6494 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z550,(R Z4540 u117 117),Z7337,Z550⟩,⟨Z1577,(R Z5271 u42 42),Z1577,Z1577⟩,⟨(R Z2423 u43 43),Z5898,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3390,Z6669,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),(R Z4786 u90 90),(R Z7584 u108 108),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z5401 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2632,(R Z6112 u16 16),Z2632,Z2632⟩,⟨Z3614,(R Z6796 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R Z6945 u16 16),Z164⟩,⟨(R Z1098 u30 30),(R (R Z5015 u42 42) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),(R (R (R Z5669 u42 42) u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6368,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4260 u90 90),(R Z7176 u75 75),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z5154 u42 42) u56 56) u84 84) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2260,(R Z5778 u42 42),Z2260,Z2260⟩,⟨Z3228,Z6530,Z3228,Z3228⟩⟩,⟨⟨Z615,(R (R (R Z4580 u42 42) u56 56) u120 120),(R Z7439 u16 16),Z615⟩,⟨(R u91 Z1598 91),Z5301,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2454,Z5980,Z2454,Z2454⟩,⟨Z3455,(R Z6716 u16 16),Z3455,Z3455⟩⟩,⟨⟨Z875,(R (R Z4864 u42 42) u117 117),(R Z7628 u108 108),Z875⟩,⟨Z1826,(R Z5522 u42 42),Z1826,Z1826⟩,⟨(R Z2661 u123 123),Z6162,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3651,Z6820,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R Z6861 u98 98),(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R (R Z4914 u78 78) u84 84),(R Z7752 u28 28),(R Z943 u27 27)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5562 u117 117),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2706,(R Z6234 u16 16),Z2706,Z2706⟩⟩,⟨⟨Z247,(R (R Z4082 u42 42) u78 78),(R (R Z6993 u28 28) u98 98),Z247⟩,⟨Z1127,(R (R (R Z5055 u56 56) u78 78) u120 120),Z1127,Z1127⟩,⟨Z2030,(R (R Z5706 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6420 u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4390,(R (R Z7238 u28 28) u75 75),(R u1 Z405 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5197 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2334,(R (R Z5835 u56 56) u120 120),Z2334,Z2334⟩,⟨(R Z3315 u120 120),(R Z6588 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4684 u56 56) u120 120),(R (R Z7484 u16 16) u108 108),(R u7 Z716 7)⟩,⟨Z1658,(R Z5350 u90 90),Z1658,Z1658⟩,⟨(R u57 Z2509 57),Z6028,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R (R Z6749 u16 16) u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R Z6891 u28 28),(R u1 Z38 1)⟩,⟨(R Z994 u28 28),(R (R (R Z4942 u42 42) u78 78) u90 90),Z7822,(R Z994 u28 28)⟩,⟨Z1919,(R Z5588 u42 42),Z1919,Z1919⟩,⟨(R u62 Z2780 62),Z6292,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4136 u84 84),(R Z7076 u16 16),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),Z5736,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3123 u108 108),(R Z6464 u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z488 u78 78),Z4452,(R Z7300 u16 16),(R Z488 u78 78)⟩,⟨Z1498,(R Z5248 u42 42),Z1498,Z1498⟩,⟨(R u126 Z2380 126),(R Z5859 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,Z6636,Z3357,Z3357⟩⟩,⟨⟨Z803,(R (R Z4741 u42 42) u78 78),Z7516,Z803⟩,⟨Z1724,(R (R (R Z5378 u42 42) u90 90) u117 117),Z1724,Z1724⟩,⟨(R Z2607 u98 98),(R Z6064 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3570,(R Z6781 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R Z6916 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),(R Z4995 u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1954,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1954,Z1954⟩,⟨(R Z2849 u56 56),(R (R Z6336 u16 16) u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4188 u84 84),Z7126,(R u71 Z325 71)⟩,⟨Z1210,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1210,Z1210⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5766 u42 42),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u126 Z3200 126),(R Z6502 u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z584,Z4548,(R Z7360 u28 28),Z584⟩,⟨Z1581,(R Z5276 u42 42),Z1581,Z1581⟩,⟨Z2430,Z5930,Z2430,Z2430⟩,⟨Z3422,Z6682,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4823 u56 56) u120 120),(R Z7590 u28 28),(R u65 Z843 65)⟩,⟨(R u107 Z1799 107),(R Z5407 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2637,Z6124,Z2637,Z2637⟩,⟨Z3619,Z6804,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z182,(R Z3903 u84 84),(R Z6955 u108 108),Z182⟩,⟨Z1105,(R (R Z5020 u42 42) u78 78),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5681,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z6380,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4275 u42 42) u90 90),(R (R Z7191 u16 16) u75 75),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R Z5168 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2265 u42 42) u43 43),(R (R Z5785 u42 42) u117 117),(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,⟨(R Z3232 u64 64),(R Z6542 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z623,Z4624,(R (R (R Z7449 u16 16) u28 28) u108 108),Z623⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5990 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3489,Z6720,Z3489,Z3489⟩⟩,⟨⟨Z882,(R Z4879 u117 117),(R Z7639 u108 108),Z882⟩,⟨Z1830,Z5534,Z1830,Z1830⟩,⟨Z2666,(R (R Z6174 u16 16) u75 75),Z2666,Z2666⟩,⟨Z3668,Z6827,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38778 ok38778)
