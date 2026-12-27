import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s11681 : Store4 := (node (node (node (node (node (lf 1204357) (lf 57729796874311) (lf 3195149) (lf 1071957877524906022)) (node (lf 120409073885339) (lf 1008921229187940496) (lf 3383707) (lf 120409073885339)) (node (lf 126455515504802) (lf 15101272225) (lf 126458467762266) (lf 126455515504802)) (node (lf 11585104751532957909018) (lf 7315693645) (lf 13154844740) (lf 11585104751532957909018))) (node (node (lf 9887797112474236461060) (lf 1044953874766045382) (lf 3506491) (lf 8191264204709729747014)) (node (lf 6375596059) (lf 136904298930377) (lf 116559775957036) (lf 6375596059)) (node (lf 26941055131661) (lf 128108474425509) (lf 87970325725196) (lf 26941055131661)) (node (lf 140200686117023) (lf 1144045712428351662) (lf 14497136710) (lf 140200686117023))) (node (node (lf 5435957261) (lf 59928820162629) (lf 3359063) (lf 5435957261)) (node (lf 53330676293649) (lf 1843419) (lf 136353669906516) (lf 53330676293649)) (node (lf 7449468967) (lf 131407277777063) (lf 127553281785876) (lf 7449468967)) (node (lf 13356277955) (lf 16712130791) (lf 882806691430170636) (lf 13356277955))) (node (node (lf 7748434236364146507923) (lf 13893198023) (lf 3482023) (lf 7748434236364146507923)) (node (lf 15235080355) (lf 140202833862863) (lf 8412697184591615311930) (lf 15235080355)) (node (lf 105564995961004) (lf 136904835915977) (lf 93469494558756) (lf 105564995961004)) (node (lf 125907840311429) (lf 1007675) (lf 999883789738688538) (lf 125907840311429)))) (node (node (node (lf 1597587) (lf 119310502125765) (lf 3326223) (lf 8781587019075087368230)) (node (lf 1286173) (lf 981901281160872082) (lf 125354795368476) (lf 1286173)) (node (lf 7046832165) (lf 6913040483) (lf 9371981940512506298464) (lf 7046832165)) (node (lf 104466155454618) (lf 69826438324327) (lf 1769656) (lf 104466155454618))) (node (node (lf 918820095555379332) (lf 12175328513094859710530) (lf 3522881) (lf 8560289158177139441734)) (node (lf 12819112095) (lf 1117015867454554312) (lf 112162668904506) (lf 12819112095)) (node (lf 97318390292645) (lf 127558718603428) (lf 12349177868) (lf 97318390292645)) (node (lf 175926223028272) (lf 13651140117477859147826) (lf 14497218640) (lf 175926223028272))) (node (node (lf 11879456909) (lf 14027432133) (lf 3490139) (lf 11879456909)) (node (lf 123708011454621) (lf 1843413) (lf 1785946) (lf 123708011454621)) (node (lf 16040468655) (lf 9076870068535266394310) (lf 1507478) (lf 16040468655)) (node (lf 13624729795) (lf 206716307144808) (lf 720658413683736596) (lf 13624729795))) (node (node (lf 116558702747794) (lf 16040714439) (lf 3424633) (lf 116558702747794)) (node (lf 6778363941) (lf 1008928926708908190) (lf 9371981922920320254016) (lf 6778363941)) (node (lf 483379) (lf 136355080093896) (lf 14496858148) (lf 483379)) (node (lf 8412634141899923931268) (lf 1720444884832075870) (lf 936845489583292464) (lf 8412634141899923931268)))) (node (node (node (lf 4630618117) (lf 128107668906183) (lf 3457321) (lf 909834889216999492)) (node (lf 18143888187405) (lf 119311307530437) (lf 139648446742556) (lf 18143888187405)) (node (lf 10994736874783114616866) (lf 15369789603) (lf 136354743648356) (lf 10994736874783114616866)) (node (lf 4362592315) (lf 131407411994799) (lf 14497071166) (lf 4362592315))) (node (node (lf 1433745) (lf 129207314800843) (lf 3342667) (lf 1433745)) (node (lf 14966579355) (lf 12765696389844703002650) (lf 1572928) (lf 14966579355)) (node (lf 792728653582860428) (lf 61029942616103) (lf 91269397528596) (lf 792728653582860428)) (node (lf 106115691323553) (lf 1859795) (lf 15571026024) (lf 106115691323553))) (node (node (lf 1812111379) (lf 6375989323) (lf 3408225) (lf 1812111379)) (node (lf 1008911880453062800) (lf 1745053) (lf 1867876) (lf 1008911880453062800)) (node (lf 12819226791) (lf 1908841) (lf 15570485352) (lf 12819226791)) (node (lf 15235375299) (lf 136905775325369) (lf 972867689397911572) (lf 15235375299))) (node (node (lf 1237138) (lf 12396576851988690042896) (lf 3539321) (lf 1237138)) (node (lf 125355869642914) (lf 53332689952801) (lf 9371954905720602493000) (lf 125355869642914)) (node (lf 170428463464486) (lf 61030076604459) (lf 14496874534) (lf 170428463464486)) (node (lf 6912811079) (lf 140204243271902) (lf 122060287426654) (lf 6912811079)))) (node (node (node (lf 11074183301) (lf 128107668971721) (lf 3359031) (lf 936859785516154954)) (node (lf 10805813389) (lf 972894631594852500) (lf 8265123215508996046876) (lf 10805813389)) (node (lf 837765199746654370) (lf 1876069) (lf 127555697860712) (lf 837765199746654370)) (node (lf 106115691405487) (lf 140203773452463) (lf 14497120324) (lf 106115691405487))) (node (node (lf 1695919) (lf 44535388921925) (lf 3391829) (lf 1695919)) (node (lf 1318945) (lf 122610245066955) (lf 119860995244116) (lf 1318945)) (node (lf 3288719399) (lf 128108608643271) (lf 107762072190996) (lf 3288719399)) (node (lf 106115624206496) (lf 991349) (lf 7674512144379207122956) (lf 106115624206496))) (node (node (lf 10403111059) (lf 14027448523) (lf 3391845) (lf 10403111059)) (node (lf 12013838499) (lf 53332690034767) (lf 2080894) (lf 12013838499)) (node (lf 4362477615) (lf 7047258185) (lf 114359544709146) (lf 4362477615)) (node (lf 125908377182403) (lf 136905708208312) (lf 7674755343157132083220) (lf 125908377182403))) (node (node (lf 50031738724379) (lf 8265082710607389065360) (lf 3416479) (lf 50031738724379)) (node (lf 11678310562) (lf 15101321425) (lf 128656551526476) (lf 11678310562)) (node (lf 2031801) (lf 130857655943338) (lf 12349472816) (lf 2031801)) (node (lf 126457663250626) (lf 3187075) (lf 882806693175001126) (lf 126457663250626))))) (node (node (node (node (lf 1335429) (lf 57729796874309) (lf 3293453) (lf 7674737338654227218470)) (node (lf 120409073868947) (lf 696403) (lf 94568469331996) (lf 120409073868947)) (node (lf 3288653861) (lf 15101206689) (lf 9371981937213971415130) (lf 3288653861)) (node (lf 105015911276699) (lf 7315693613) (lf 13289062470) (lf 105015911276699))) (node (node (lf 95118293082253) (lf 1044953874766045380) (lf 3522875) (lf 8781560015069509140550)) (node (lf 6375858207) (lf 1117015867454554312) (lf 1409068) (lf 6375858207)) (node (lf 24741897609229) (lf 125909316706469) (lf 90169349013516) (lf 24741897609229)) (node (lf 140200551866527) (lf 1007715) (lf 127556637229126) (lf 140200551866527))) (node (node (lf 5436088337) (lf 44535388872717) (lf 3424599) (lf 5436088337)) (node (lf 106113677910173) (lf 1794261) (lf 139652204838996) (lf 106113677910173)) (node (lf 11879702699) (lf 135805324288199) (lf 130851816718356) (lf 11879702699)) (node (lf 13624713411) (lf 17114783975) (lf 909828289194442764) (lf 13624713411))) (node (node (lf 1220629) (lf 14966972619) (lf 3391859) (lf 1220629)) (node (lf 12013887651) (lf 140202833862815) (lf 8634058113476532584506) (lf 12013887651)) (node (lf 97318457409680) (lf 136904835899593) (lf 96768029491236) (lf 97318457409680)) (node (lf 125908377182341) (lf 1007725) (lf 747685509140365344) (lf 125908377182341)))) (node (node (node (lf 1597603) (lf 128106595147973) (lf 3522841) (lf 8560289140584953397286)) (node (lf 18143888236565) (lf 1531287650685304900) (lf 126454307012636) (lf 18143888236565)) (node (lf 1333122667527847972) (lf 15504023779) (lf 136354475212896) (lf 1333122667527847972)) (node (lf 104466155389082) (lf 13503516619794991923246) (lf 14899675230) (lf 104466155389082))) (node (node (lf 918828891648401540) (lf 129206375243971) (lf 3547567) (lf 8781650087062056714310)) (node (lf 14966595743) (lf 1794139) (lf 116560715481146) (lf 14966595743)) (node (lf 97318390292621) (lf 1044961022799544484) (lf 10067542036) (lf 97318390292621)) (node (lf 175926222913568) (lf 2023651) (lf 122059750096976) (lf 175926222913568))) (node (node (lf 11879587985) (lf 1695823) (lf 3539291) (lf 11879587985)) (node (lf 123708011454609) (lf 1843405) (lf 139652607492186) (lf 123708011454609)) (node (lf 11745452199) (lf 9076870068535266394278) (lf 13154566212) (lf 11745452199)) (node (lf 14161600707) (lf 25233924212) (lf 118757323341844) (lf 14161600707))) (node (node (lf 116558702747780) (lf 16040845519) (lf 3449251) (lf 116558702747780)) (node (lf 125905692565667) (lf 1144037465621479582) (lf 8265123239698251857992) (lf 125905692565667)) (node (lf 12550824099) (lf 1925227) (lf 127554355527716) (lf 12550824099)) (node (lf 8412670172895966150788) (lf 1720444884832075838) (lf 14497022102) (lf 8412670172895966150788)))) (node (node (node (lf 4630683653) (lf 119311039013061) (lf 3309867) (lf 936856486981271620)) (node (lf 10805813403) (lf 14295916741) (lf 8043618171436002656284) (lf 10805813403)) (node (lf 129204361732267) (lf 15772475619) (lf 136354877866086) (lf 129204361732267)) (node (lf 35738356244527) (lf 140203773485263) (lf 108864805060676) (lf 35738356244527))) (node (node (lf 1695889) (lf 129207314768067) (lf 3391821) (lf 1695889)) (node (lf 12819095703) (lf 12765696389844702937114) (lf 1638472) (lf 12819095703)) (node (lf 96768634470540) (lf 57731273252903) (lf 96766955749396) (lf 96768634470540)) (node (lf 106115288670369) (lf 1859763) (lf 127558247841886) (lf 106115288670369))) (node (node (lf 10134659219) (lf 7449731147) (lf 3440993) (lf 10134659219)) (node (lf 2886000675) (lf 1679517) (lf 1884262) (lf 2886000675)) (node (lf 16040452263) (lf 7047274597) (lf 87971265249306) (lf 16040452263)) (node (lf 1613893) (lf 136904835801273) (lf 972868788909555732) (lf 1613893))) (node (node (lf 1294487) (lf 123709085573321) (lf 3187075) (lf 1294487)) (node (lf 125355399856260) (lf 193520556818512) (lf 136352864600136) (lf 125355399856260)) (node (lf 20804255794) (lf 131407411765419) (lf 127554489745446) (lf 20804255794)) (node (lf 113263121064130) (lf 140204243271870) (lf 972865490777276442) (lf 113263121064130)))) (node (node (node (lf 13221798021) (lf 972891882211819716) (lf 3424567) (lf 1044949475108126800)) (node (lf 720662262378037388) (lf 22952001618) (lf 9371927859933582409756) (lf 720662262378037388)) (node (lf 1053944579064422562) (lf 107598678076773038304280644) (lf 1044949471014486096) (lf 1053944579064422562)) (node (lf 106115691405471) (lf 1144045712696983758) (lf 122058944790596) (lf 106115691405471))) (node (node (lf 113261375897744) (lf 59928820162635) (lf 3424597) (lf 113261375897744)) (node (lf 4362346525) (lf 122610245066907) (lf 125358553464916) (lf 4362346525)) (node (lf 7449485359) (lf 128108608643239) (lf 108861583835156) (lf 7449485359)) (node (lf 106115221553312) (lf 958565) (lf 972858892767887372) (lf 106115221553312))) (node (node (lf 12013723795) (lf 14027448519) (lf 3506533) (lf 12013723795)) (node (lf 15235063971) (lf 69825498701915) (lf 8486367067296275890234) (lf 15235063971)) (node (lf 4362477613) (lf 8121032777) (lf 127553684439066) (lf 4362477613)) (node (lf 125907840344261) (lf 1040507) (lf 972891878654083092) (lf 125907840344261))) (node (node (lf 50031738740763) (lf 941365585509941392) (lf 3441021) (lf 50031738740763)) (node (lf 126455515504802) (lf 15101321377) (lf 136353133035596) (lf 126455515504802)) (node (lf 16644571321) (lf 129207784521898) (lf 14496956464) (lf 16644571321)) (node (lf 1646665) (lf 3449251) (lf 891813892429758502) (lf 1646665))))) (node (node (node (node (lf 1597573) (lf 12101532530700077023300) (lf 3162383) (lf 8191246172719034187814)) (node (lf 837756402579759250) (lf 6107603027) (lf 119857237147676) (lf 837756402579759250)) (node (lf 7046750245) (lf 123709622460577) (lf 139652607492186) (lf 7046750245)) (node (lf 102816351084699) (lf 7315497005) (lf 13557497930) (lf 102816351084699))) (node (node (lf 112711552868493) (lf 1663051) (lf 3350935) (lf 8560226107782356140102)) (node (lf 10805829787) (lf 123159866671304) (lf 112161729380396) (lf 10805829787)) (node (lf 26941055082509) (lf 128108474179749) (lf 93467883945996) (lf 26941055082509)) (node (lf 864796144299262110) (lf 1007699) (lf 114362765934666) (lf 864796144299262110))) (node (node (lf 5436219409) (lf 12249124497688531337228) (lf 3391835) (lf 5436219409)) (node (lf 123708011454623) (lf 1794253) (lf 123159932829786) (lf 123708011454623)) (node (lf 11879702695) (lf 135805324288167) (lf 11007082532) (lf 11879702695)) (node (lf 14161584323) (lf 2039929) (lf 936849886958714892) (lf 14161584323))) (node (node (lf 5704491029) (lf 16040714443) (lf 3375481) (lf 5704491029)) (node (lf 15235113123) (lf 140202699612367) (lf 9371981919621785370682) (lf 15235113123)) (node (lf 105564995960976) (lf 136355080093924) (lf 12349374500) (lf 105564995960976)) (node (lf 8412670172896167502018) (lf 208915397509228) (lf 882795696984981540) (lf 8412670172896167502018)))) (node (node (node (lf 106663500726404) (lf 119311039013063) (lf 3162395) (lf 8781650069469870669862)) (node (lf 18143888236557) (lf 1531287650685304852) (lf 1277980) (lf 18143888236557)) (node (lf 162734700544036) (lf 15772459235) (lf 126459138850916) (lf 162734700544036)) (node (lf 102816283967642) (lf 110621361574202983892762670) (lf 15570763880) (lf 102816283967642))) (node (node (lf 1216014783430770704) (lf 129207314784459) (lf 3457353) (lf 8781695128555888640080)) (node (lf 10671579287) (lf 52232909840411) (lf 119859250413626) (lf 10671579287)) (node (lf 97318390243469) (lf 125909249589412) (lf 84672327663636) (lf 97318390243469)) (node (lf 106115691389105) (lf 2023635) (lf 127557308317776) (lf 106115691389105))) (node (node (lf 14027071633) (lf 5436465227) (lf 3318163) (lf 14027071633)) (node (lf 1008894837821505680) (lf 1843357) (lf 1835104) (lf 1008894837821505680)) (node (lf 12819226795) (lf 9076843046387410583718) (lf 13959872592) (lf 12819226795)) (node (lf 15235342531) (lf 136905775456473) (lf 972862191839690772) (lf 15235342531))) (node (node (lf 10604437650) (lf 1712209) (lf 3473785) (lf 10604437650)) (node (lf 125905692565637) (lf 1144037465621381278) (lf 9371927884122838220872) (lf 125905692565637)) (node (lf 12550824083) (lf 61030211084363) (lf 96768163708966) (lf 12550824083)) (node (lf 8412670172896167501956) (lf 140204310388927) (lf 999903580947988542) (lf 8412670172896167501956)))) (node (node (node (lf 11074117765) (lf 128107132035269) (lf 3440941) (lf 1044943977549987910)) (node (lf 10537361549) (lf 14564368581) (lf 105563585773596) (lf 10537361549)) (node (lf 129205167038635) (lf 15772442819) (lf 9396248588) (lf 129205167038635)) (node (lf 8523358271) (lf 140203773485231) (lf 111063828348996) (lf 8523358271))) (node (node (lf 1433759) (lf 981897982156300482) (lf 3178833) (lf 1433759)) (node (lf 14966579351) (lf 12765696388194831515674) (lf 125358016593996) (lf 14966579351)) (node (lf 95119165653132) (lf 61029808136231) (lf 12349243412) (lf 95119165653132)) (node (lf 106115624272048) (lf 1728691) (lf 7231790286609372577804) (lf 106115624272048))) (node (node (lf 12013707411) (lf 6375989319) (lf 3490145) (lf 12013707411)) (node (lf 11208532131) (lf 1826911) (lf 1917034) (lf 11208532131)) (node (lf 16040583343) (lf 8121032807) (lf 12349292570) (lf 16040583343)) (node (lf 46734412161093) (lf 136905708339416) (lf 7453367392674450538516) (lf 46734412161093))) (node (node (lf 18790744084) (lf 123709085524113) (lf 3219847) (lf 18790744084)) (node (lf 125355869642884) (lf 193520556818464) (lf 123158993305676) (lf 125355869642884)) (node (lf 1573049) (lf 130857656139978) (lf 96768432144426) (lf 1573049)) (node (lf 126457260597442) (lf 140204243140798) (lf 1044936279357980704) (lf 126457260597442)))) (node (node (node (lf 42334217805837) (lf 1044949476249747652) (lf 3391803) (lf 1044957171689521246)) (node (lf 6375612447) (lf 136904298930389) (lf 9371954881531346681884) (lf 6375612447)) (node (lf 1417261) (lf 107598678076773038304280612) (lf 81373255860236) (lf 1417261)) (node (lf 140200686117051) (lf 1144045712696983726) (lf 127556503011396) (lf 140200686117051))) (node (node (lf 1187857) (lf 44535388921869) (lf 3490133) (lf 1187857)) (node (lf 6509830173) (lf 122610245001371) (lf 126458065109076) (lf 6509830173)) (node (lf 3154468903) (lf 135805726957799) (lf 114359142055956) (lf 3154468903)) (node (lf 5033730115) (lf 958549) (lf 972862191302819852) (lf 5033730115))) (node (node (lf 14161207443) (lf 14966989007) (lf 3211631) (lf 14161207443)) (node (lf 11476983971) (lf 8523620447) (lf 8043699252721969889338) (lf 11476983971)) (node (lf 106114751783085) (lf 136904835916005) (lf 12349341728) (lf 106114751783085)) (node (lf 125908377215173) (lf 1007723) (lf 999917874464931860) (lf 125908377215173))) (node (node (lf 10404368998033204142098) (lf 1008921229322190992) (lf 3473789) (lf 10404368998033204142098)) (node (lf 15436406946) (lf 123710025179297) (lf 123159530176596) (lf 15436406946)) (node (lf 16644571321) (lf 7315742821) (lf 127555160834096) (lf 16644571321)) (node (lf 44535120453701) (lf 3514795) (lf 936849888703545382) (lf 44535120453701))))) (node (node (node (node (lf 1335443) (lf 114912455614661) (lf 3293455) (lf 8560226090190170095654)) (node (lf 981871590655615122) (lf 745555) (lf 123155772080156) (lf 981871590655615122)) (node (lf 7046832167) (lf 1013431976446263456) (lf 126458870415456) (lf 7046832167)) (node (lf 104466155454634) (lf 1957999) (lf 13960151120) (lf 104466155454634))) (node (node (lf 112711552835717) (lf 58829979623499) (lf 3440961) (lf 8781587036667273412678)) (node (lf 10805829783) (lf 136354476007636) (lf 125355869110316) (lf 10805829783)) (node (lf 11068532857727317475340) (lf 127558718603460) (lf 96766418878476) (lf 11068532857727317475340)) (node (lf 1144019871287591070) (lf 811091) (lf 127556905664586) (lf 1144019871287591070))) (node (node (lf 10805715085) (lf 112713566560397) (lf 3440987) (lf 10805715085)) (node (lf 106113677893777) (lf 1794205) (lf 126458467762266) (lf 106113677893777)) (node (lf 12819243183) (lf 128108608413863) (lf 11141300262) (lf 12819243183)) (node (lf 15235326147) (lf 206716307144808) (lf 1044936278015803404) (lf 15235326147))) (node (node (lf 85771907383428) (lf 14966972615) (lf 3408249) (lf 85771907383428)) (node (lf 1351717) (lf 1144037465621479630) (lf 119859653066816) (lf 1351717)) (node (lf 105564995944592) (lf 128108541542600) (lf 107763145932836) (lf 105564995944592)) (node (lf 7822338331541218279556) (lf 2089087) (lf 936839992025153574) (lf 7822338331541218279556)))) (node (node (node (lf 2483134469) (lf 128107132035271) (lf 3408169) (lf 936849888971980842)) (node (lf 15944730714125) (lf 14564368595) (lf 136349911810076) (lf 15944730714125)) (node (lf 1400875) (lf 15369789635) (lf 128658162139236) (lf 1400875)) (node (lf 1564735) (lf 140203773485287) (lf 15973417070) (lf 1564735))) (node (node (lf 1302673) (lf 129206509461699) (lf 3293515) (lf 8781695136252470034526)) (node (lf 12819095707) (lf 12765696389844703002698) (lf 1523770) (lf 12819095707)) (node (lf 96768634470564) (lf 61029942616135) (lf 87970862596116) (lf 96768634470564)) (node (lf 106115691389089) (lf 2023603) (lf 14899937374) (lf 106115691389089))) (node (node (lf 14027202705) (lf 7449747535) (lf 3375457) (lf 14027202705)) (node (lf 1008911880453079196) (lf 1745101) (lf 139653010145376) (lf 1008911880453079196)) (node (lf 16040452267) (lf 9076870067985174806694) (lf 1769622) (lf 16040452267)) (node (lf 14161633475) (lf 136905775456441) (lf 972865490374623252) (lf 14161633475))) (node (node (lf 10604437650) (lf 53331750395977) (lf 3506553) (lf 10604437650)) (node (lf 94569074278532) (lf 1144036915530023070) (lf 123158724870216) (lf 94569074278532)) (node (lf 102266595197074) (lf 59930565173323) (lf 12349390886) (lf 102266595197074)) (node (lf 1630279) (lf 140203773386943) (lf 1044949472826425424) (lf 1630279)))) (node (node (node (lf 13221601413) (lf 128107668906181) (lf 3457325) (lf 1071965575314260038)) (node (lf 10805813397) (lf 119311307415701) (lf 8043735265026314502172) (lf 10805813397)) (node (lf 129205167022243) (lf 8634112179769926238370) (lf 101166881923120) (lf 129205167022243)) (node (lf 8523341883) (lf 140203773452495) (lf 114362363281476) (lf 8523341883))) (node (node (lf 1695903) (lf 1053955576194228418) (lf 3375445) (lf 1695903)) (node (lf 14966841503) (lf 14967070923) (lf 1671244) (lf 14966841503)) (node (lf 96768634421388) (lf 131407277777123) (lf 104463537258516) (lf 96768634421388)) (node (lf 106115624272032) (lf 135255098540210) (lf 7453151215494289850380) (lf 106115624272032))) (node (node (lf 14161191059) (lf 7449862223) (lf 3514795) (lf 14161191059)) (node (lf 11476967587) (lf 6510338139) (lf 2031736) (lf 11476967587)) (node (lf 1450033) (lf 8121032805) (lf 107762474844186) (lf 1450033)) (node (lf 55531042086981) (lf 136905708339384) (lf 7674728321559367811092) (lf 55531042086981))) (node (node (lf 1269787) (lf 1008921229322191048) (lf 3391869) (lf 1269787)) (node (lf 843815) (lf 193520556703776) (lf 125358016593996) (lf 843815)) (node (lf 16644571321) (lf 130857656139946) (lf 12349423658) (lf 16644571321)) (node (lf 126457663258823) (lf 140203706269886) (lf 1044936279626416164) (lf 126457663258823)))) (node (node (node (lf 9887652997286160605188) (lf 1044953874296258756) (lf 3440955) (lf 1071984267011932264)) (node (lf 4228112411) (lf 136903762026697) (lf 102266124582956) (lf 4228112411)) (node (lf 26941055131685) (lf 128108474425541) (lf 84671790792716) (lf 26941055131685)) (node (lf 140200686117039) (lf 1076488969238724782) (lf 114362497499206) (lf 140200686117039))) (node (node (lf 2214731789) (lf 42336231399437) (lf 3539285) (lf 2214731789)) (node (lf 6510092321) (lf 999919527894007962) (lf 1736788) (lf 6510092321)) (node (lf 4228243495) (lf 131407277777095) (lf 122055723565076) (lf 4228243495)) (node (lf 5033746499) (lf 17114800375) (lf 972865489837752332) (lf 5033746499))) (node (node (lf 12013756563) (lf 16040730831) (lf 3309935) (lf 12013756563)) (node (lf 12013854883) (lf 8523604059) (lf 8043735281518988918842) (lf 12013854883)) (node (lf 106114751766673) (lf 128108608659657) (lf 91270471270436) (lf 106114751766673)) (node (lf 117111478853765) (lf 1007707) (lf 855768601662570522) (lf 117111478853765))) (node (node (lf 102815008792731) (lf 1008921229322158224) (lf 3359103) (lf 102815008792731)) (node (lf 15436464295) (lf 123710025113761) (lf 8486511200076538052698) (lf 15436464295)) (node (lf 11585104751532957909034) (lf 7315742797) (lf 12752191550) (lf 11585104751532957909034)) (node (lf 57729259987013) (lf 3178765) (lf 1044936279760633894) (lf 57729259987013))))))
set_option maxRecDepth 524288 in
private def p11681 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x119c222863088b70f041a7443d887a116a072c3c3069d035e07280d7065117862f0867a8d1f076c341427f809a09fa314c19d0c5119fe1ae830b0cfd15ce1ae85728cff0f041a443898712134a33dc2850d1100b6022802c879701941e54655800a03ca0f0c1e10c9303b419643db87b60f2231bc467078d18be06e814b023518a61fb83f507860dca306c3bf07e9182e2e785db05e21772302c3db0bd90e2e129838a873b02941ce45f3850619ea048c0b1012116fe0a586368b7b09ac0a7803a8b3f0ebc0c3440f88d20f1a0f6c35d07aa0d2c1a4815104ce09c4240832a828b051407f410d821a07b422c840e8b2f001c00080f28a1f035407e44f9861a0ca21b9c265029e0dcc1cf437d86fa143c1c084f886fb0dfc1be84f68117022c2df85f28afb013c0258306886b10d41dd4249849209da244c48301d212221cec0930cfe021a1cdc39b00720e72200c115025d0c6e1c0831a857b0a1414541a983520f1a048c2bd010d022e048808b0b790086200801e8027004c010457b8b0616040fe85868a4314842c9859f0406168a290c5210b3a07f42d64521840214822b9c30b064d154e32485b08a5b0efc1ea452183fe165a28fc30b06511036206857285eb0bd4328444f830605ba047c08f0a5e1474046852c811f113c290808f0aa5113e048808b0a3d11361df83d68893040c2bd442f885e182c302832f0c1910be2178629066218aa217c333066a18ba206c1030af90146028829a81430c2c1a640518882113a020c6550535008602080a1011e0ab4010840d00a1091e123807d838608d2028c051011e01f2210c0df01f10e2e114838b089a10ba0e8c1d1076d0ac6210844905611a36244806509751a2e1e183f08d070c2c341467186520c9c00d867082270c3408983768d130b6c1574669800219a2343c3c107ad1a16032806a8d070d7c193468185d20fda203c44d080d19fe16080cc8cfb0a14146467b80ca0a6c32a828c866f0cdc1db467987c20f922dfc08f0b7d038e07180e5076d19de017827c8ceb013c13e45b580960f66055803a834b09a40fb416781ae04620a3c0a9028e06c40d240ad847a08e42da406f82ea0f62012c15f004a04ca02cc0ad00b201ba015c049005505860b3803102c119ce26b831d86ae13420f6c309063901ae141828c80d301ac000806883cb079400281ec8ce3070c0f3466f87aa0eac19443a78872116418d83a7051507161d88329064e006c0e281e68cdb0c341ba465b83ba0c9a32cc43d08de18ca325c11506ed191e08a81868bdb196c319441d883a178622384690c65177e14282b4862f011c01d4271838208240f9409f84e2177c04f80a30bc109c6050809f0bd904f6055804d04e10446189837481a704f40698110839b0c5c1db41cb839a072c1db447b861a0c9a0cdc19b007502de0a380b7080911de05b847688f3099c0fc447782aa18fa239c26703ed11ae186837a88c7099c0f9402184860082230c00b03d1117e0aa83a088af02dc1744403838207e2088c01f080604420e3c1c7038a0eda1f5c2d10c95006600c864687d30f8432c43bd87b60faa159c3df05650abe1ef82ae851b0ef414643bb87b60fa20bfc3e102fd0ad61ef82b485630f7c158418187c20602145c3bd05150c6e1dd831a863b0eec18e444388d6110a20dc46b08350f9623c83e4886711e4219442b88e6118a214c42b0851108e2158422881710ac205445588ae1152224c457089110f622b843c885b1184216444d889a117a1f2c47707c9109e23d83e4883b0f7c20e42618782109a0e4c1c904c119ae053807288630bf405582ec884b1094218440d87fe11cc2064669801207aa177c02f00660bba202c04f04e3097401d402d805a09c4202466780960332332c0330072058a182c30504fd1026204802c8cc700bc01a816288c7101401643a988f2118c1d440678032019a330c0d70265197e06b80ee883b0a1c16b82b082cb00d40b2441388f210720b2c02f02c9100e209844d080519760a280f887930f2432dc3e508ce11e423b441188c210421fdc05300e10f2e1dc828507950bd61fd843c85030a0417a444588f21112234c46b08d1101e203802c887311e421c465982d2065c0c040b384be00ea036c0b300d911d60598072880311d4200463582a203e207ac0d7023503c6078800301e9120606a80f887d70fac21ac635078d03860e081f481bf037c07083b6884f0a7c1fec36107a90f2e146843d07960fee1fe846e87f302f417a41a988d20fec21381a884e30fe421a82708833120420c4451887211e4228443b88d610ea32bc3bf07e5195621b8441890211020a6c14d0231194e1e3845385e60a06234846b08a509de13b8033050119461de82830515193e000800903cd19360ce81888c970b2406780cd015206d2175c1c905d519262d482010b41191e033800701e51916017803305d10d0e019803701990ce619c8343076d190e06c80db076d098613081f28c830f541e081f88c7f09ac01d40d181560ba2067c0d1005e033a31ec3bf07b118ee0a483a085d7098411a42e785d600dc173463984b208d231bc0dd023111f61dc83c9063a119c22cc47908b1105e1f2841708c211f213ac27304ea00ea31ac46508ff120423f463387720f2a080c0dd02960402318c3df05ae0a1c157410b81ee042a1e3c3b9078d) (ReplayFast.packedGroup 6 0xd415d41bd847206f21d3c26708610d2e189834a8577067c340428189da0b74275415182a203fa111c1d7074d06161da83ad0d3a0aec3264027830a009c3504153850218ca050c3c10cfe028428f8153090108861118403044116361b086868aeb019432c806a8adb03a42684567871e04422b2c38507c914c629883f48ac70674298869c87530f840b483a88ac3086413b455f868213ba298c1b7036a073c1f94011801e00442b344bd839607ca245c48b00ca12f2293c2eb0c72086a123c0370ced04d61bd813504ca091a292c3e10bd9148e08a81348637075c18d447d874611f225cc4bf00ca1232242c4b900ca12121ecc26307b113fe16e84fe8a0f01bc1bb44e389c6168220bc385003a105a1c5c3ab0cb506fe0df838a81270a0c0eb828a80c3030c049807300c108b608a837a828708b41bd4129828604a212fc2cd05d108a6186832c8167013412f8228809f013c05944e587e20eac1ba40b3829202ca071c0e302350c1610685068453086418241298252058a0dec24d037a08a219ec2d105490cde19e833689c716640fe85a889b70f74271419189b606442724195832a136a271c3df07c2138a056c0ad0bad124624885d9047e16e2248c243047216da0f5c01b03d50eee13481f8831b16342b781050ac902be0c680af030d09160328490840f055c07841258a661504083853082130eec08481250ac604261dd8109020a15b2092c1070abd023610383268117022c046412387820f52090c01d0489047e09281210a46047c29341218242048c2b141258a4a1584092857486930f0c18983488ad7002c004816e82db0f741bf83e481070c34004811502da192c235818d04ca020c11a41e383c61922200c1150802012609a8029809200a222fc26508bd144625d80e909411436189837688c3029433341d9833a1ae4306865703b21a7a1d3c3a70c6d0d261c783488007000c23041ed8cae07b434a41cf84d6073a206c26b04c604421a5c3c3071e0d2a0b8c0f702e10eee206856a816f1a5405b865685b70b6c1dd44e985ae194a0bfc19702d205fa048c1150316061c1d9805f01220dea26dc4e9032e136a1cdc39b073e09ac1fa450784b607da282c1c707e902362dd85cd011a173a27ec4fd0a030d541ab850c89fb14441a985128233038c08c442b84c601f2043c2ab010d04fe09f842a829700040a544f582d2060205ac0b500e5052e00481e880af002c004805681bb03740a580f889df054c07f44e785ea18ca223c33506621852042c0a501091046186837683570c4c3254045808a06aa1f6c22506e90f6e05e85c882e305a40b843bd8ade0cd42c1430f8c96045433d42b383ba1a0a0f6c3c103d905760af815d007505561df83f102aa183213cc3c307320fca12ec04d016507660da81cf829216d20e3c1a1033e00ea0e1c3770b7e0d3a030c3ad075e01820d1c30f03b20c9a0cdc02f088d02561868329012a060e00d832682af0ecc06c86b482070ee41ed40d3839e08d2031c0630ac90256186837b0cbe0ca2031c0630af101de12e827880df054c07d4063820615ba02bc16f038d015602a8057076d00f616382cd061a04541bb837b04ca0b4c11a81cf03860c9c0058063033602241b58095072a0e3c0d1807701f200f401181330cea0b4426b836300de0f4c0c1811d02ae17142fe860f0c260044069418389de141c27a85f909f901be1d7806e82af12dc13784b2812b0b34186811506ee0dec13282d3046a070c193819b05a202542b9835f0546042a04ac3a108be00c404a818a821705dc2c44063859a0c3408a837b06ee099411a81c3065a066c193835101ce073c11286c5004604cc0ab804b077a0e3c1e3846708721114085807705a2018a03bc18707da0eda031c0770136018c33e84be80ef01dc0c182b305aa167a085c3c708da10440858500877b0d441c386c303160b4403b83bd09b20f1c21a82db08ce11142ef84fc877b139c282819507791b160cd830d022a0ddc1bd82650d8a068e1ca803b03461b1a362c3c502ee0b4404a818b08be0d7c1518588812b01fc04a803b029204ca0cdc115061a0dec1bb82650d8a06640c5807f0076057404a8132833306640cd46c780fe062a362c02302be04ca360c2670441110e143822705be1b0422182ae8d8700c401781a68d830b7c143829a8d7f0f0415083fc8d7b0b0c26446bb8c1a0ba435cc65704d6183235bc1cb03f11ad6193801b01dd1ace1b1852c888f00dc13c41ed861607b2207c40f088d1a0601c814f0d011ac613582e880bb0174038405180a20bca357c3c307e51ab622186308c0b0ee430246ab85aa063c3064691850e0b5c14d4289800e002c14442ed80660bb2195c30b06550ad615786910569114e22986328d530b4425f45e1844e1782353c6a1030d1a9613182650d291a4603b869089970b7416b84ca86b70d6c25946a386aa134a348c2d50d211a860b5816d00191a46348869c8d3f06740db469d833a0fd234dc0c7037118a616f83ba869b0d341a5826903e50fe616e83f88887110c223440b8c52102a34cc179036d17b61dc85ec8d2f09bc17943c987720f2233dc3b3030d10fe33d83c6881706742cf4075887e102c03a4695877e0fc20e8c1cf03a1105e20b81268d27005401445f981ee07542fc4691875e19322cfc59f07e9009e01381328cf7)) (q (ReplayFast.packedGroup 6 0x3c0d0868b00860df418d4043881a0572007c10b00920484074814902c60674111818d028e06b40cf81a101120f141b281510bee17fc2fa815d001e00861be8121078a0d9428c83c8801f092c30f8141023a0f9c1b5809d04c6101413383790c36111c0958043071a171c22e800f004102761b5824b0c3e05041f3861d09ca02741758259088e186c1c68043080d06360858049024203a40a48137078a026424741638092042c09083ed02920f140858049024203a4137815f02c6115c061869882c70b44137815f05c20fcc1fb83ab07860b1c1ba836505d610ac131827d043a15c20a4c04902160e0c12f822302c605240ce85b882930f14137866502920f0c177416384be042c1e2838f02c605e40c6416384be042c1e28049072a04840b180e885df05e4298416384de058c063869884bf088c0858049024203a417783c504be067426d838307910bbe11180490216048407483c504be0b340bc8311031b01241e2818c84bf09bc1fb86630cca097a111c10b0092048416380e8831b0d940c64121878a0afc27e8459069503a607482ef070a0ee41e3846704460484161837f0791088e1dc846704460f8a074c049021603a40ce837707db13541ee837d07910f8e33c84a8870b0e0425b42e187ee0b84171815d04dd0dde08a80910b3d03a602482ef0706128c07482bc85eb0e3c357410b89b201241e28673021501fe08a858103160c3c132807e82170bbc08584b685df012426842bd88fa0f220c6c151031909be0bc81b4840b15ac0e841ef85de15f20f1c38707d903960b684270991012602480e482ff05b41e4404980921aa411481d309ba0bd41e3416d89460e1425b404980920ecc02484dd06ed048633c84aa8093012426e83c708ce10e411481d309bd040e15e84be809301240ee822901cb137426a83dd048a0f22024c4b7078a0484164827707c613741e3846d085a119c2098049096613741e3846f08aa119c137869705aa0f141dc83c9020605b428d84d909ea1352024c24509aa12cc186822909f2157413781e303a6005c1b48049040a12bc08781ef02fe039426c43e385921332090c2c9077213741e3846707c610cc25983c907ba135411481d3099a123425184b704de04821f1c3e30946159425b437786ee135204bc115012d005e20080170a45137e32884be8547085c15144dd86a213e415f44a78a4208742594497871e1042088c31302210d2e1a8834b0a01115e1ca8393007500ae00a802a86230f0c1c784ed07e60c4422b4279833e09e222cc38f01ba14321d1c283050e125a188c2630acd076e0ed822881fb03f42ae831086370f1c1e4846707be0e8c1f084a708b2137c18d84dc89ef0d4423d82be89c30aec0b3437b8d820882117c37b06ea0e540b341a7845e0e4c1ba40af830e02bc0d34031806200cc1d0412f89fe1422024c049025d129e1ef83e109c108ae115837a87070e0c253838509ed13fe27f82d70a05142627f85088aeb08ac235457183ca13c2248c2ad0b4d02b624880ad0ba915a62cc85a9040616c22aec0dd0abe104227dc4fb06620ccc30b44fb8bf60cbc30044f18a4212ca24ac65d0c6a06e2224c571089215a2140c031006a033211ec23d05020b5c278448788e6069434a438b88ea02d41fa437186ba1a1a153c26f09f505ee026827c829305241cf410b8702040a067c5850b1e0dc42bb40bb821602ec16480bf897e15d424640bb878a05ec25880bb019e157205dc0bb017d042e16682d1078a0a9c085437787ba0f2209dc2d3096d042e1e2810a817f02fc24a413586c60e2a04bc13506ed018604b8060805b04ec01640a186ba028223ec3e308f902fe05f848687630eb41d845b9857e136c1e4412d857e0f22015c12d0055029e0398475014e06da15fc6a306b60f1433984d50d1e09141ee85ec832b08dc15f4191832a064227fc2df09fd0bb6176812e8a0f011c09941e780ae079a15ec2bd0991124e1dd847907e10ece12284d4873312dc26a822709910d3e018803904f90406080850680a70164029406f81f601bc08942ed8d2604ca0abc3b302ae0ca212dc02f05d9090e16f8492847f096c25e408b87320e5c01d405380a6022a11ec2df050104461a7811081a30e6c1f9407f80fe0572040c0c7018603442de80810315073e0d881ce847308fc121823d04721702121c6110486170a11fc5c50c3208fc30941cd80ae05bc0e6448f82f206ea1dac56b09790ec61d883b5091d16de0ce869d0d620fca0a9c2d702a50d3e0e4834e8b6b0a9429641c38626070a2c0c1150cf608b215bc2b70cd914a61c781aa887b0c6c21e80928a3f0b0c15244f586d213b61c7868a802714d42aa85290b021614009858a89d70f7c1e4442787be109a111c381044503961c780e489970dd41bd814f0231131605a84750c1912761b1829f07a90c4618880d5065111de23b83d906e9126624c82df093912b626584ad09890ae61db80d38572098c06944cf845a09943254297852e01a2261c115026513061b38365042218f2256c2df099d12960ce8186849f187c22385fe805b093c01641cf87e6073c1fa438387060e04252448f897a0d3a0edc4f903b60da21bfc3df07c212b21aac355078d09161bf84b6841f0914261408d841e0232158c2b109e9100e24780650981082e196820b065101b602d806c8577) (q (ReplayFast.packedGroup 6 0x118c34a410386c61132080c3c107f903be352823680730a843594031807200c203ec22700f9017e02f844e81d7016c0384077809a01da064c00f09ad010e064804281d30a8431e40e783aa12ca018c35d06550096012803081cb1a6c0dc80ab011503061ec8566817715ec25940af8a260544041407d8d5a1a4203dc35d024501e6335847503710126024825104ae188a024c62104a618aa022c1f1025500f60c18328802f13ec127400f801e12fc00e84c9050a005c257807d06d600f42588049099a18cc233846f08e210e422284550852040c03c80bb008a01ec16c82af049a0bca03dc07b081210940578630808b030402282f68177048400e800f007a18cc23384390206074c27b8017096212bc0c98159035102be15681bd05e501e600e804903861332024c00f097e007426483cb059a123201ec121002e00f403e80af00920e3c13c84ed07860462024c0af00fa007426483df02421a8c024807905a605fa024c3c503b6012203cc017095e0074264848d00f2048403e830d007a003c25f822f044a103c2ef40af807a048403e830d002e12bc00e84c9078a02ec166826f091a03ac03c80e5031e0bd405740e5802e12bc0b4807d007a003c25f801d09920a14158818105aa107c276841b02e2134a05dc017095e007426484cd01760b4c2468079083902ee007812100fa0c3400e84bf078a12dc02480eb0c66119c21c810303a6075423d84b306be02be2698101010705e40b3407d857e135400b84af001e12fc00e84c9050a0ee403e824505a6123403c83c708ce11142ef836f075101f600e84eb099100f600784bf00fa020c01e407d89b201f415f83c708ca11fc00e8629099100f626c807d057e0f1c233843909aa048400b84af001e12fc00e81490d0612cc08181d5096e0b4c01e836d0a4901f626c801d0992048403e866d070e039400784bf0107074c273407d844a136405782cd007b136400b84af003a132400784bf091a01e42ef844b08460fa200bc01d0992048404184d5061a02ec11684cf0c960e1c00b84d9007a01f4072c4f705be10d200bc0bb0242020c26a801701d60c341e2852909a6040407b856f02ee02fe0ce8110817700741dc80bf0c6611a416980e4815f0484186801d0992003c25f84cd01d218ca041c00f06d60afc25f801d09920f1c23384390cfa04d4007808306d60afc1e38467088a02ec26684bf003a132414284b70732178415a84d881070dac00e82cb048a13241ef812c803b007426a83dd058a0ecc096401d801e0b0426682c5003a136425f84b70c0a139c16e824108a500761608121058a0124073800f097e12dc1dc80af010605b425180ef08d6043c163848d003a105c09383a5082a11a421d83c702760a2a077c121058a01240578083094605b425b80ef0036005427b82c7091a007428a83c881df08cc09082c5009202bc04184a302da0f1435080ef022e1294258816102b617b40be851681df048405782c5009203bc041c30d045a03ac076808304660032057c2c5058e123405784ae8277074c27b40af801e12fc1f084cd096e18cc27385ed08de090422a80ae826b0b4c25c4121824202fe00780be8243003c25f84d10c66119c21c8093027503a61428134801f0b3c00780e70242077407484d083bb1af416782c903ba12cc15984d306aa119c09084b7099a0ee41ef84e9087e08ec1f241dd8d7a0b2426682cf096e04841e3846f08aa0b5c34b412185a2048426884f703ba0d6a0e1c41d0991059e07b856e82330c2c24b81c3081a16fc08c816704160ec20f4c01b03d20a7c0f54271877a163a137c2cb001d009e084802700c509ae07f83c3084109961dd856b0d6d098e303862d066a1892048c6090666189a03bc2ff00ed02261678276804f0f4c22440258c8e04541878581012202241d7818b004a0994282863b004d00c608a830f0b0202442058265006218ec1764229864a0792095c12b07a607862d081fb03ea0706004814380e2153a095c1fb0b4607d400480710aa102be05e82f681430aac173409789c612ca01ec30d03c20454325822d0aea1a9c350845f025602ba00bc30d007a045411480970286005a01cc3c106ba0f5418585730142070401c834c822300f41bb40dd8a1a03740884039890200e4138425f81da03ac00642598642165a125c5850b160ab42aa407f833a01fc1bb423183ba08a2115c3b503e504d62338465088a11fc09a42238512190a054c0a9015618320e5c1cb0925058e038805d000200240b141d183a208d20f1c299075a0f520ddc15109de195a0d2c473034a0fc20d5c3eb037506360c681b6834f141c176419988060aa403485da81ab0354080418d8cce06d2035c06b08a20fe20b1c2cf03d20a620afc50b054e13ca0a4c38909a901fe03f84c28283002c32a412186ae050416781208283048416283c7097e13242338285087212e4146413585b6078c344412b822a191c26780250331048618c8120815f04540d58391015d03a607482bc824312dc18e8381001e039c15e400f801e02ea085c2e504621392074c38509a1027618a81a681130c541154081826a1272021c26b010100860448484801f042c0a48163001e06340af8021072e071a010c10b009205240b1818d001e06b40af81a108ae0082007c04902160484074814902c60674111818d05a2) (ReplayFast.packedGroup 6 0xfcc0ce81af001e00cc064858d002208ac22d40118ace034c135400f89da09e4060400d801a00440338151001e0072008c179001b003400083bf0022158c0dd81cf07a6006c009c0f102110046011839501520efc000800d09de073c12e801307a604241ca80a907260c5c07881410b2e00440f4816f0256129a009c0a90046115c063839504ba0efc0e784ef07260c5c000800d089a0d9c10b829f00d2018c0788597034e02140da837307de004c2c34023800200341b586570d2a06ec0cf8147035e0bf409e844d06ce130410b80230d4a0d0c015c56f013208e42bc81390b0a163c2c18271037d008e0008657033e00340d7844d06ce0a7c26081bb015200ec063801f80d214d4138848a801b007c1df800d0cda195c34a86a5033a0adc015400d803e0efc0e780a90002003401c830d07260e5418b8023008e07640ce83d309f200f432f8048808f00e4006801f01520efc0e7839507260c5c0118393061a0efc00082a505860a3c01584ca80470efc0008277017e04dc076802308f60f4c0d280ba80470a540f3401f8072003413b830d001e144c0af836909f20c9c06a80e10046007c06180c708ad007e0078199052a007a011c05504c5008632b81af0205003600680470096031c0178039061a0084008806f004606340bc83630002020419382970029008e00780228043003c0108023835e040c0574021861a00841b1860d077e055c15c80948043003c07e807a803b014c2b7400d803a0e4c1ca8457038e0034054802107e9007601c830d003a008c32b8695033e11da00ec66d017e044c1ec83f107ee00740e3809d06860264030825f026d008e01c80790216071c01140798cda104418682bb07b20fdc20581af029a138406b8231065a0a8c2c44039801e03f403c803900f7020c2894079818a032c22b866d061a0b2417d86710d2a0da200ec14703660072033c1b5036206cc00e81ce80ab0244198832f0c05014e07b851280a31a14141804f886e106422081730d560a6a024c207030d01161e9857a807f038c144811a805b013c05b4025853a000200dc19d003614a4012402b840a08d2014c0a70a91009e259827f0a41008e15b83f6804305e400ec0210786045c2b780f707860efc00e8512804300840db866b060217aa010c1b701720f0c08b8167077e0f0c28984cd02a6131a00dc19d00fe04542cf830f0046062c0588456803307f425940118cc204da006c0ab0c7d000600d83c107aa00041a38021001a040413b807b0022079404b4001803601ec0468001007e1624006801b02020f041ea8021004e06cc2a7805d00b203ac0388073016a0e2c04d808f066e002401b85af005a03740ca400182860044006801b004e0084080827700f607941e083d5000200240148019005500fe1fd854e8037162400d8351007e0d8c2698045096500fe00884bf09a2134c010801b06a20c2421e84b68037006c2a7800d004201cc03c80370cea0882015c2c705ce12b42d7401b804200342598277023100461688010803312cc08784e2802300442c48019003600ac1e7832501e6036406d8293076d00ae008808d003202041ea83c1001a092400fc11909650066008801f07aa078c1d583270031007e0088589079e007c190802b00aa019a015c29900ba153a00fc011003e00640b1854e803f02040464011803e004402882c3007e0a6402e802a807f0144161801107f600ae00684ad0be1007e2c48021005606cc00f81df005201441618011001a153c02c83fb011e16bc016c49905ba044200fc01f00220144161800d0259007e1e0810107aa007c2a7402b80f2153a00fc05d07f603ac0b1831f076d004602885890a5a183434a81ad0abe1122006c00d0042153c039866b016a00bc01b827b060d003616486bf004200341df86b30022014c0a081eb0c1a05542498121043500462c4800d0d66008416482cd00d21afc0dd8449035a183435c82d505c60574086400d80a200ac00682c105920b3435f8589060e09cc00881ad02a21122008c011038207e2008c06900420044337821f0972172c3348070802306e431d8589028a01a41e78215097206e401085370a7e028c2e5805901d601cc01f808f03a2198c28e811d002214bc00f8255009100ae335854e801b162416482cd00d20b0435f80210a1e014c01581af0366032c181800d002b12e4092400d80d207ec1e78363044605042cb81eb001a01c42938015073a086c04f83bb097202b4016402b8042014c097802b0371014e16486bf05f20dec1b1814103d6049c10d402b858207bc01582c9059a1afc1838273025218ec029808d8b2e050a029c3070d7e143c1b183d5075e0eac0c3808d0a9e01c42c8813500a604ec1078197048504ee03481230ba504d6034842f091614fa097c4750a9d04361c1810d025e1222086c5d109161a3407b810c825f17cc28840218596133416982cf00d20084028854f0cd612e4305402185a60b3c16582c50042014605a854e804309b401083bf0716153a010c069099a12b42ee802100a104b62d7812f047a07c40f04021850e00841d1412b877e072a093c26708f20d84320410d86a6043201fc07100f20004014401f807e007c2e9813f07fd048e07b84d2805b14cc2a1802d0a7904860d082748233154c0708568822f05440a281b482230b5c24d410f867e)))) (q (q (ReplayFast.packedGroup 5 0x125200ac049006600540258558802b00ec00a40338b5600ec2cd402f8192020413b40278002009401382cf0ac1009e01983610002010c16783d30006009c05d81c9005e009416886bd03561184125403380020a5400083d306c202ec0db828f067201b42a4402f80020f4c0128033005e0b440c6403380660d8400083d3004a0f04028856304b6010c05d81c9097a1af40b5805f049501461b083c100020f4c14a8033045602ea026c0a5010d012e2d282ad0b55011e1668047097101262d984910ab5011e01280c8808b01340cd80cc80870a54000403f840212ca01ec359096500ee10184b2807307fc259400f861a003a015c5510a8a04142a3402789660e9c03b857a8047000c21840218542000200fc06500ea1a1200ec33b068a0eda00ac557055a1652008c2c70991003e1b18326801b0194035400380020efc0548003033a158c34e865703660bf4006829f0b6e010c0c2828104d60efc2b1806900020f4c00a400d877e000c34e800105fa02a400682c30b6d003600083bf0ac60f4c2da40038002004417e800f01520efc0068003003a040c01081af07361aec1638280803b0074226801100ee003c2398003003e0c9405d401f877e06ec0e78062803b000c000801105fa003c05483bf001a06bc0d983d30cae03440dd814f0502007c04c8109077e0c8c00e81c50266081c1db401f8002004417e800f035e1ae41e98473004d007616186ba800700440078001001a007423980770966000c022852080070efc000800303ca052c14881cc803b000400882fd001e0efc0dd801d035e0f4c32b86b904ca007c0a081e902f6087200fc3bf039e042200ec00f000206ec006801105fa0a7c2268211042e15841df81cf00c6050407781b5033e0fbc07a80cf0056007a008c0010c1a06bc226814702aa003c05483bf001a03fc008801d06c60a7c07480cd01320b1c01f813301e2018a00ec60d035e00440a381ab0c1a06bc226800f02aa03fc0a3801d0452018a00ec695077e18340d7844d000200442828269016602ea008c69502aa003c0068033073d003e05483bf000209e400786950c1a0e5c0a381af007611342c68371009a0d0419f84b30af6015c0f48062801f09e41df800f01f204f400883f303da06bc226858d068e12cc001857a802309e400783bf039e0004240800d0c5e0bf4054839707de039418b82e9058604c408f849f0942120c0b48050801f000405483bf003a195c04581cf01ca00441e9800f04c201a400a401181520044045401d80020bf40d7801d0b1a02a4000833d019900760d780118b1a0004007c2fd0a3e1912006c00d078609e418984ed071e) (ReplayFast.packedGroup 4 0x1364006848d08860042012c0c909aa008c01084cd002a0efc001838b004a01f400840258192008c01084cd000a01a425c83db0919008e0648015000a00041528047004a01a4011864f00e214aa011c0c9000200140128069054a011c29c80c90002009c1e983d1000a009403482a5008e150401c803b0a7614f4182823f01d600c4011402781920014012806900020a940238534804b03240028001059a0a92011c015000a00f425a84bb01ce152a00ac2d30029007e00284be802b032400280150042133425f8019891a02f400f40158192001400082cb0549002e064858707a616b2002c0c900020a5406486bd000a009c00083d305a20a7c012800b0142005405d81c903ee07d401b8009010e092a00ac0c900020a7c012808880170324000829f000a009c1e98025090e0d9c05d82cf005d00160648001000a0f44014400581920f5c0128001053e0b4414786bd059e00140d9804506860a0433580230842002c00c803e801707240f9801500120132002c0c900020b3c1478025053e00cc13b80c900020a7c27880c90086000414f81f3097a002c00281a301d603cc01540438192000435e82d1053e00dc03984f10392099c00a8087001207d42b98597005500fe2f785e9020e179a00cc019007600fc2c940198b3a00642d1403381be)) (q (ReplayFast.packedGroup 3 0x75c268400583a60034000801b0007032400284bf095e0a0c3288169009d0006064800d004600842668015000200441df80030716007c141800b0026074c10b82090ca20d2421b81bb024611042f182f10535004e06484a3001e03c4268856d03ae1792005c0c90046004400a800d004200040058019041a084c1a78247005a0d2400780ff0025006600c801080170d4410c800a803303241df838b0a99004600284bf019200640118021001a1334012836308f6074c0088651086e1104348402581920a0c0118021099a136426882dd0082024a00cc01f0192008c0108019099900360648025003e13540118021099a) (q (ReplayFast.packedGroup 2 0x142c4854900ba016c00683b70002096403140058a9201c402d8009000e01cc01b803508ea004402c8005001603ec1d081f90312005c007857e800300040b24011898a0322007c001032100361e680c880170f04064400587ae0322001c1750003005425b801101920004006802300360014007801f0006) (ReplayFast.packedGroup 0 0xc2a4805d00e601c401a800700b60014000801d01f500062a4807300e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11681 : (runProg 5 (evenMask 217) (s11681,get4 s11681 0) p11681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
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
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have good : Claims4 f s11681 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1824,Z3373,(R Z7596 u28 28)⟩,⟨Z635,(R Z2082 u120 120),Z3881,Z635⟩,⟨(R (R Z969 u67 67) u91 91),(R u110 Z2493 110),(R (R Z5829 u56 56) u120 120),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1470 u30 30),(R u62 Z2789 62),(R (R (R Z6840 u4 4) u28 28) u68 68),(R Z1470 u30 30)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1869 u68 68),Z3595,Z7820⟩,⟨(R u7 Z720 7),Z2285,(R (R Z5198 u26 26) u90 90),(R u7 Z720 7)⟩,⟨Z1079,Z2590,(R (R Z6716 u4 4) u68 68),Z1079⟩,⟨Z1589,(R Z2876 u120 120),(R (R (R Z6865 u4 4) u44 44) u68 68),Z1589⟩⟩,⟨⟨(R u7 Z338 7),Z1936,Z3716,(R u7 Z338 7)⟩,⟨Z778,(R u126 (R u110 Z2377 110) 126),(R (R Z5380 u26 26) u90 90),Z778⟩,⟨(R u7 Z1148 7),Z2646,(R (R Z6746 u4 4) u68 68),(R u7 Z1148 7)⟩,⟨(R u65 Z1689 65),(R u121 Z3046 121),(R Z6993 u28 28),(R u65 Z1689 65)⟩⟩,⟨⟨Z436,(R u71 Z2016 71),Z3830,Z436⟩,⟨(R u65 Z853 65),Z2435,Z5560,(R u65 Z853 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2700,(R (R Z6794 u4 4) u68 68),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1757,(R u62 (R u57 Z3131 57) 62),(R Z7185 u11 11),Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1846,Z3390,Z7626⟩,⟨Z652,(R Z2131 u107 107),(R (R Z4946 u26 26) u90 90),Z652⟩,⟨(R u20 Z983 20),(R u57 Z2509 57),Z5846,(R u20 Z983 20)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2836,(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1894 u5 5),Z3619,Z7830⟩,⟨(R u71 Z739 71),(R Z2294 u76 76),(R (R Z5329 u26 26) u90 90),(R u71 Z739 71)⟩,⟨Z1103,(R (R Z2608 u118 118) u122 122),(R (R (R Z6721 u4 4) u28 28) u68 68),Z1103⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u57 Z2948 57) u59 59),(R (R (R Z6874 u4 4) u44 44) u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R u110 Z1961 110),Z3739,(R u71 Z363 71)⟩,⟨Z800,(R u126 (R u110 Z2386 110) 126),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),Z800⟩,⟨(R u71 Z1165 71),Z2660,(R (R (R (R Z6754 u4 4) u11 11) u28 28) u68 68),(R u71 Z1165 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7038 u11 11),(R u65 Z1698 65)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R u71 Z2022 71),Z3860,(R (R Z489 u76 76) u90 90)⟩,⟨(R u20 Z877 20),(R Z2449 u107 107),Z5646,(R u20 Z877 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2717 u84 84) u120 120),(R (R (R Z6802 u4 4) u44 44) u68 68),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1761,(R (R Z3232 u59 59) u64 64),(R Z7243 u11 11),Z1761⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1852,Z3512,(R Z7742 u28 28)⟩,⟨Z663,Z2164,(R (R Z4951 u26 26) u90 90),Z663⟩,⟨(R Z1046 u5 5),(R u121 Z2542 121),(R (R Z5860 u56 56) u120 120),(R Z1046 u5 5)⟩,⟨(R u27 Z1554 27),Z2864,(R (R (R Z6852 u4 4) u44 44) u68 68),(R u27 Z1554 27)⟩⟩,⟨⟨(R u71 Z321 71),Z1911,Z3670,(R u71 Z321 71)⟩,⟨(R u71 Z746 71),(R Z2318 u46 46),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R u71 Z746 71)⟩,⟨(R Z1125 u118 118),Z2620,(R (R Z6735 u4 4) u68 68),(R Z1125 u118 118)⟩,⟨Z1640,(R u121 Z2961 121),(R (R (R Z6879 u4 4) u44 44) u68 68),Z1640⟩⟩,⟨⟨(R u1 Z392 1),(R u7 Z1992 7),Z3759,(R u1 Z392 1)⟩,⟨(R Z810 u76 76),(R u126 (R u110 Z2393 110) 126),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R Z810 u76 76)⟩,⟨(R u71 Z1172 71),Z2666,(R (R (R Z6762 u4 4) u11 11) u68 68),(R u71 Z1172 71)⟩,⟨(R u65 Z1704 65),Z3107,(R Z7091 u44 44),(R u65 Z1704 65)⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z2053 u56 56),Z3864,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R Z912 u84 84) u90 90),Z2463,Z5692,(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2735,(R (R (R Z6814 u4 4) u44 44) u68 68),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u43 Z1773 43),(R (R Z3258 u125 125) u128 128),(R (R Z7287 u11 11) u44 44),(R u43 Z1773 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1861,Z3572,(R Z7754 u28 28)⟩,⟨(R u110 Z693 110),(R Z2186 u122 122),Z5029,(R u110 Z693 110)⟩,⟨(R Z1070 u69 69),Z2560,(R Z6563 u28 28),(R Z1070 u69 69)⟩,⟨Z1581,Z2869,(R (R (R Z6859 u4 4) u44 44) u68 68),Z1581⟩⟩,⟨⟨(R u71 Z332 71),Z1925,Z3708,(R u71 Z332 71)⟩,⟨Z758,Z2332,(R (R Z5374 u26 26) u90 90),Z758⟩,⟨(R u7 Z1135 7),Z2642,(R (R Z6740 u4 4) u68 68),(R u7 Z1135 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R u62 (R u57 Z2966 57) 62),Z6896,(R (R Z1656 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R u71 Z2007 71),Z3776,(R u65 Z424 65)⟩,⟨(R u65 Z845 65),Z2403,(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),(R u65 Z845 65)⟩,⟨(R u20 Z1187 20),(R u20 Z2682 20),(R (R Z6774 u4 4) u68 68),(R u20 Z1187 20)⟩,⟨Z1746,(R (R Z3120 u122 122) u128 128),Z7158,Z1746⟩⟩,⟨⟨Z609,Z2078,Z3875,Z609⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u110 Z2482 110),(R (R Z5747 u56 56) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z2769 u118 118) u125 125),(R (R (R Z6829 u4 4) u28 28) u68 68),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z1817 u67 67) u107 107),Z3318,(R Z7589 u28 28),(R (R Z1817 u67 67) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1830,Z3378,Z7613⟩,⟨Z644,(R u57 (R u43 Z2086 43) 57),(R (R Z4921 u26 26) u90 90),Z644⟩,⟨(R u20 Z971 20),(R u110 Z2495 110),Z5831,(R u20 Z971 20)⟩,⟨Z1485,(R u62 Z2790 62),(R (R (R Z6841 u4 4) u28 28) u68 68),Z1485⟩⟩,⟨⟨Z287,(R Z1870 u68 68),Z3596,Z7822⟩,⟨(R u7 Z725 7),(R Z2289 u107 107),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R u7 Z725 7)⟩,⟨Z1082,Z2596,(R (R Z6717 u4 4) u68 68),Z1082⟩,⟨Z1595,(R u57 Z2942 57),(R (R Z6867 u4 4) u68 68),Z1595⟩⟩,⟨⟨(R u7 Z343 7),Z1937,Z3719,(R u7 Z343 7)⟩,⟨Z787,(R u126 (R u110 Z2380 110) 126),(R (R Z5381 u26 26) u90 90),Z787⟩,⟨(R u71 Z1158 71),Z2647,(R (R Z6747 u4 4) u68 68),(R u71 Z1158 71)⟩,⟨(R u65 Z1692 65),(R u121 Z3055 121),(R Z6995 u28 28),(R u65 Z1692 65)⟩⟩,⟨⟨Z440,(R u71 Z2018 71),Z3835,Z440⟩,⟨(R u65 Z854 65),Z2437,Z5562,(R u65 Z854 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2706,(R (R Z6795 u4 4) u68 68),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1758,(R u62 Z3181 62),(R Z7189 u11 11),Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1847,Z3439,Z7630⟩,⟨Z653,(R (R Z2157 u44 44) u46 46),(R (R Z4947 u26 26) u90 90),Z653⟩,⟨(R (R u20 Z992 20) u28 28),(R u121 Z2535 121),(R (R Z5850 u56 56) u120 120),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z2848 u56 56),(R (R (R Z6845 u4 4) u28 28) u68 68),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z1903,Z3620,Z7831⟩,⟨(R u71 Z740 71),Z2295,(R (R Z5330 u26 26) u90 90),(R u71 Z740 71)⟩,⟨Z1105,(R Z2610 u122 122),(R (R (R Z6731 u4 4) u11 11) u68 68),Z1105⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2955 121),(R (R Z6875 u4 4) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z1977,Z3741,(R u71 Z368 71)⟩,⟨Z804,(R u126 (R u110 Z2388 110) 126),(R (R Z5396 u26 26) u90 90),Z804⟩,⟨(R u71 Z1167 71),Z2661,(R (R (R Z6756 u4 4) u11 11) u68 68),(R u71 Z1167 71)⟩,⟨(R u65 Z1700 65),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R Z7049 u11 11) u44 44),(R u65 Z1700 65)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R u71 Z2023 71),Z3861,(R (R Z492 u76 76) u90 90)⟩,⟨Z897,(R Z2450 u107 107),Z5680,Z897⟩,⟨(R u121 Z1279 121),Z2719,(R (R Z6804 u4 4) u68 68),(R u121 Z1279 121)⟩,⟨Z1763,(R (R Z3233 u59 59) u64 64),(R (R (R Z7253 u11 11) u28 28) u44 44),Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1855,Z3524,(R Z7743 u28 28)⟩,⟨(R u110 Z682 110),(R u110 Z2167 110),Z4971,(R u110 Z682 110)⟩,⟨Z1053,(R u121 Z2544 121),(R (R Z5866 u56 56) u120 120),Z1053⟩,⟨Z1555,Z2865,(R (R Z6856 u4 4) u68 68),Z1555⟩⟩,⟨⟨(R u71 Z322 71),Z1914,Z3672,(R u71 Z322 71)⟩,⟨(R u71 Z748 71),(R Z2319 u46 46),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),(R u71 Z748 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2623,(R (R Z6737 u4 4) u68 68),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1649,(R u121 Z2962 121),(R (R Z6881 u4 4) u68 68),Z1649⟩⟩,⟨⟨(R u65 Z415 65),(R u7 Z1993 7),Z3760,(R u65 Z415 65)⟩,⟨(R u1 Z823 1),(R u126 (R u110 Z2394 110) 126),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),(R u20 Z2670 20),(R (R Z6764 u4 4) u68 68),(R u71 Z1174 71)⟩,⟨Z1712,Z3117,(R Z7103 u44 44),Z1712⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z2061,Z3866,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5705 u56 56) u120 120),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2761,(R (R Z6816 u4 4) u68 68),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z3259 u125 125) u128 128),(R Z7303 u44 44),(R (R Z1813 u67 67) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1866 u68 68),Z3575,(R Z7761 u28 28)⟩,⟨(R Z699 u94 94),(R (R (R u43 (R Z2212 u11 11) 43) u44 44) u59 59),Z5035,(R Z699 u94 94)⟩,⟨(R Z1075 u69 69),Z2581,Z6683,(R Z1075 u69 69)⟩,⟨Z1582,(R Z2872 u120 120),(R (R Z6860 u4 4) u68 68),Z1582⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1927,Z3710,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u12 Z770 12),Z2334,(R (R Z5376 u26 26) u90 90),(R u12 Z770 12)⟩,⟨(R u7 Z1139 7),Z2643,(R (R Z6741 u4 4) u68 68),(R u7 Z1139 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R u62 (R u57 Z2970 57) 62),(R Z6897 u44 44),(R (R Z1658 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R u71 Z2010 71),Z3782,(R u65 Z427 65)⟩,⟨(R u65 Z847 65),Z2404,Z5516,(R u65 Z847 65)⟩,⟨(R u20 Z1193 20),(R u20 Z2686 20),(R (R Z6777 u4 4) u68 68),(R u20 Z1193 20)⟩,⟨Z1750,(R u62 (R u57 Z3125 57) 62),(R Z7163 u44 44),Z1750⟩⟩,⟨⟨Z615,(R Z2079 u120 120),Z3876,Z615⟩,⟨(R (R Z966 u67 67) u84 84),(R u110 Z2484 110),(R (R Z5750 u56 56) u120 120),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z2770 u118 118) u125 125),(R (R (R Z6835 u4 4) u44 44) u68 68),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z1818,Z3333,(R Z7590 u28 28),Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1839 u44 44),Z3382,Z7615⟩,⟨(R Z646 u69 69),(R u57 Z2089 57),(R (R Z4944 u26 26) u90 90),(R Z646 u69 69)⟩,⟨(R u20 Z974 20),Z2498,(R (R Z5836 u56 56) u120 120),(R u20 Z974 20)⟩,⟨Z1490,(R u62 Z2792 62),(R (R (R Z6842 u4 4) u28 28) u68 68),Z1490⟩⟩,⟨⟨Z289,Z1871,Z3613,Z7825⟩,⟨(R u71 Z733 71),(R (R Z2290 u76 76) u107 107),(R (R Z5265 u56 56) u120 120),(R u71 Z733 71)⟩,⟨Z1088,Z2602,(R (R Z6719 u4 4) u68 68),Z1088⟩,⟨(R Z1600 u91 91),(R u57 Z2943 57),(R (R Z6869 u4 4) u68 68),(R Z1600 u91 91)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1950 u46 46),Z3735,(R u7 Z344 7)⟩,⟨Z794,(R u126 (R u110 Z2382 110) 126),(R (R Z5390 u26 26) u90 90),Z794⟩,⟨(R u71 Z1161 71),Z2648,(R (R (R Z6750 u4 4) u11 11) u68 68),(R u71 Z1161 71)⟩,⟨(R u65 Z1694 65),Z3071,(R Z6996 u28 28),(R u65 Z1694 65)⟩⟩,⟨⟨(R u12 Z453 12),(R u71 Z2019 71),Z3858,(R u12 Z453 12)⟩,⟨(R u65 Z856 65),Z2441,Z5580,(R u65 Z856 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z2714 u84 84) u120 120),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1759,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7207 u11 11),Z1759⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1849,Z3441,Z7631⟩,⟨Z654,(R (R Z2159 u44 44) u46 46),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),Z654⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R u121 Z2538 121),(R (R Z5854 u56 56) u120 120),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z2851,(R (R (R Z6846 u4 4) u28 28) u68 68),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1905,Z3656,Z7848⟩,⟨(R u71 Z742 71),Z2310,(R (R Z5332 u26 26) u90 90),(R u71 Z742 71)⟩,⟨Z1114,(R (R Z2611 u118 118) u122 122),(R (R Z6732 u4 4) u68 68),Z1114⟩,⟨Z1637,(R u121 Z2956 121),(R (R Z6876 u4 4) u68 68),Z1637⟩⟩,⟨⟨(R u71 Z369 71),(R u7 Z1981 7),Z3756,(R u71 Z369 71)⟩,⟨(R Z806 u76 76),(R u126 (R u110 Z2390 110) 126),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R Z806 u76 76)⟩,⟨(R u71 Z1169 71),Z2663,(R (R (R Z6759 u4 4) u11 11) u68 68),(R u71 Z1169 71)⟩,⟨(R u65 Z1701 65),Z3105,(R Z7064 u44 44),(R u65 Z1701 65)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z2030,Z3862,(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z909,(R Z2452 u107 107),Z5686,Z909⟩,⟨(R u121 Z1280 121),Z2722,(R (R Z6807 u4 4) u68 68),(R u121 Z1280 121)⟩,⟨Z1764,Z3255,(R Z7262 u11 11),Z1764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1856,Z3530,(R Z7752 u28 28)⟩,⟨(R u110 Z687 110),(R u110 Z2173 110),(R (R Z4988 u56 56) u120 120),(R u110 Z687 110)⟩,⟨Z1058,(R u121 Z2550 121),(R (R Z5955 u4 4) u68 68),Z1058⟩,⟨(R u27 Z1560 27),Z2866,(R (R Z6857 u4 4) u68 68),(R u27 Z1560 27)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1919 u69 69),Z3689,(R u71 Z330 71)⟩,⟨(R u71 Z749 71),(R Z2320 u46 46),(R (R Z5367 u26 26) u90 90),(R u71 Z749 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2632,(R (R (R Z6738 u4 4) u28 28) u68 68),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z1654 u94 94) u128 128),(R u121 Z2963 121),Z6893,(R (R Z1654 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R u7 Z1995 7),Z3762,(R u65 Z421 65)⟩,⟨(R u65 Z840 65),Z2401,(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),(R u20 Z2675 20),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u71 Z1175 71)⟩,⟨Z1723,(R (R Z3118 u122 122) u128 128),Z7146,Z1723⟩⟩,⟨⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),Z2074,Z3868,(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5735 u56 56) u120 120),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z2766 u118 118) u125 125),(R (R Z6818 u4 4) u68 68),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z3260 u125 125) u128 128),(R Z7451 u28 28),(R (R Z1815 u67 67) u107 107)⟩⟩⟩,⟨⟨⟨Z267,(R Z1867 u68 68),Z3591,(R Z7766 u28 28)⟩,⟨(R u7 Z714 7),Z2280,Z5041,(R u7 Z714 7)⟩,⟨Z1076,Z2582,(R (R Z6713 u4 4) u68 68),Z1076⟩,⟨Z1583,(R Z2873 u120 120),(R (R Z6861 u4 4) u68 68),Z1583⟩⟩,⟨⟨Z334,Z1928,Z3713,Z334⟩,⟨(R u12 Z771 12),Z2336,(R (R Z5377 u26 26) u90 90),(R u12 Z771 12)⟩,⟨(R u7 Z1141 7),Z2644,(R (R Z6743 u4 4) u68 68),(R u7 Z1141 7)⟩,⟨(R u1 Z1666 1),(R u62 (R u57 Z2971 57) 62),(R Z6928 u44 44),(R u1 Z1666 1)⟩⟩,⟨⟨(R u65 Z428 65),(R u71 Z2012 71),Z3820,(R u65 Z428 65)⟩,⟨(R u65 Z849 65),(R u43 Z2407 43),Z5534,(R u65 Z849 65)⟩,⟨Z1210,Z2694,(R (R (R Z6783 u4 4) u28 28) u68 68),Z1210⟩,⟨Z1752,(R u62 (R u57 Z3129 57) 62),(R Z7167 u44 44),Z1752⟩⟩,⟨⟨(R Z621 u5 5),(R Z2080 u120 120),Z3877,(R Z621 u5 5)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2487,(R (R Z5771 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u62 Z2777 62),(R (R Z6837 u4 4) u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z1819,Z3337,(R Z7592 u28 28),Z1819⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1845,Z3388,Z7625⟩,⟨(R Z647 u69 69),(R u57 (R u43 Z2095 43) 57),(R (R Z4945 u26 26) u90 90),(R Z647 u69 69)⟩,⟨(R u20 Z977 20),(R Z2505 u128 128),(R (R Z5844 u56 56) u120 120),(R u20 Z977 20)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2825,(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨Z292,Z1879,Z3616,Z7826⟩,⟨(R u71 Z736 71),(R (R Z2291 u76 76) u107 107),(R (R Z5300 u56 56) u120 120),(R u71 Z736 71)⟩,⟨(R Z1101 u30 30),(R (R Z2607 u118 118) u122 122),(R (R Z6720 u4 4) u68 68),(R Z1101 u30 30)⟩,⟨(R Z1604 u91 91),(R u57 Z2945 57),(R (R Z6872 u4 4) u68 68),(R Z1604 u91 91)⟩⟩,⟨⟨(R u71 Z362 71),Z1957,Z3737,(R u71 Z362 71)⟩,⟨Z798,(R u126 (R u110 Z2384 110) 126),(R (R Z5392 u26 26) u90 90),Z798⟩,⟨(R u71 Z1163 71),Z2649,(R (R (R Z6751 u4 4) u11 11) u68 68),(R u71 Z1163 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z3092 u44 44) u59 59) u64 64),(R Z6999 u28 28),(R u65 Z1695 65)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u71 Z2021 71),Z3859,(R (R Z487 u76 76) u90 90)⟩,⟨Z864,(R Z2448 u107 107),(R (R Z5629 u56 56) u120 120),Z864⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z2715 u84 84) u120 120),(R (R Z6798 u4 4) u68 68),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1760,Z3211,(R Z7222 u11 11),Z1760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1850,Z3509,(R Z7647 u28 28)⟩,⟨Z657,(R u110 Z2163 110),(R (R Z4950 u26 26) u90 90),Z657⟩,⟨Z1023,(R u121 Z2541 121),(R (R Z5857 u56 56) u120 120),Z1023⟩,⟨Z1553,Z2862,(R (R (R Z6847 u4 4) u28 28) u68 68),Z1553⟩⟩,⟨⟨(R u71 Z320 71),Z1909,Z3668,Z7852⟩,⟨(R u71 Z745 71),(R Z2316 u46 46),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R u71 Z745 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2619,(R (R Z6733 u4 4) u68 68),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1638,(R u121 Z2957 121),(R (R (R Z6878 u4 4) u44 44) u68 68),Z1638⟩⟩,⟨⟨(R u71 Z370 71),(R u7 Z1987 7),Z3758,(R u71 Z370 71)⟩,⟨(R Z807 u76 76),(R u126 (R u110 Z2391 110) 126),(R (R Z5402 u26 26) u90 90),(R Z807 u76 76)⟩,⟨(R u71 Z1171 71),Z2665,(R (R (R (R Z6760 u4 4) u11 11) u44 44) u68 68),(R u71 Z1171 71)⟩,⟨(R u65 Z1703 65),Z3106,(R Z7078 u44 44),(R u65 Z1703 65)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z2041,Z3863,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2453 u107 107),(R (R Z5690 u56 56) u120 120),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2725,(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z1282 u90 90) u91 91)⟩,⟨Z1765,Z3257,(R Z7285 u11 11),Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1858,Z3531,(R Z7753 u28 28)⟩,⟨(R u110 Z691 110),Z2177,Z5013,(R u110 Z691 110)⟩,⟨Z1067,Z2556,(R Z6495 u28 28),Z1067⟩,⟨(R u27 Z1566 27),Z2868,(R (R Z6858 u4 4) u68 68),(R u27 Z1566 27)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1920 u69 69),Z3707,(R u71 Z331 71)⟩,⟨(R u71 Z751 71),(R u110 Z2323 110),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),(R u71 Z751 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2640,(R (R Z6739 u4 4) u68 68),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R u121 Z2964 121) u122 122) u125 125),Z6895,(R (R Z1655 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R u7 Z1997 7),Z3763,(R u65 Z422 65)⟩,⟨(R u65 Z843 65),(R u43 Z2402 43),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R u65 Z843 65)⟩,⟨Z1182,(R u20 Z2681 20),(R (R Z6771 u4 4) u68 68),Z1182⟩,⟨Z1729,(R (R Z3119 u122 122) u128 128),Z7147,Z1729⟩⟩,⟨⟨Z599,(R Z2077 u120 120),Z3874,Z599⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5740 u56 56) u120 120),(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z2767 u118 118) u125 125),(R (R (R Z6819 u4 4) u28 28) u68 68),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z3261 u125 125) u128 128),(R Z7529 u28 28),(R (R Z1816 u67 67) u107 107)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z1868 u68 68),Z3593,(R Z7768 u28 28)⟩,⟨(R u7 Z719 7),Z2282,(R (R Z5194 u26 26) u90 90),(R u7 Z719 7)⟩,⟨Z1077,Z2589,(R (R Z6715 u4 4) u68 68),Z1077⟩,⟨Z1588,(R Z2874 u120 120),(R (R Z6864 u4 4) u68 68),Z1588⟩⟩,⟨⟨(R u7 Z336 7),Z1931,Z3715,(R u7 Z336 7)⟩,⟨(R u12 Z777 12),(R Z2347 u125 125),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R u12 Z777 12)⟩,⟨(R u7 Z1146 7),Z2645,(R (R Z6745 u4 4) u68 68),(R u7 Z1146 7)⟩,⟨(R u1 Z1672 1),(R u121 Z3045 121),(R Z6942 u44 44),(R u1 Z1672 1)⟩⟩,⟨⟨(R u65 Z430 65),(R u71 Z2013 71),Z3824,(R u65 Z430 65)⟩,⟨(R u65 Z851 65),(R u43 Z2413 43),Z5543,(R u65 Z851 65)⟩,⟨Z1222,Z2695,(R (R Z6793 u4 4) u68 68),Z1222⟩,⟨Z1753,(R u62 (R u57 Z3130 57) 62),(R Z7179 u11 11),Z1753⟩⟩,⟨⟨Z628,(R Z2081 u120 120),Z3880,Z628⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2489,Z5818,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1469 u30 30),(R u62 Z2780 62),(R (R (R Z6839 u4 4) u28 28) u68 68),(R Z1469 u30 30)⟩,⟨Z1821,Z3372,(R Z7595 u28 28),Z1821⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11681 ok11681)
