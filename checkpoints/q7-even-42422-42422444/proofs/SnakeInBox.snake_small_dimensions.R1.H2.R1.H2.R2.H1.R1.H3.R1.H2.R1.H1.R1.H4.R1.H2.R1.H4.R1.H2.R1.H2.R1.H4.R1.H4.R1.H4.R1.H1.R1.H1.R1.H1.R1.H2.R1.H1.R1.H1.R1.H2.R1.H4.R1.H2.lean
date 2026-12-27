import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s24664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981870486713958428) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (lf 6375989319) (lf 3318163)) (node (node (lf 13758734477) (lf 954868679756480552) (lf 13758734477) (lf 13758734477)) (node (lf 12953460909) (lf 5682227753418909384712) (lf 12953460909) (lf 12953460909)) (lf 104576584825608357357961290) (lf 3326257)) (node (node (lf 10256632915856606773254) (lf 8486511174787770613804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691421857) (lf 6125039685380314759180) (lf 106115691421857) (lf 106115691421857)) (lf 15638225061) (lf 3359079)) (node (node (lf 4228112407) (lf 981901273039798326) (lf 4228112407) (lf 4228112407)) (node (lf 4899528713) (lf 828755800930730020) (lf 4899528713) (lf 4899528713)) (lf 1957999) (lf 8264916047727113371672))) (node (node (node (lf 1597587) (lf 7527136358968959959068) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 9150539935839179931724) (lf 102815948431523) (lf 102815948431523)) (lf 6107603027) (lf 3162383)) (node (node (lf 1450121) (lf 1053958868151468072) (lf 1450121) (lf 1450121)) (node (lf 65425170161703) (lf 7674512142180183867400) (lf 65425170161703) (lf 65425170161703)) (lf 6510321749) (lf 3277119)) (node (node (lf 101715094462613) (lf 1008908577555300404) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033730115) (lf 6051225691885624573972) (lf 5033730115) (lf 5033730115)) (lf 108203214782563847118569510) (lf 3449251)) (node (node (lf 12953329821) (lf 16643981366) (lf 12953329821) (lf 12953329821)) (node (lf 114912455614601) (lf 7674737338654227218470) (lf 114912455614601) (lf 114912455614601)) (lf 811091) (lf 7379535382582227583000))) (node (node (node (lf 10000375941) (lf 8043735265026314502172) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 8634085149367948017748) (lf 59926672416781) (lf 59926672416781)) (lf 5704818709) (lf 3244315)) (node (node (lf 14161207443) (lf 11543150636) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 6494019600652427411464) (lf 105015911276715) (lf 105015911276715)) (lf 1843423) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 1117004865827602484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128261) (lf 7674593213570546450452) (lf 46734412128261) (lf 46734412128261)) (lf 66527500509225) (lf 954857684640038923)) (node (node (lf 11476983971) (lf 9150593969139103825978) (lf 11476983971) (lf 11476983971)) (lf 129207314768067) (lf 17181909176) (lf 9150503878454858579992))) (node (node (node (lf 9740205152083657170950) (lf 1053936877918584872) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (lf 6510256201) (lf 3260711)) (node (node (lf 86321931657349) (lf 8265042159511796252716) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738356244535) (lf 7231790286609372577804) (lf 35738356244535) (lf 35738356244535)) (lf 1859683) (lf 3490133)) (node (node (lf 10478164980977407000588) (lf 12482723894) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027628456416746422278) (lf 6051252716781923729434) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 129207851638955) (lf 6346382606463792283672)) (node (node (lf 30239724216359) (lf 8634058116775067467840) (lf 30239724216359) (lf 30239724216359)) (lf 100344827939109294114947084) (lf 16040845503) (lf 1008892084880736284)))) (node (node (node (node (lf 548869) (lf 900805692213346332) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 9150566955237920948296) (lf 57727649128485) (lf 57727649128485)) (lf 53331750395977) (lf 3383707)) (node (node (lf 918828892453707908) (lf 918844280247222312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959857203) (lf 6493884492663606050824) (lf 3959857203) (lf 3959857203)) (lf 122610245066955) (lf 3473717)) (node (node (lf 18143619768341) (lf 128654404042796) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197744801) (lf 7305631306099873546252) (lf 141300197744801) (lf 141300197744801)) (lf 15906414757) (lf 3162479)) (node (node (lf 35736342749213) (lf 14227767350) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120437257) (lf 828755801064947750) (lf 44535120437257) (lf 44535120437257)) (lf 1648378493358686254) (lf 918817891967991832))) (node (node (node (lf 872488965) (lf 8633941003393546321948) (lf 872488965) (lf 872488965)) (node (lf 102266125508770) (lf 8486511192379956658252) (lf 102266125508770) (lf 102266125508770)) (lf 1745107) (lf 3293455)) (node (node (lf 1712305) (lf 1053962166686400552) (lf 1712305) (lf 1712305)) (node (lf 136902151184537) (lf 7010438362724686807048) (lf 136902151184537) (lf 136902151184537)) (lf 6241820701) (lf 3408193)) (node (node (lf 101715094446217) (lf 918839882200645684) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161584323) (lf 7305604288900155785236) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 3375485)) (node (node (lf 15100813465) (lf 9150485882748046737466) (lf 15100813465) (lf 15100813465)) (node (lf 128106595131529) (lf 1044936280431722544) (lf 128106595131529) (lf 128106595131529)) (lf 1859763) (lf 8264979098121896673304))) (node (node (node (lf 13221666949) (lf 9150539909450900865052) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 128657088397396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14295908500) (lf 3391773)) (node (node (lf 1220629) (lf 954857684640120876) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 936849886690279432) (lf 855787295844221098) (lf 855787295844221098)) (lf 6510338081) (lf 3244363)) (node (node (lf 120409073868947) (lf 14227767348) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289283) (lf 7674737328758622568468) (lf 117111747289283) (lf 117111747289283)) (lf 136355080093896) (lf 900825483422728199)) (node (node (lf 15235113123) (lf 109964048269376) (lf 15235113123) (lf 15235113123)) (lf 128657491845314) (lf 1007707) (lf 119856968712216))) (node (node (node (lf 221195) (lf 426024) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (lf 5704851481) (lf 3162411)) (node (node (lf 702645114753925252) (lf 8265060173910305767468) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638576148527) (lf 8191020978444014092300) (lf 34638576148527) (lf 34638576148527)) (lf 7181459523) (lf 3359067)) (node (node (lf 720662262378037388) (lf 1008911876090232886) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 7305631313796454940698) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1062978719843958954) (lf 7379400274593406222360)) (node (node (lf 88858040197222780681601030) (lf 123158187999296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 112713566560397) (lf 15973728446) (lf 7084324429206577840156)))) (node (node (node (node (lf 286739) (lf 1008892084880850972) (lf 286739) (lf 286739)) (node (lf 10920940888539839889416) (lf 126457259802696) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1513262256791076936) (lf 3260681)) (node (node (lf 647199) (lf 13422362664) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 6051198663690790535176) (lf 12550824083) (lf 12550824083)) (lf 122060489244874) (lf 3408183)) (node (node (lf 2214797335) (lf 109955995058228) (lf 2214797335) (lf 2214797335)) (node (lf 7121298999747529801888) (lf 909828289194442764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 129757540286628) (lf 3482023)) (node (node (lf 53330676293657) (lf 14630469686) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047094345) (lf 891813892429758502) (lf 7047094345) (lf 7047094345)) (lf 958563) (lf 1116976278525083672))) (node (node (node (lf 1409392645) (lf 8043681221830785957916) (lf 1409392645) (lf 1409392645)) (node (lf 128655344099490) (lf 128656551526476) (lf 128655344099490) (lf 128655344099490)) (lf 1794259) (lf 3162391)) (node (node (lf 1812111379) (lf 15033172008) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 828750301493461000) (lf 136352328261784) (lf 136352328261784)) (lf 53332690034719) (lf 3547567)) (node (node (lf 828750302635278484) (lf 1116998268757737524) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235342531) (lf 7231844334202947633172) (lf 15235342531) (lf 15235342531)) (lf 131407143297191) (lf 3473789)) (node (node (lf 1335331) (lf 8265096210403906191418) (lf 1335331) (lf 1335331)) (node (lf 1044949476249747592) (lf 1044943977549987910) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 958549) (lf 9150449835259330035736))) (node (node (node (lf 319495) (lf 8634085118581622439964) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 123159932829786) (lf 95119232770189) (lf 95119232770189)) (lf 14967005335) (lf 3178785)) (node (node (lf 46731190542357) (lf 8633913990591875072044) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559227) (lf 5682263784414951669772) (lf 12953559227) (lf 12953559227)) (lf 12986944728738600452128) (lf 3178833)) (node (node (lf 119859250946194) (lf 1035951066443415604) (lf 119859250946194) (lf 119859250946194)) (node (lf 13758963909) (lf 6493992586751244533782) (lf 13758963909) (lf 13758963909)) (lf 61030076604459) (lf 1008916274136809483)) (node (node (lf 29140078370853) (lf 112163071557696) (lf 29140078370853) (lf 29140078370853)) (lf 44535388921869) (lf 1711434936395595868) (lf 126454038577176))) (node (node (node (lf 42334217805837) (lf 123151745204264) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 747674512212148236) (lf 1450033) (lf 1450033)) (lf 8120967193) (lf 3309867)) (node (node (lf 954848893111279748) (lf 8265096202707324796972) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953575611) (lf 6272568601973985820684) (lf 12953575611) (lf 12953575611)) (lf 1859779) (lf 3162463)) (node (node (lf 846764701413179532) (lf 1008916274136809526) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1646665) (lf 828753601639006240) (lf 1646665) (lf 1646665)) (lf 7315742765) (lf 85772107743256)) (node (node (lf 1368226) (lf 136352327729216) (lf 1368226) (lf 1368226)) (lf 1062963875027648652) (lf 17249018081) (lf 8264916049926136627228)))) (node (node (node (node (lf 1204357) (lf 8264979100320919928860) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 8043735291414593568844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101206733) (lf 3195149)) (node (node (lf 1319053) (lf 1117004865827602472) (lf 1319053) (lf 1319053)) (node (lf 11363716796102272647188) (lf 7010429355525432049672) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6510321755) (lf 3359035)) (node (node (lf 1677893641) (lf 442420) (lf 1677893641) (lf 1677893641)) (node (lf 9445602264933327044768) (lf 6051207677487115059220) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 61029942616103) (lf 3252619)) (node (node (lf 10625756967207516225560) (lf 15435874358) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 114912455614661) (lf 1044936279760633894) (lf 114912455614661) (lf 114912455614661)) (lf 974931) (lf 981868287690719256))) (node (node (node (lf 4630814725) (lf 8265060165114212745244) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416811) (lf 8634058127770183745620) (lf 59926672416811) (lf 59926672416811)) (lf 14698569875) (lf 3293463)) (node (node (lf 12013707411) (lf 1117021358502264872) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 828753600028393480) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1576312652513787934) (lf 3162439)) (node (node (lf 1269787) (lf 13422362676) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 6494001592850987663380) (lf 1613893) (lf 1613893)) (lf 1071983720075411622) (lf 864774695634010119)) (node (node (lf 11208532131) (lf 8634058113476532584506) (lf 11208532131) (lf 11208532131)) (lf 99740291179273090748661770) (lf 7986798647) (lf 9150485864056349065240))) (node (node (node (lf 40134926082057) (lf 128653330300956) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486540) (lf 9150639022727563657306) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14899888278) (lf 3309861)) (node (node (lf 83418980732527781374738436) (lf 8633941012189639344172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559197) (lf 6272559594774731063308) (lf 12953559197) (lf 12953559197)) (lf 123709957996704) (lf 3293521)) (node (node (lf 15944730714125) (lf 15704342580) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 7305703369191469744150) (lf 117111747289221) (lf 117111747289221)) (lf 130307900137643) (lf 1117009263874179079)) (node (node (lf 11611185315) (lf 8634031095177303195712) (lf 11611185315) (lf 11611185315)) (lf 44535388872717) (lf 17181802684) (lf 864776894657396764))) (node (node (node (lf 9887797121271134789642) (lf 1053944574500093992) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 35737416605737) (lf 101166076616740) (lf 35737416605737) (lf 35737416605737)) (lf 51133398212635) (lf 3178801)) (node (node (lf 84022336846697872777953286) (lf 8265123224305089069100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 828747003226963980) (lf 175926223028272) (lf 175926223028272)) (lf 15504007331) (lf 3342687)) (node (node (lf 6375612447) (lf 954875276826345526) (lf 6375612447) (lf 6375612447)) (node (lf 5436416071) (lf 909828290536620064) (lf 5436416071) (lf 5436416071)) (lf 15906726061) (lf 1008889885857480728)) (node (node (lf 15436406946) (lf 112163608428616) (lf 15436406946) (lf 15436406946)) (lf 7449747535) (lf 3227907) (lf 85765531271196))))) (node (node (node (node (node (lf 90117) (lf 1008892084880834588) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 9150539933640156676168) (lf 57727649128487) (lf 57727649128487)) (lf 7449731143) (lf 3350935)) (node (node (lf 112710479093893) (lf 1008911876090232872) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886352044) (lf 5903588682303826657288) (lf 12886352044) (lf 12886352044)) (lf 104576584825608357357961242) (lf 3375413)) (node (node (lf 10268893331) (lf 8634085127377715462188) (lf 10268893331) (lf 10268893331)) (node (lf 106115691389105) (lf 6493974566855176880140) (lf 106115691389105) (lf 106115691389105)) (lf 15235326117) (lf 3457383)) (node (node (lf 6375596055) (lf 1008922871206674486) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 828759099465662500) (lf 57729259986953) (lf 57729259986953)) (lf 1648378493627318318) (lf 94568200896536))) (node (node (node (lf 1597603) (lf 7822284264148849655836) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 8265123241897275113548) (lf 129204227498147) (lf 129204227498147)) (lf 6107586627) (lf 3211535)) (node (node (lf 1712265) (lf 14227767336) (lf 1712265) (lf 1712265)) (node (lf 11437512784544503578662) (lf 5903633718300100444168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510321741) (lf 3309887)) (node (node (lf 101715631349911) (lf 12482723892) (lf 101715631349911) (lf 101715631349911)) (node (lf 5033746499) (lf 6125012668180596998164) (lf 5033746499) (lf 5033746499)) (lf 131407277777123) (lf 3539321)) (node (node (lf 15100813469) (lf 105565599039546) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147913) (lf 828759099868315690) (lf 128106595147913) (lf 128106595147913)) (lf 679987) (lf 7527109335172172431384))) (node (node (node (lf 11074117765) (lf 8265096193911231774748) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 123159530176596) (lf 59926403915789) (lf 59926403915789)) (lf 102762974726246480931749908) (lf 3277083)) (node (node (lf 12013756563) (lf 1116987273641361452) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 828759097586614280) (lf 105015911276699) (lf 105015911276699)) (lf 1827035) (lf 3342663)) (node (node (lf 102814874558611) (lf 981901273039798324) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926090784102505085681668) (lf 7305793440084505690132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16712016103) (lf 425991)) (node (node (lf 12013854883) (lf 128655343566906) (lf 12013854883) (lf 12013854883)) (lf 119860459299010) (lf 16712007864) (lf 8265096191712208519192))) (node (node (node (lf 13490135177) (lf 11543085096) (lf 13490135177) (lf 13490135177)) (node (lf 4228259887) (lf 9150639026026098540640) (lf 4228259887) (lf 4228259887)) (lf 8120967253) (lf 3309863)) (node (node (lf 117108525703317) (lf 8633977040986658373676) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738356244527) (lf 7305577262904345001996) (lf 35738356244527) (lf 35738356244527)) (lf 7181492323) (lf 3539285)) (node (node (lf 10478164982626875768844) (lf 1116994970222805046) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98531217785703672605851654) (lf 6125039693076896153626) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071986469458690250) (lf 702645108243398680)) (node (node (lf 56628003282983) (lf 119859653066816) (lf 56628003282983) (lf 56628003282983)) (lf 100344827939107644646129676) (lf 17181819102) (lf 1053928081825529884)))) (node (node (node (node (lf 155659) (lf 918820090991263772) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 8634085142770878251080) (lf 57727112224777) (lf 57727112224777)) (lf 12396644407632502292552) (lf 3178761)) (node (node (lf 647179) (lf 954873077803057192) (lf 647179) (lf 647179)) (node (lf 3557187603) (lf 5534689829625983565832) (lf 3557187603) (lf 3557187603)) (lf 122610245066907) (lf 3506485)) (node (node (lf 13745439023113) (lf 9150638997438796218412) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557171377) (lf 828753600296828940) (lf 106115557171377) (lf 106115557171377)) (lf 129757943185604) (lf 3285391)) (node (node (lf 35736342732825) (lf 1117009263874179126) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047028805) (lf 828759099599880230) (lf 7047028805) (lf 7047028805)) (lf 13503516619794991923246) (lf 954846689523826712))) (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (node (lf 128654404575394) (lf 8634085144969901506636) (lf 128654404575394) (lf 128654404575394)) (lf 14698586323) (lf 3326223)) (node (node (lf 936845490254872712) (lf 14630469672) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12886417560) (lf 5903651732698609958920) (lf 12886417560) (lf 12886417560)) (lf 6241755165) (lf 3440961)) (node (node (lf 101715631349897) (lf 954868679756480564) (lf 101715631349897) (lf 101715631349897)) (node (lf 15235326147) (lf 6051252713483388846100) (lf 15235326147) (lf 15235326147)) (lf 128108608413863) (lf 3391869)) (node (node (lf 123708011454617) (lf 7822338323837052616762) (lf 123708011454617) (lf 123708011454617)) (node (lf 1044949476249747652) (lf 7305793455477668479024) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1728691) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 8265123215508996046876) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 9150639019429028773972) (lf 97318390292645) (lf 97318390292645)) (lf 117112082825364) (lf 3440925)) (node (node (lf 29139004465171) (lf 1008900880973873196) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295844221082) (lf 999900281473581064) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332689952801) (lf 3391821)) (node (node (lf 102265051635858) (lf 1117009263874179124) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758931139) (lf 7674755343157132083220) (lf 13758931139) (lf 13758931139)) (lf 1925227) (lf 1008911876090232839)) (node (node (lf 8338730055520019054755) (lf 7822338327135587500096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1679437) (lf 1007675) (lf 9150566928849641881624))) (node (node (node (lf 352267) (lf 136347495333928) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 101164197568520) (lf 7449468971) (lf 7449468971)) (lf 8120868889) (lf 3195179)) (node (node (lf 954848893111279762) (lf 112161729380396) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 34638576148511) (lf 8559955859918876213260) (lf 34638576148511) (lf 34638576148511)) (lf 7181459491) (lf 3440987)) (node (node (lf 846764701413228692) (lf 918844280247222326) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15503794375) (lf 828753601236353050) (lf 15503794375) (lf 15503794375)) (lf 1071985919098699946) (lf 7822122132363240767512)) (node (node (lf 88859811084653856798556166) (lf 9150593972437638709312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 936861435992506508) (lf 2105593) (lf 7379472334386467536924)))) (node (node (node (node (lf 548883) (lf 10469425180) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 128656283091016) (lf 1400875) (lf 1400875)) (lf 1513262256791060552) (lf 3293449)) (node (node (lf 647215) (lf 1117002666804314152) (lf 647215) (lf 647215)) (node (lf 102266595197074) (lf 6124985639985762959368) (lf 102266595197074) (lf 102266595197074)) (lf 122060489244826) (lf 3424567)) (node (node (lf 1677910025) (lf 112155286749236) (lf 1677910025) (lf 1677910025)) (node (lf 9445602264933595545776) (lf 936849886958714892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 129757942939812) (lf 3359091)) (node (node (lf 10625612834976808796184) (lf 1035951066443415606) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 5436416009) (lf 909828290939273254) (lf 5436416009) (lf 5436416009)) (lf 958547) (lf 900803493190090776))) (node (node (node (lf 2483134469) (lf 8265042150715703230492) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 9150639015030982262860) (lf 1417261) (lf 1417261)) (lf 1728707) (lf 3211543)) (node (node (lf 1812127763) (lf 1117015860944044072) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 6272631650169745866760) (lf 1531963) (lf 1531963)) (lf 12913153249393756454942) (lf 3195205)) (node (node (lf 828746454143238280) (lf 918844280247222324) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161633475) (lf 7305631310497920057364) (lf 14161633475) (lf 14161633475)) (lf 1071984270166999238) (lf 3506557)) (node (node (lf 2617548835) (lf 8634031091878768312378) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 936859785516154954) (lf 1663051) (lf 1663051)) (lf 958517) (lf 7822320290746845429784))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 9150593986731289870426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14161600663) (lf 3244321)) (node (node (lf 46732801155093) (lf 9150422824656682041388) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 5903624713299868942348) (lf 12685107373) (lf 12685107373)) (lf 123710025113761) (lf 3211601)) (node (node (lf 1286173) (lf 15033172020) (lf 1286173) (lf 1286173)) (node (lf 14295834821) (lf 828753600967917590) (lf 14295834821) (lf 14295834821)) (lf 109412288176133265261609034) (lf 13422362631)) (node (node (lf 29139809902597) (lf 9150503900445091135552) (lf 29139809902597) (lf 29139809902597)) (lf 59928551710789) (lf 2105581) (lf 128653061865496))) (node (node (node (lf 9887652997285959254020) (lf 126450682740776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189365801) (lf 792710508485935116) (lf 26941189365801) (lf 26941189365801)) (lf 8120770585) (lf 3326251)) (node (node (lf 1237015) (lf 8634031084182186917932) (lf 1237015) (lf 1237015)) (node (lf 12886466746) (lf 6493929530858903093260) (lf 12886466746) (lf 12886466746)) (lf 1859747) (lf 3244383)) (node (node (lf 2214846491) (lf 1053952271081603126) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 7231916398394055458848) (lf 44535120453701) (lf 44535120453701)) (lf 7315497005) (lf 9150287705672744402968)) (node (node (lf 15436406946) (lf 8043699260418551283784) (lf 15436406946) (lf 15436406946)) (lf 5436465227) (lf 17249018049) (lf 8633850931400998748188)))) (node (node (node (node (lf 1335429) (lf 8633913981795782049820) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 8265096220299510841420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15101206729) (lf 3244301)) (node (node (lf 1450125) (lf 981901273039798312) (lf 1450125) (lf 1450125)) (node (lf 1387172460461588500) (lf 7231790284410349322248) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 6241869909) (lf 3391803)) (node (node (lf 2214797321) (lf 136347495350324) (lf 2214797321) (lf 2214797321)) (node (lf 9445602263833815416992) (lf 6493929535256949604372) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 57731273252903) (lf 3375481)) (node (node (lf 10805813401) (lf 1117019159478976566) (lf 10805813401) (lf 10805813401)) (node (lf 128106595147973) (lf 1071957877524906022) (lf 128106595147973) (lf 128106595147973)) (lf 974899) (lf 1008889885857595416))) (node (node (node (lf 10000343173) (lf 8633995046589074866204) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 119860995244116) (lf 24741897609229) (lf 24741897609229)) (lf 1744981) (lf 3326231)) (node (node (lf 14161191059) (lf 16643981352) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 7231871349203642138632) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1576312102422429726) (lf 3211591)) (node (node (lf 50031738724379) (lf 1117002666804314164) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336097181763) (lf 828753600833699860) (lf 42336097181763) (lf 42336097181763)) (lf 1908841) (lf 1008889885857349639)) (node (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (lf 120410282221763) (lf 2039929) (lf 7822338305145354944536))) (node (node (node (lf 9740061028098481635332) (lf 9150638988642703196188) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709974640019669132) (lf 136354072559706) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14094483606) (lf 3162407)) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992669) (lf 6493920523659648335884) (lf 12684992669) (lf 12684992669)) (lf 140752589668512) (lf 3342673)) (node (node (lf 18143888187405) (lf 16643981364) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931077) (lf 7674638250666331865110) (lf 13758931077) (lf 13758931077)) (lf 131407411962059) (lf 1117009263874179083)) (node (node (lf 11611185285) (lf 116561118134336) (lf 11611185285) (lf 11611185285)) (lf 59928820162573) (lf 17248936159) (lf 918820090991149084))) (node (node (node (lf 10537246853) (lf 12482723880) (lf 10537246853) (lf 10537246853)) (node (lf 11215908654132681343016) (lf 101166210834470) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 52232909905947) (lf 3244337)) (node (node (lf 10256524826167014998022) (lf 8634058105779951190060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028256) (lf 7231817308207136849932) (lf 175926223028256) (lf 175926223028256)) (lf 15772442819) (lf 3490145)) (node (node (lf 2080595991) (lf 1008918473160097846) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 936849888300892192) (lf 57729796874311) (lf 57729796874311)) (lf 1941709) (lf 10200875032)) (node (node (lf 26940786663461) (lf 9150503904843137646664) (lf 26940786663461) (lf 26940786663461)) (lf 5302214727) (lf 3252619) (lf 864776894657495068))))) (node (node (node (node (node (lf 155653) (lf 10469408796) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 8265123239698251857992) (lf 57727112241161) (lf 57727112241161)) (lf 7449862223) (lf 3449251)) (node (node (lf 112711552835717) (lf 1053947873035026472) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 6051162634893771505672) (lf 1466419) (lf 1466419)) (lf 104576584825608357357895706) (lf 3391797)) (node (node (lf 10201784466) (lf 123156845821996) (lf 10201784466) (lf 10201784466)) (node (lf 106115691389089) (lf 828750301761896460) (lf 106115691389089) (lf 106115691389089)) (lf 15906709701) (lf 3359083)) (node (node (lf 6375858207) (lf 1035944469373550646) (lf 6375858207) (lf 6375858207)) (node (lf 5436416069) (lf 1044936279626416164) (lf 5436416069) (lf 5436416069)) (lf 13503516619794991923246) (lf 9150359763266782461976))) (node (node (node (lf 106663500726404) (lf 8043645193033766928412) (lf 106663500726404) (lf 106663500726404)) (node (lf 129205167038635) (lf 119860458373196) (lf 129205167038635) (lf 129205167038635)) (lf 6107586579) (lf 3244303)) (node (node (lf 1450145) (lf 1117009263874179112) (lf 1450145) (lf 1450145)) (node (lf 11437512784544503578646) (lf 6493929528659879837704) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510321693) (lf 3350935)) (node (node (lf 101715094462601) (lf 1116994970222805044) (lf 101715094462601) (lf 101715094462601)) (node (lf 13356277955) (lf 828747003763834900) (lf 13356277955) (lf 13356277955)) (lf 128108608643271) (lf 3187075)) (node (node (lf 123708011454621) (lf 8265042167208377647162) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107132035269) (lf 909828291610361904) (lf 128107132035269) (lf 128107132035269)) (lf 111830139851395718072385586) (lf 7822257240352062128152))) (node (node (node (lf 13221601413) (lf 8634031075386093895708) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 9150593983432754987092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 117112149942421) (lf 3326235)) (node (node (lf 14161240211) (lf 900814488306368556) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 891813890416492552) (lf 105015911211163) (lf 105015911211163)) (lf 1843297) (lf 3162443)) (node (node (lf 120407060603027) (lf 1008922871206674484) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953832472922519257092) (lf 7453367392674450538516) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15638257865) (lf 136347495350279)) (node (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (lf 128656552321218) (lf 140754200363192) (lf 116558433779736))) (node (node (node (lf 109961364447364) (lf 1116987273641295912) (lf 109961364447364) (lf 109961364447364)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 6510256153) (lf 3326247)) (node (node (lf 117108257235077) (lf 109962706092076) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244511) (lf 7453151215494289850380) (lf 35738356244511) (lf 35738356244511)) (lf 6913024067) (lf 3227993)) (node (node (lf 88521223397525) (lf 900825483422728246) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736542807803314182) (lf 828750302701420570) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1071986469458690218) (lf 702645108377616408)) (node (node (lf 56628540153895) (lf 9150566950839874437184) (lf 56628540153895) (lf 56628540153895)) (lf 100344827939109294114897932) (lf 17181819070) (lf 10469310492)))) (node (node (node (node (lf 286731) (lf 954848888547098652) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 123158724870216) (lf 57727649128457) (lf 57727649128457)) (lf 1513254010252525640) (lf 3211529)) (node (node (lf 647175) (lf 1008916274136809512) (lf 647175) (lf 647175)) (node (lf 3959873587) (lf 5682263782215928414216) (lf 3959873587) (lf 3959873587)) (lf 122610245001371) (lf 3522869)) (node (node (lf 1677910037) (lf 136350985551916) (lf 1677910037) (lf 1677910037)) (node (lf 106115288670369) (lf 828755799320117260) (lf 106115288670369) (lf 106115288670369)) (lf 129757943185572) (lf 3309935)) (node (node (lf 53328528777241) (lf 1008926169741606966) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899512329) (lf 855785095410728998) (lf 4899512329) (lf 4899512329)) (lf 16040943847) (lf 1008889885857579032))) (node (node (node (lf 2483101701) (lf 9150449837458353291292) (lf 2483101701) (lf 2483101701)) (node (lf 128655344107691) (lf 123158993305676) (lf 128655344107691) (lf 128655344107691)) (lf 14295916739) (lf 3227925)) (node (node (lf 1204243) (lf 1117012562409111592) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 828747002958528520) (lf 16644571321) (lf 16644571321)) (lf 1826911) (lf 3506497)) (node (node (lf 6789122479188201341064) (lf 1008911876090232884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624729795) (lf 6125039689778361270292) (lf 13624729795) (lf 13624729795)) (lf 131407143526599) (lf 3416479)) (node (node (lf 15101075617) (lf 8265060181606887161914) (lf 15101075617) (lf 15101075617)) (node (lf 936859236700815496) (lf 909834889216999492) (lf 936859236700815496) (lf 936859236700815496)) (lf 15168323762) (lf 9150422813661565763608))) (node (node (node (lf 73735) (lf 119857237147676) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 136353669906516) (lf 97318390292621) (lf 97318390292621)) (lf 14295793812) (lf 3490077)) (node (node (lf 46732801122323) (lf 11543167020) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844155546) (lf 1044936277747367944) (lf 855787295844155546) (lf 855787295844155546)) (lf 6510321745) (lf 3457357)) (node (node (lf 119857237680274) (lf 1008926169741606964) (lf 119857237680274) (lf 119857237680274)) (node (lf 14295802051) (lf 828750302432985110) (lf 14295802051) (lf 14295802051)) (lf 59930565173291) (lf 918844280247222279)) (node (node (lf 1351717) (lf 8265060184905422045248) (lf 1351717) (lf 1351717)) (lf 44535388921925) (lf 1007725) (lf 123155503644696))) (node (node (node (lf 614411) (lf 102258474139688) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 666609718516678668) (lf 4228243495) (lf 4228243495)) (lf 8120967241) (lf 3244331)) (node (node (lf 954846693886673028) (lf 9150503889449974857772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732417495893935505438) (lf 8781316788803793485836) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1892579) (lf 3473755)) (node (node (lf 846764701413228684) (lf 954873077803057206) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15503777987) (lf 936849887898239002) (lf 15503777987) (lf 15503777987)) (lf 1941613) (lf 8264843990133075312664)) (node (node (lf 88859811120685952419553286) (lf 128655746220096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1062963875027697804) (lf 2105569) (lf 7822194192156302082076)))) (node (node (node (node (lf 548899) (lf 7379535384781250838556) (lf 548899) (lf 548899)) (node (lf 58826892337187) (lf 9150639012831959007304) (lf 58826892337187) (lf 58826892337187)) (lf 123709085556937) (lf 3326217)) (node (node (lf 9961593105864873558022) (lf 954875276826345512) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1387172460461703204) (lf 6493920521460625080328) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 122060489179290) (lf 3473719)) (node (node (lf 18143619751945) (lf 123151745204276) (lf 18143619751945) (lf 18143619751945)) (node (lf 9445602264933595545760) (lf 5682272796012252938260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1892455) (lf 3391859)) (node (node (lf 10625756950164884652056) (lf 15033172022) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 57729796874249) (lf 936849888703545382) (lf 57729796874249) (lf 57729796874249)) (lf 1007735) (lf 918817891968008216))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 136353133035596) (lf 26941055131685) (lf 26941055131685)) (lf 1728659) (lf 3227927)) (node (node (lf 10134659219) (lf 15435874344) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 6493992579054663139336) (lf 34638576050203) (lf 34638576050203)) (lf 1576312652513886238) (lf 3227973)) (node (node (lf 828750302635278472) (lf 954873077803057204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235375299) (lf 6125057704176870785044) (lf 15235375299) (lf 15235375299)) (lf 1071984270166999206) (lf 3539325)) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1044949475108126800) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495) (lf 8265042148516679974936))) (node (node (node (lf 1122313) (lf 9150593952646429409308) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 126458467762266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14966907031) (lf 3277089)) (node (node (lf 46732801187861) (lf 7822284272944942678060) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 6051198665889813790732) (lf 12685107357) (lf 12685107357)) (lf 141302345375905) (lf 3244369)) (node (node (lf 18143888236565) (lf 1117015860944044084) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495621) (lf 6494019608349008805910) (lf 13490495621) (lf 13490495621)) (lf 109412288167125515646877738) (lf 13422362635)) (node (node (lf 29140078338053) (lf 8043735284817523802176) (lf 29140078338053) (lf 29140078338053)) (lf 42336231399437) (lf 2105533) (lf 9150638986443679940632))) (node (node (node (lf 9887797112474035109892) (lf 442408) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416622125) (lf 101164466003980) (lf 35737416622125) (lf 35737416622125)) (lf 1549291054011318296) (lf 3440941)) (node (node (lf 30238247673875) (lf 116559775957036) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581121) (lf 6051225687487578062860) (lf 1581121) (lf 1581121)) (lf 15772475619) (lf 3277151)) (node (node (lf 2214846487) (lf 13422362678) (lf 2214846487) (lf 2214846487)) (node (lf 4899528773) (lf 7305703374689027883040) (lf 4899528773) (lf 4899528773)) (lf 1941739) (lf 864774695634141208)) (node (node (lf 15436406946) (lf 8265060189303468556360) (lf 15436406946) (lf 15436406946)) (lf 5436465223) (lf 17248821441) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 102265050841116) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 8634031101774372962380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 123159329734856) (lf 3260685)) (node (node (lf 1712269) (lf 1008922871206674472) (lf 1712269) (lf 1712269)) (node (lf 34638307680295) (lf 7305577260705321746440) (lf 34638307680295) (lf 34638307680295)) (lf 6241869901) (lf 3440955)) (node (node (lf 88520954929301) (lf 900822184887795764) (lf 88520954929301) (lf 88520954929301)) (node (lf 1597507) (lf 828744804740546580) (lf 1597507) (lf 1597507)) (lf 61029808136231) (lf 3408249)) (node (node (lf 106113677893785) (lf 15704342582) (lf 106113677893785) (lf 106113677893785)) (node (lf 110514274869385) (lf 7305793449980110340134) (lf 110514274869385) (lf 110514274869385)) (lf 1007699) (lf 1053925882802389016))) (node (node (node (lf 11074084997) (lf 112160655638556) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 9150566961834990714964) (lf 26941055082509) (lf 26941055082509)) (lf 5704933397) (lf 3162395)) (node (node (lf 10403111059) (lf 94561624293420) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 7305658325498614562824) (lf 105016045559979) (lf 105016045559979)) (lf 15101321435) (lf 3227975)) (node (node (lf 85231410240267290920763402) (lf 1008918473160097844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412128323) (lf 7231871355800711905300) (lf 46734412128323) (lf 46734412128323)) (lf 66527500755017) (lf 3624206347)) (node (node (lf 12013838499) (lf 9150566947541339553850) (lf 12013838499) (lf 12013838499)) (lf 129206375243971) (lf 1693419988264583272) (lf 8265060162915189489688))) (node (node (node (lf 9740205143286557491204) (lf 136349911810076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488437388) (lf 126458870415456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14899789974) (lf 3211559)) (node (node (lf 117108257235091) (lf 7527172396562072010796) (lf 117108257235091) (lf 117108257235091)) (node (lf 864795044787617948) (lf 828743704692031500) (lf 864795044787617948) (lf 864795044787617948)) (lf 1153045214564843680) (lf 3277139)) (node (node (lf 10478164982626875818004) (lf 900822184887795766) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14295801989) (lf 936849887629803542) (lf 14295801989) (lf 14295801989)) (lf 131407411962027) (lf 15435874315)) (node (node (lf 94569074278532) (lf 9150539929242110165056) (lf 94569074278532) (lf 94569074278532)) (lf 59928551661581) (lf 17248936127) (lf 954848888546983964))) (node (node (node (lf 11611119757) (lf 1116994970222805032) (lf 11611119757) (lf 11611119757)) (node (lf 1369121227842879528) (lf 101166881923120) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 52232909840411) (lf 3260721)) (node (node (lf 10256632912558071889926) (lf 119858310889516) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 175926222913568) (lf 7305604284502109274124) (lf 175926222913568) (lf 175926222913568)) (lf 15772442787) (lf 3514795)) (node (node (lf 4228112411) (lf 13690830902) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1044936279357980704) (lf 44535120453641) (lf 44535120453641)) (lf 1941677) (lf 774702702281457688)) (node (node (lf 22542605918217) (lf 8265096218100487585864) (lf 22542605918217) (lf 22542605918217)) (lf 6375989323) (lf 3260675) (lf 918820090991247388))))) (node (node (node (node (node (lf 286725) (lf 1116978477548339228) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 119860189937736) (lf 26940786647049) (lf 26940786647049)) (lf 1712209) (lf 3547567)) (node (node (lf 112711552966797) (lf 12885426216) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 6272523563778688778248) (lf 3691421747) (lf 3691421747)) (lf 104576584816600607743361050) (lf 3424565)) (node (node (lf 1253401) (lf 9150593961442522431532) (lf 1253401) (lf 1253401)) (node (lf 141300197744817) (lf 7231844329804901122060) (lf 141300197744817) (lf 141300197744817)) (lf 15637979301) (lf 3457387)) (node (node (lf 1318945) (lf 1053958868151468086) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 7305793448880598712356) (lf 57729796874309) (lf 57729796874309)) (lf 1648378493627121710) (lf 83566508015640))) (node (node (node (lf 1089541) (lf 8265006121918684200988) (lf 1089541) (lf 1089541)) (node (lf 129205167022243) (lf 9150566957436944203852) (lf 129205167022243) (lf 129205167022243)) (lf 12470404363979179180050) (lf 3260687)) (node (node (lf 1712289) (lf 1008926169741606952) (lf 1712289) (lf 1712289)) (node (lf 11437512780695877238806) (lf 828744803935240200) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6241820749) (lf 3375425)) (node (node (lf 101715631349909) (lf 900825483422728244) (lf 101715631349909) (lf 101715631349909)) (node (lf 13624713411) (lf 7231817312605183361044) (lf 13624713411) (lf 13624713411)) (lf 131407277777095) (lf 3219847)) (node (node (lf 12953329817) (lf 109963645616186) (lf 12953329817) (lf 12953329817)) (node (lf 114912455598217) (lf 936849889374634032) (lf 114912455598217) (lf 114912455598217)) (lf 1859795) (lf 8043618169236979400728))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 126458065109076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14295908548) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 918828887084285996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 909828288926007304) (lf 102816351084699) (lf 102816351084699)) (lf 6510338129) (lf 3195211)) (node (node (lf 120409073885339) (lf 1035944469373550644) (lf 120409073885339) (lf 120409073885339)) (node (lf 13490495683) (lf 7674728321559367811092) (lf 13490495683) (lf 13490495683)) (lf 16712016073) (lf 136347495350283)) (node (node (lf 12013887651) (lf 8633977051981774651456) (lf 12013887651) (lf 12013887651)) (lf 128657491853515) (lf 1007723) (lf 9150539907251877609496))) (node (node (node (lf 106507) (lf 109955995041832) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (lf 8120868937) (lf 3457321)) (node (node (lf 117108525670533) (lf 7822338316140471222316) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356211759) (lf 7674512144379207122956) (lf 35738356211759) (lf 35738356211759)) (lf 6913024035) (lf 3277145)) (node (node (lf 86322065875085) (lf 918839882200645686) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106405347334) (lf 7231844337501482516506) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1071986469458493610) (lf 7084252369413516525592)) (node (node (lf 56628540203047) (lf 8634085138372831739968) (lf 56628540203047) (lf 56628540203047)) (lf 114912724082885) (lf 17181687998) (lf 1116978477548240924)))) (node (node (node (node (lf 548875) (lf 981870486713974812) (lf 548875) (lf 548875)) (node (lf 10920940892388331929636) (lf 9150593976835685220424) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1513262256791076940) (lf 3227913)) (node (node (lf 385055) (lf 1035937872303685672) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 5903624711100845686792) (lf 12550824099) (lf 12550824099)) (lf 120410684874907) (lf 3359031)) (node (node (lf 18143619768329) (lf 105557411676212) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197695665) (lf 882806691430170636) (lf 141300197695665) (lf 141300197695665)) (lf 127558517031076) (lf 3342703)) (node (node (lf 53330676293661) (lf 1035947767908483126) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259970569) (lf 882806693175001126) (lf 57729259970569) (lf 57729259970569)) (lf 16040935654) (lf 10200973336))) (node (node (node (lf 4630585349) (lf 7527172387765978988572) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578930204834) (lf 9150593979034708475980) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14295916691) (lf 3277077)) (node (node (lf 1543675923) (lf 1035951066443415592) (lf 1543675923) (lf 1543675923)) (node (lf 16644513944) (lf 6051252706886319079432) (lf 16644513944) (lf 16644513944)) (lf 53332690034767) (lf 3522881)) (node (node (lf 720660063086346376) (lf 12885426228) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161600707) (lf 828750302298767380) (lf 14161600707) (lf 14161600707)) (lf 127008828350631) (lf 3441021)) (node (node (lf 1008911880453062808) (lf 9150503897146556252218) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1044945627757707400) (lf 936856486981271620) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 991349) (lf 105563317338136))) (node (node (node (lf 188423) (lf 9150566931048665137180) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 8634085152666482901082) (lf 103915460059301) (lf 103915460059301)) (lf 14967005383) (lf 3522845)) (node (node (lf 29139004497941) (lf 1116987273641377836) (lf 29139004497941) (lf 29139004497941)) (node (lf 846779546229620890) (lf 5534689831825006821388) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510223393) (lf 3490125)) (node (node (lf 119859250954395) (lf 14630469684) (lf 119859250954395) (lf 119859250954395)) (node (lf 117111747322053) (lf 6272631657866327261206) (lf 117111747322053) (lf 117111747322053)) (lf 59930564976683) (lf 1008916274136809479)) (node (node (lf 29140078338083) (lf 8633995066380284166208) (lf 29140078338083) (lf 29140078338083)) (lf 59928820162635) (lf 893021) (lf 9150593950447406153752))) (node (node (node (lf 1155085) (lf 109955995058216) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 666609718919331852) (lf 7449468967) (lf 7449468967)) (lf 6510157849) (lf 3260715)) (node (node (lf 954848892909928580) (lf 8043735273822407524396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732412989545260630046) (lf 6051207673089068548108) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1925347) (lf 3490139)) (node (node (lf 846763051944411276) (lf 981894675969933366) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 126457260597442) (lf 828752502127362080) (lf 126457260597442) (lf 126457260597442)) (lf 7315742797) (lf 8486204919017992585240)) (node (node (lf 88859811120685952352403462) (lf 9150639008433912496192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1062962225558880396) (lf 2105537) (lf 8043555121041219354652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043618171436002656284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 136352864600136) (lf 58827831877675) (lf 58827831877675)) (lf 14027432137) (lf 3178765)) (node (node (lf 1155209) (lf 13690830888) (lf 1155209) (lf 1155209)) (node (lf 1387172460461703188) (lf 828743704423596040) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 120410617757850) (lf 3522871)) (node (node (lf 2214797333) (lf 126450682740788) (lf 2214797333) (lf 2214797333)) (node (lf 9445602264933595480224) (lf 5903633724897170210836) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 61029942616135) (lf 3424627)) (node (node (lf 10625756967207516225564) (lf 1117015860944044086) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7047028745) (lf 999900283486847014) (lf 7047028745) (lf 7047028745)) (lf 974947) (lf 954846689523843096))) (node (node (node (lf 2483200005) (lf 7822338307344378200092) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 8265123246295321624660) (lf 26941055131661) (lf 26941055131661)) (lf 14698569923) (lf 3277079)) (node (node (lf 10403094675) (lf 15704342568) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 828752500516749320) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 12913153249393756454942) (lf 3342661)) (node (node (lf 828750302635262088) (lf 1008916274136809524) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8338874188302428700867) (lf 6493992585651732906004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1044962122311188646) (lf 3383707)) (node (node (lf 2886000675) (lf 8265123232001670463546) (lf 2886000675) (lf 2886000675)) (lf 99739700883462732043010058) (lf 8121147447) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 126454307012636) (lf 22541666164741) (lf 22541666164741)) (node (lf 8707655931444491223180) (lf 128657491050586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14899888326) (lf 3326241)) (node (node (lf 46732801122309) (lf 8265006130714777223212) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559213) (lf 6124985642184786214924) (lf 12953559213) (lf 12953559213)) (lf 140752589668560) (lf 3260753)) (node (node (lf 18143888236557) (lf 15435874356) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867589) (lf 7231916392896497319958) (lf 14295867589) (lf 14295867589)) (lf 131407546245323) (lf 14227767307)) (node (node (lf 10773096719422698307588) (lf 8265096213702441074752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 59928551710733) (lf 1941693) (lf 136349643374616))) (node (node (node (lf 9887797121270128132100) (lf 136347495350312) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416622121) (lf 936825696159399948) (lf 35737416622121) (lf 35737416622121)) (lf 1794139) (lf 3457325)) (node (node (lf 30238650343447) (lf 9150539918246993887276) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356162593) (lf 6125012663782550487052) (lf 35738356162593) (lf 35738356162593)) (lf 15504007363) (lf 3318163)) (node (node (lf 4228128799) (lf 1117002666804314166) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 7674638256163890004000) (lf 40136939708425) (lf 40136939708425)) (lf 15906726093) (lf 900803493189976088)) (node (node (lf 1884327) (lf 8633995070778330677320) (lf 1884327) (lf 1884327)) (lf 6376005711) (lf 3187075) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335443) (lf 9150422815860589019164) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 116561923440716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1728595) (lf 3326221)) (node (node (lf 1319049) (lf 1035944469373550632) (lf 1319049) (lf 1319049)) (node (lf 34638307581975) (lf 7453151213295266594824) (lf 34638307581975) (lf 34638307581975)) (lf 6241869853) (lf 3522875)) (node (node (lf 84122774184073) (lf 954865381221548084) (lf 84122774184073) (lf 84122774184073)) (node (lf 4765294659) (lf 7010438369321756573716) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798886) (lf 3424633)) (node (node (lf 123705863938201) (lf 1117021358502264886) (lf 123705863938201) (lf 123705863938201)) (node (lf 128107132035271) (lf 7674728331454972461094) (lf 128107132035271) (lf 128107132035271)) (lf 1007667) (lf 10200989720))) (node (node (node (lf 13221568645) (lf 9150503880653881835548) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 8486511196778003169364) (lf 59926672416805) (lf 59926672416805)) (lf 6241820693) (lf 3195163)) (node (node (lf 12013723795) (lf 864785690750517292) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 7674593206973476683784) (lf 103916399583387) (lf 103916399583387)) (lf 15101321435) (lf 3260743)) (node (node (lf 85232590831888008332066826) (lf 13690830900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336097181701) (lf 7305658332095684329492) (lf 42336097181701) (lf 42336097181701)) (lf 66527500754985) (lf 954857684640038919)) (node (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (lf 129207314784459) (lf 17181909224) (lf 8486421091800106762264))) (node (node (node (lf 9740205152082650513412) (lf 1008900880973791272) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719403) (lf 9150621011627589025888) (lf 3288719403) (lf 3288719403)) (lf 122059885166742) (lf 3227943)) (node (node (lf 117108525670547) (lf 7822320301741961707564) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 7010429357724455305228) (lf 1564735) (lf 1564735)) (lf 140752589553824) (lf 3424597)) (node (node (lf 10478164982626875817996) (lf 1053944574500094006) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7822338331541218279556) (lf 1044936278686892054) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407411765419) (lf 702645107438092312)) (node (node (lf 1368103) (lf 8265123235300205346880) (lf 1368103) (lf 1368103)) (lf 100344827939109294114947140) (lf 17248805055) (lf 981870486713860124))) (node (node (node (lf 13758603405) (lf 900825483422728232) (lf 13758603405) (lf 13758603405)) (node (lf 1369129474381430824) (lf 5460866824533992112136) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 50033349713947) (lf 3309873)) (node (node (lf 10256632915856673923078) (lf 9150566939844758159404) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691421873) (lf 6051252709085342334988) (lf 106115691421873) (lf 106115691421873)) (lf 15906709731) (lf 3539297)) (node (node (lf 6375596059) (lf 1117004865827602486) (lf 6375596059) (lf 6375596059)) (node (lf 7047028807) (lf 828753601907441700) (lf 7047028807) (lf 7047028807)) (lf 15906480301) (lf 7822194189957278826520)) (node (node (lf 57727112241189) (lf 8486457146985404858440) (lf 57727112241189) (lf 57727112241189)) (lf 7449731147) (lf 3293443) (lf 954848888547082268))))))
set_option maxRecDepth 524288 in
private def p24664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a203bc06700ed086e035821a827f01a409f414180d205021b2c05306c90d8e029836280e7019c03943b980da0ee21b0c05306c10da6029836886cf014c1b341ef80a207ba0f5c05103d507b602881ec8203013c08040fd809e03f207fc04f01fd03e602780f8876f01b41db407580ce01d203cc06700f10a662d98298852f16cc14b429b8b660a6a221c5b108850a562d98294843f01ac10f45bd8b5e16f215bc5cb056d121e2e4848689071724241470d8b922ef215dc5cb05750ae62e582b8843b01ac10e470b8e421c5a349c7210d251c2639687128d971cb436546498e5a19222fcc7190bf11b9638c86e48c5b1c6431646fd8e4a322a362c7250e111ac639286c48d5f1ac4357469f8d621a7a346c6b10d19193e358864e8df71bf437d46ef8dfa1bba370c6fd0dc11b3e37e86ce8c9b1bf432647078e221c1a381c7110e051b3638886cc8b4b1cdc2d247058e6e1c12380c7370e011a96352870e8df31a9437c46db8d4a1b6a35bc6a50d6d1bde37b870c8cb31bdc32c44278e16109a37ac70b0de91b9e38586e68cab1c2c32a46b38e4e1aca2e8c7350ba11cae39985d08e271cac2e846dd8e6217422ffc72f0ba1169638985a4884f1b7421340178bfe005a2fec5fd002d17e62fc8016994b05cc6524c4f8b66313a657c121188532b62f685d8995715ec2ec4ca98246041208ec11d1885329e08d8194994b01a405881550279328e27d80248c1f183c38c867b04fd328634486778e2219da64dc26305ee09ea351c1fb04f90c6637b86a286230c642ea83108c7b1c9431e4c4d80ce08f401980728c4301b464d84cf189a188264fc09b04b519ae05b80248c4f0dac22d4095812a189c38586f5096511fe335821e88f311fc23c8bc6993b189c04a4c9b87e6025232dc65b00ed18be385862e992b1ae430546c7809a01b43018c948d7b1c9c3634625812a188431287250e32182c35e805d00120d8264cc389081531be63781988cc70a7c3314c97805201da64ac3f3009a0c8c1be8362991f323c04a4c938da21032648c04d06fa0d9a647c62518da017a315c62b012903ee026810f01f52f662658bd8991b31b436a4c8b8c42025261ccc3903d51c5639687150b49322602681fd005a016a643cc6d0cf53216087820104c2198a1c7c04d005e0e3c02e4c5985ee09fa620c4cb0821198e0268c590dee198c0f48011000e310262cc04d0c2618e462c46a18e161a82624c09518920662338c6f70ce11ad638c86b48d871a94361465b8cb60252641c04304a232060dd81dc8c47188c04a4bd9812a10445ec862098ff31b430d4219856a086263ec06b043131ee13c82fc8d371cb434d4c798db61a9430f4c778e3e1aaa300c6010db531d62de85d10e3a1cb43954c738d12199e3888666983b16dc2de82a304060be234ccc1d0d311c7e390871e8c5318a404a4c718b660a2414b460985f2182434c4c4f85120a52335c095189e19aa334c7250cd1197e38c865e98df194c636c7190c1d31ae02780fa98d3043c0c945fb809e17ea633c7370d3131962d98295184e16f230cc7270c3130d661a827c978f16942e88bc70e25316e393866a98ab014462d465b8c421c9430b46038d86180604a86030c5517de32d86630bee180430586c118a9318e312809498ab315402f4c618e321af262fc6630dee1b0262ec67f04f9316e0db81ea98b3016c00280f898af315c04a46358e3218d262bc62717ce03e22fdc0950c4a17ec31a81008cff180433f4c5580120d8a318c7250c61311e0278c4698a7013c016810f1867016c04a8c330c15190e3858642987b30f432d4c518e4a196a31fc7270c7d1ae639286b8989f1c9c3114c4d8bee312e3288194989330cc3284c478166311604a86250bf618d407d4c43816a041231bc6370e161982620c0f900b630fe3188c3d8e4a182a61dc6010cc530e633180950c0218a261bc0bd02a130d604a867918671c943104c31837207c2617c01d00460772394c7290ba11a5e1a784468c0f181c34b4c1198221a62616c1c3038a16b2615c07f07e130a609d815c984f1c74342c72d0d09181638f86050d560be2612c27105f1308e35682fa984306fc01246098c121a9a60fc19105f5307630486a705f5306e17d82a50d4e1a3e39b868e9833063c17d4c17885230560718448982703cc09746878d0e0bec30286aa98231cdc3414c0f852e2f862e88be10d0d303614381e505451c5e38b85a48dbf1c8436f4c0b818616b2374c7370dd1302637487370e35301e16582cd051e08aa602c64b18071c843434c01839208aa5ffc01900420d7a5fec1bd03760b3a5fdc2cf17f306ec115424f8376093c1144bf785e20b2a5fac455089e031a5f9c32d07852fc619683c88b8b17c42e24bef84fa196c392867897db0b4c1674beb8bde2fa616b85d897cf1c2c31b4be586de2f8e29285ac97c31c8439741bf837a06fc2d64bdf921a2f7616989c497b717cc2e246f18e4a1bc25ecc7250da12f4e1938bd297af0e645eac32506dd2f4e1f383c297a3174417c872b0e5a1aa25e7c2db0bb12f3616c85d8979712742e483b50ade2f2624085d10dd22f1e39b8728978b07041144bc38ba219dc38887309783172424e83b5090d2efe29881f8977b12642414bbb818a0532217c42d085e00925dcc571116d2ede2e5828d05c20ada0fcc1c103f1) (q (ReplayFast.packedGroup 6 0x56c0aa8afc988f0efc2b14aab8afe021c1f84a8d86460eda541c17b188d2a065408a8f14fe055c5464a8195022a0c0ac8aaa9503056c0aa8a809a2f00540038d169c5b0d14359860c96870df41c48b429c572a741b98a9a9c53182c35c83609a37346c03a4e279912182c0f386fc999b0a1c6664d0f863e343a712cc8704f9388e1558736954b2a940868a94954f04445534b1d82122a9a085c10b021e045458e410b965e042c5a6472d8e5a07ba6b4c2db1ad138861788e1f85a20c5a02cc05915612e0e10081fd17053876392801506d1386e27685369c33184435f837d06c2002402e4e1784c21c922fbc5f703d5306e0bd817d183538562d385ab0395384e16982ca9c230c7c1ba83609c1f06cc706c26f03d5382e2058cb7996e1b52364c6b50d9138262958daa9c0f0fa4702c3270785380e1328c628917122c0a84d7f85e235fa700cc2d03e137fe16a85d89bfb11f40a04dfb809e060c3144df988660cd42d64df7891a2fca6fac16701e137ce0c081009be335f42d64def8b6e130438389890bda37bc23389749bdf106c26b44dd835a106426e4ded814e136a6bec55b066a0f12383c5ed1a9a36ec08e8d7c8ddb1c1c3764deb8e0a1a0a6f4c2d10bb1379e2b983de97d317d45f44de5807601926f1c4310922357422f4de1877e0fba6e8c4ed1ba1356e286850b0096356a6efc57300e21b7436683e49bbb0b6c2bf808704b1376e1a3835500493766022808897c316cc5f04dd78be616fa6eac4ed06d614da6e9c5ff18060a526e8c5450a15373e2dc84e3178d2c3611e8b0c9afb10a46be4b25965e2c940ab8adc9b9b15f42ec4dcb850e033c14b4dc9850e0a5a6e3cb2b02ae2b525f0cbe1189d37160888a8a962b2c545678157162d1b8e34686e29b87067415745238a4616b268cc3fb1a3137066de85bc9b7f172c3844daf8d1a36ba6dec6070e4536ee26084da9b730a246074db78052017463f870e9b6b16dc14682970e5f1cbc1524db38b6e0a341708c1a9b6317cc2e04daf8e4616f26d6c5b30d0a1c24121829a8393071c0e485ac9b5706e40f94da9865210a42a2835e9b4f0c946764da58a3a0d9a6d1cd330791368603683fd0df9367e1068b989b3b044c07f4d9b898e12e26ccc2c50295365e0dd82289b2b0f441e68ae09b2734341b04d9182262b3a6c7c56b0aee0f0a6c6c0a701322b9a68ac3f506fa34541b34d8b808e03b26c4c53103e5361e646840c9b0b10845e54d8397e22fcc2bb85649b03030c1618d7f898605426bec4c108b135ee0618150988b013c6224d798726017262cc17b18b2190409e4d77809600926bac5ed0bc535ce288857b0afa02226b8c25f036a08d410d4d6f858a0bca6b6c2c5045135ae60186aa9ad3021c0b84d678636359605484de81e302dc0a540eb81e200640754d638a8e16fa6b0c4470b4e142a6afc5f3055217026aec32d06dd356e193835e9ab30a1c34682949aaf1b843954d55885611226a9c42b089535461a9844c9a9f1b7438385549a9b10a42244d4b86ae14426a4c3bf1a01351e34e8c0318e135161128bec9a8713bc2b14d41877e124269fc64d0e5534f627980249a77039c2254d3989e613c40124d378856124269ac1471a6710c42494d3185a61762691c49b1a4534be63b82fa9a5b03540b04d2b98ce191a694c2250ac9349e11282c89a4b0a2415d4d238842121a360c0510d82318461d8c63001a07aa690c06d07fe1bf268fc2931a3b00640ee42ef856a0bba68dc6190d75346619183831a2f0d8c68acc9500bd344e0ad80729a2313d42b14d0f805e0ddc1b18d0d992a01725d5c381071a2eaa685c4310921342605e814a9a0f15fc1f74d0589162eea681c429037d340621884bd092133fe09b810499fb00d41ec807699a315d46684cfb8296053c062849099f300b402f4ca389fa328a67bc52d0b5933d626084d6865f0cc419785ac88ff01ac13482b508fd33ce195835e99e310a42234cef8842120261ec1b3191230f40f44ced87360dba675c3f70df933a618585d899cf17b426085e699cb017463f807499c7185436d841099c302d409080e899bf15dc2b44c4b8c62312a66ec4ef0a15336e18182f299b312642ff4cd788ee0502183c3070bb11a5e214869699ab133c2054cd383d600541b14cd189de15a215bc289056d333e1ec8074999b0a5434286a905f1332e267819499930e4c0304cc780120d825f7c2610a322fbc0f54cc58dfa312a649c6fd1925330e5fe81dc9983054c077462f8c5e17f265fc5f1056132f60db8669043e0acc1794cbb8e66018265cc2b3027932de636805e977b0e4c5de4cb58af2095212bc17b016631aa129c2570bae094a659c6d1081532c65f38c6a992f15dc2ec4c8b817616b2642c2b305ea0bca62fc57904b1316631a8c6a98a70c141554c418ba21abc17d432b86560ca42d64c3982fe1bf25dec3f908191cde2f585c08e6b17b426085e28e67182c3188c6a8e630a8c397c68f0d051cb63308be702011c9e62f83628cb7019c32d472580a230e2363c3fb0d8d17de02985f68e4305d4629421980d6086238cc3f718811c5e1318c588e27101425d40fb82ea03ea388c17519091c3e0338c9680bf013402f405b809a016a02ec04d00b9018602680608aab171c2aa45538b8e154a242c5c9090912062e48480827b01a409e41e980a2) (ReplayFast.packedGroup 6 0x3d9614385b705453d8e08e84589c8b16a4279894c999b128424d8a5293bb22740e888f092ab09e417c48a5931627744528ccd11ed24ee5298421148924d649a893b12aa11844a549359ec6391423689349ec724dc23389449ec3260c23389708f731f3c3dc84610f8d3d7e7a682c89ebb029c6154e53804600742788e529eb70b547a54f5990d2150449c4f579e9a0b2a7aac4ad1d913d4e678835d069a10a47a7cf211e9d3d4621485ac9e9f0b547a68025028625327a6c28f05220092607c5b3181d3d2e0b5809902dd29662e485c714b13d261e483ee980f0bc46034f478ba617927a2c2c9180216b27a1c7290dd22f027a0c327078928c6518856f0ae223aa749ce9309053cfe52b857111f93cf65348571121928ce519856f0ae223b2519c90b0ae628ca79dca310ade289279cc1a1062d229e14a81d1114d3cde0e882949e6b13b41b74f338ae22412798c39107bd3b362bd8ecc9e5f15ec6ff4f2d9dca1442795c1bf03b93c9e2d98f26933f267c45c8f2983a23ba2793c7091e4b1aa417e4f23831e3c4c0b14f21851e13cc2d64f1f847a0a6a518ca310ae6242278ec4a5094620ea78dc357088d3c662f585e29e2f0d5c6784f1581c61132789c5b30c96193c60185d11e23167c14b4e9d894a3a72787cf0f14a6127c42a4f0f893212944274f0d86b20fc24a6c22b059d200e7868803093e2532786c499094a2002412c8250932209a63bc18f18ed3c2e2d482c89e073c0c6e44f0981923722611c64d18453c1e783883f09462152783c4ab094a28ba782c0c91aa9208641089cd0956209a410c4a3094a2082781c0c908911ff63fe893d0956200a3fec4a3094a1ff2780c04b008e112a6acc5b31ab121064208499093e210a420ca37094a2102302c6050b793bae1388eea999b09e4666484b8952212a2cdc68d0b35212e24d84a11095166e2cd82949447126c25384a114453bfe109825a9dfb05641f14efb80e2058a77cc01f04553bde14282ce9deb16cc6e94ef383a22282778c2870b72169269ec5130a1a0d6c69e4c2585be309275fc1cd1d7d3bbe24785ac9ddb01bc0b14eeb830e0bf2774c2870529390672085d09ab335642e8483980e21cac36783e2906f20e477488370946210a774c4a50956286a41cc4a7094212a441c4ee784e209526f5c5a3088515566f585549dcb073414a459d8d161a3437085d10b3a110a75ec56f1d793b8e19683c49dc30eac01f83b09dbf05345f64edd89da16b2335c44708920c9c3354edb80420f2269dc3591a753b662f585e69daf2da42894ed5804200740764ec785be0a8a743c5ef0bc536e62e384e30b6a1c5476346ed8b96164e2d98db88b233a1c2c885930aaa1bb42434e878e52353c3748e86866b0cd4193850a9da708c401183c89417118c2338a0a9da3040c0124ecf88c6119c5064ecd86a23742765c0bd02993b261788eac9d8f1c742de4e358e1217fc38e8c031c6a16f2762c5a11a9d3b0e0c781629aaf355c2214ec190b203545244ebf98060a6a75ec4e31a9d3aee082845e9d7300941488eb7886a16b2063c435018d3ad66e48d6b05f93ace16085e698ef0bf463b85bc981330242de4eb186d639ba757c28104b93ab62f785e69d570a1c6e74ea986a21442753c35b1d4b076c2884ea390ba03545264ea18b5e16c44a54e9f86b60fc26a7c5c71a9d3a760c7815c9d3707041184e99803e052a74bc0b701dd3a560c789f09d27168c14b4e4588c2118c49d4ddf8956377a23fc17d08fd380e0338e029b370fdc6cd42ef84d20bba5f7c20317dd1ace2bc86b28c0302c47224033806618026fec17f1bf936962018da49d2317b46dd4c5981663162689c0311a25086613482188e27061438943b787e60eda723c0311c8d2fde1688bf69a8715d46a14e8f8bd616fa600c55d18013a362f585e49d17174c2f14e898a3a17da743c5a1090d3a160a384949d07124c740c5ab059d39fe034806b1a4939f62a185be9cf70bc42f246258c4a000c0078d929cf3003c1b04e778786334273ac5a90a6d39ce27785750a19363e6c785649ce30c7c1b24c9b846a326a68bc55f0b1d17de68b85f69cdf10c426184569a67130c6994e6d8bda179a735c04701dd1da63b5876908ce1dca5fdc0a9014a1362125c2cf04962fea245c0c5091518de1c984cf082103fe31b80fe9cd310ac2494c29893e30a227cc4f900490ede19083cd076d399e293836e9ccb07041154d7f858a02f41798151086235fc22b4e638a5207da730c0bd02091ace112825486870e141ec803507ea0c7c70886bb18c21acc36a834308ca102a72fc31f07ea33f430d8e5d98c20d8272dc287178d383628e8e0c9c93056c7244e178366385a72cc0c91a99395e246814c849f0af41274e5582ea3112729c1dd0a2139462f684de99eb17b467a4e4f82ea02be0578c6a9c9b060c6354e4b9aaa0d7a724c23d00e5391e0ad80749c8b00c40ac80d899d3169c2254711853e1c42300c23d00ed0c3e1878ce8881f18042074e43842e2eda720c68d0535309e2de8c27052d38fe10082611c7b1bf4622860b000a016a71dc1b70e4931561338c54987b07f461e4e398cbe07aa70bc1fb1c2d38de6d78dc89c6b166c14b4e338d7e31845f38c63001631aa718c4ed0a1938be2d3845a96d315242768510961309b43314afd95fa2da40ac8b0895fb))) (q (q (ReplayFast.packedGroup 6 0x2fcc16d858d00fa096405080a90bb217ac493497f85b632b2494c4ef0af208942b482db010e3a9c6ee83bd04b607640528025028605b2493c3ad0a91242e2bc8bea921310dc1e249018bea06946dd48fb820a116a0d1c1a309bd23b651d849d143d23ae0cf8e90914f17c426088a6919f0bc467348c98bea069426f48a78346136a27cc429050e13e4224488b8b8e12747a144f98192303a27bc5ad09ee13e23adc34908951d664948697124d0eae1b583aa8e8f31e420547458dd21c323a0c4710f891b8e371844289d313a434143e389420f8a39fc5c90b8e23ea385c5c90b8e295a382cc1f1ad60a5a317c1e50a3d180626383de8b2f010407645918a16012c0ee45538a8e3a3a09ec46f1405035e7a9813d01ae254c4a485eb08c2358c49c44eb886616b2274c6e9090504f606b813d1bae035c09e854305e2163c746413d913e04f2220c04502dd04f606b8f53027a17ac7978e8f067e151c2a18a310b6613a42e385d10d1a13ac4c888fd050e1102275c4eb13b611844e444eb8b66171c2e8868d09d616442a988f508c223922c8ca4708c228422a9c3b50b66171c39487050e561bbc2e8868d09c63af42a985811e323a3425682df09022f442d18235052913ae475897d1e52225a274c4e90b92295a274ca310b6617443468909116e3ca44ce44b19bb6142a22bc2851dc9110679b88aa87c7126451d413d81ae17ac79788a50b663d4c53085c7027a3cbc44f833e827b17443468905132a0a1c09e438b9486129c51640d7913e035a19ec4a3143d035e06b895b01ae254c7a9821588c625220eac4ed08ad04f614a81d11161035e44580d703aa296c52c8a330b663d4c19f82d50e561b3c377838b0842085419e84b117820ed45e58139095a131c1ef83e108820f8c1a0813d119d0d061438c0e827b0d041da85b3146629642ff8c03027a266c1458ebd04760a62258c5b3146617fc60188ed12fe0a1c79b8898867b3d4c19f8a590716085421085b314661cac37782d5145e298c5e58139095a0f8c52f4215946616cc274413d88422964519872b0dde0b540a982b312fe1d143a38bc1067a0ed45e58139095a12c41f1813d1336190475e82150bf113a62ff8c03133e242a1c5cf531499075644581d51ea60cfc79d838b08c63d4c51d438b8b66293c47c85ff1806263414388a683ab222c06b838b08c60752212c4ed0a1d075653088a5084217242d98f53067e0b5439587290dde1c1451683b517962f0425681391c8a13a421281d507c62402274c5970b6e16d42a989930b02151422bc36b0a6507562d985c90e561bbc2108bc100d204e45e584ad076a17fc60187290d1e0b540a982b308d631642128457050e2f1c14a8c0f054e13ac0ea805109d1115e1f18992884b138c75e85a504263bda211c483095a179a1f1ce450a8a0dac29b84571cca3a021c5c5c91ea60cfc16a81531ca60e2c2c88601076a11c42d985c90bfe300c15983e30e821cfc46482870b6e3ba460780370e16168421184251a9e03640da862e8e1716cc2e485ff18063ba401b82870e561bbc72d84eb09d10f8e1da85b30b9217fc38f8c030e521c1439586ef0d9e262414385b7052a16f40e683e30a760ce4287851309c239142e985530272160424284ad0bc5180672985b311e6261c14385ff18063bcc14a45919ea6287a274c5c917961c2c5e0817f09d202c474f438b9ea6290a19fca231431035e06b8f5312690cee7aa848081af222c15981531ea60cec06b8463141d035e5328a4f144616cc45285d10d1a1cac377846714163d844fa8a0511c21d3c3a883b5050e16dc2108d23181e0a545e58bc70162035c0e7817f09d23a7a19dcf530716394c50c8a390b661cac3678ec5131628f45018a4b0eb223dc3ad8a21050e10241da8de707c20cfc19d846f0b6617443468c0f052a073c11d8591016218bc3004ec588da28021f1c3b507be0f8c263823b1d8a12021c5ce53143228e42d98a1b148a260c4fe8a37148216dc1da872b0e121b3c38e838b0b793a7e09e86430bf9394e72985730ade23ca729ca1d0ae2239a1c5c38b1e611c36210870c94c728bc49d8a531782298a69ac01b00460d7a527c5c90b8e293a50ccd350946126450c4d359436127451b48a5914a15bc2b888e8914b28ac2b989029117222c44fc4c31a69222e2bd888b06a2394c74f488b9ea624d4445889f1a663d3c79e8a5911493d3e767888b913e34cc16a8e45111522ce1a58510913f051c6e98f69069622cc44f49dd93ba1ee2666c46308ce11ac3da49ff949215c447a48b38b4e3d3a44fc1471ea6222c44f8f3d14b224d4452cccd1165227e0a38ecf1117374c79785ef05aa15ec7a9888b0a7614340e681dd1ece06e40df82df0bba107c29a889f114a252a44fc88b147216bc7b58f591eda0a5434185a51492138c4ff8541113d222e526888b129128e62e485c71471222e7b6888b18ca16dc4c44f6d850e26227b5c5b70b6a26127b4c1471ba615ec7b4850b0a2613cc0ee4f69828e374c2bd8b6903ba008c74fc07f1e91020e2bd80831d3d3aae45885411419374e2bd801d01060d6c7a44a5f94b216cc4cb8a5f12763aac53148b391be22cc507c461142d22ce14385b31166241c0e88dd293bb11942348a0e91172774236888a9ecf32040ee828f0591237e4cb846112ed222e44581d111bd) (ReplayFast.packedGroup 6 0x2b0657f8b6102b22caa55ac2b505f12a260ac8b00950f2bf45914a85950e2ad4542823515112ad611b823b15692ace0ab8194950f2a1c559823d158114ce27a85329a7b15ec69e4fd9804600841494f0d8af6142a674c4ed1f892fb61ab8ce91a95277e2e3856f09561c224dbc08105a615fc12d825d044202a4786802490330b6c7ec4817903226dc25288169033127c24c8818904b2094252849f13bd05260108225052233445f6814907853a962be835d1d493f8e11282d3193e1aca7f0c4f303b2352a145c4c30bc5032e14580cb052d3f7e25287089fbb16dc6d78ee89fb701f40b84fd985023ce264acc951eb13f5e0d284da9d2333d40538e909a373d641e88d1a815f06040574fd5814a0972697c5b71a5d212642480d3100d3f4e231846b0f993f464298463108d3f3e0cd81708763027404b83b09f9b106c0d484de9f9715e427a85648c5f16e43174c7398e6083a380c2c71a0a3d1228fc2870b72079479b851f0e021a0a7e4c4f50b1a1592773c2e1176e0be41098ee69f8f12a46074fc59f0a14e27e1c33309120f227e0c2f106253ee60e4822a9f6f3edc2338fb89f7f08845f645338b1a14ca7dec04101113eee2be850c9f73111c3e14fb788ce10a43e14e85877e3a1229ac58d0a693ed62188bc09e33079478c4f89841a3e220cbc4cb032d3ece026825f19393ec62eb816c9f5f008c00d82d51ebd321e7c78207190d1b2619083b90d920d127d6c4291a9a111c0248ce09f57353402484469ddf3bbc1674e89809203a25b2c579044a0b3416485a90186395c2b44af99d122d9457c45138af6144a753c0b70176124a744c15b15f12bde0ad815515ed07b613681ec9c5b100c7444ded805e0c841ea8e2d00bd2d9e2dc81e51d4d18265db82e10c112cb66f684d6960f16c4254870895f72bec0ac8155160d2bee57d815b16cd2c8e5918ae2960b2c1456b4b29964e055c5984b239666055c5944b059646055c5964af9960a055457c4b6582b22d927c7c02d1f1d3ea610680609f4f00b402e4aa782362a9a7d2cc8b01d13e8e1008ed09f43007c0744f9f805201ca7cec2d902d93e6e2468e0499f70b1467d4f99838214a40f94f97896602b423b814c9f2b08dc12f827a9f2707241144c87990e09ea7c8c26318913e3e103805a9f1b00a402e42b9851a0ae27c5c04b069a0092507c0230042283a7c4c25f04fd1ade35b861e9f0f00f40ee857d0a153e160e081f09f071b041b1800f002a1c9266ac37919a93d4e2ba8f529f03013c02882a69eff0efc24b4f7d897e124a712ce2500bd3dee1f9840c920f16ac22c47819ef61e04231877e8f0b23dc48384650f093dee238846b11e13de621784469eef0f042484f75886a116a7b9c04b18b13dc62618d0a8bef09842fb4f6f8ade225a2fec321007217f27b6c44f0391323e0268c8e9ed730b40fa4f698a56369a7b3c4011c213d861fa8e109eb30fec191836099cb0e341ea8ce49eab02f472b430986120c042ec4f5389de1592797cf2f0d513d3e308805c9a5313d46944f439b9230140ae4f3b85c23c7a798c55f07893cbe34d8f1e9e4b03546e44f1f85120ae278cc28d05453a9e14682e10545349e1698d269c9f15f4724cce90a2134a62bc8d289c3300c47244d0787ea3862177c17d05dd04260848e4e9097021c683484190962102719c57f1d4d352e2bd8d4a8d670b4c3594de18aee37826b5c57d1ad5389e0288e269b9f171c6e744798b9211e260ec5af1839315e0278c56983705cc60d4cbd84ce32f2706c04f1c651c9e28e87271c193bde1c48ef3805e0172768c6610c22016c00381ea9b27043c70c837d17ce03ec00980051b253b160348a829d7b00f46104dad9d7a09062e682411b5a3c9275ec7090bfe1aa46018f1f05f93abe24e85fe9d430354638435f80920d7a74fcc291d1b30146384d2f9a5e16f2741ca690ade28d2740c07d1d5d396e01f80649c8b011402481689c7f15945e285389bcf0dbc22d4dbb89e20d34285463f8c7e18326dcc2d9034a05c24b6c4210885237e4b688de9ad713cc0ec850c963b00940a18f56952f11c450d4245842e0912085c10b15622c7454b41d383a6313a561c1d11585358e11a82f89a9f15cc2b889ce974710a469d4b818baa05c2586cba3161a2e024cdc145133528ce277850d14663476025850a999f00d466745918b5206f42c84c8b803e347262cc32700491ea6635800b0df91e963d484630f492f1e768812e97830ccc1e1496d9ec211b44b64ba985be1a1e3438294970716cc7504ac392aa35ac6274977887205141e2849692db25b44b8846312ed298e20483e494bf15cc12447b58f6a2adc5c18b7e841f07441074a5983a2313a525c0db026528ce27785691902143250cc2ad026d27f6081812c93bb16bc6dc47b5946628623d9c7b50f6611c44fe47b588d6118c3da47b980a238fa09ec9dd0f7204f45224a3d8ade2732519c20703f62ae2511cacd175208045cc4a21885e009406f84489317021c1f648df91be262a50ccb8b17062b0a507c2930655189602986249417012407649298172322a1c5c92917160814561433788660cda19ec38b09420cf2501c5ad017e116a4cfc1b708fd266e21c84929253080c1068ab8924f0b6c2778579044a159449381471d061784166492789de15e411285650ad224a41e183270a16)) (q (ReplayFast.packedGroup 6 0x101c5728b4b07e6102a7cbc3a3030e101c13880aa9507027c56990190c430444028806d02f20fdc26782610c4218ac5418c4502a61be47cb8ad0a06311dc2594e0d823601723a6ce0d06c103fe07f903115d6028c332c0a115b63e6404f8ad3065a2b94036832515c22b9c1f58b4b07e6133c1c2840b0e9a1b4433286fca06303fc196832515c2028c1f58b4b15ce0e1c4fc40ff813e2b4c1b78455159e03fc56b85310a562bb457590331fd20fe4818503384ca4062818c175009e133c1c88ec58f52104207fc455159e113c1b78515206603fc575852717ca2bb41378ec50e5a2b446c08ade81ff40cc0518ae7013e2b4c81880ff04c2406207fc36f0a2a1154567817501fe2b7c71d8ec515b23b4c568503381462b9c04f8ad308aa2b3c0ba836f0a2a0fe45768e6715d640c407f81ed8bc22b7a07fc29f01fe07b2818c203203140be77b8ae0a05b1b6c38c5029880240a4571502b97ce03ea814c40507fa2bb4572832d1ccd409e0e4823099af08c41e482b319ad40965679023813e40860888ad2a03f100c576501d83e22b5a35fcf6709721bd435f423594fe083456f82f704c630c456a802d190e08cc11a8ad903822efc0fc822b15c614542af8d1915c9403e7c2806b15b109ae1358aed04be2b6c1c1900ea0373e1456c43b987e60c841dc4e1187ea1b546308e10a033028456d5017814a2b6a80ac2b502811cb60c0804f053e1a0463185fb0cbe00440f746818016003439643838a622b8c2948aeb070629fc051809f01422b9c5698adb04be08d4104827d0d02345636d8fc6870714c4571852915d600b41c1820b00be182c3098d150cfe2b6c12f823504f934560548ae71a2a0fd41fc8ae30a622bb268ac0a915ce00b428a90151a2a2b8a80ac0a515a60134035853115da09ac39086fd159e05e47ed501381522b9c1fa83f71fb62b8a807c0a114fe029456980a915ce403c56b9013202207ca809c0a114fe02a457380a515a6403c56b901515c6404c0f95015814a2b4c0508a7f0152364c5735013814229fc0548ae7014a2b4c8078ad70046043c0ba836f06e22bbc7d38ae9099e182c37884b8a0230fd41fb8ae315de2ba2807c06b021e05d413381fd0e422c241fb83f915be0da4574500d820e043c642c105159d31f612f8235190e321463e500b8d722efc0fc8ae30a2a14a41b3838315d540261cb860b0da23ea408d8ad31b1a401e1fb9005898e1042801c271080e0dc40c380ab1ffe018c5678e611f0a2b4456b806902e601441308fdb17b30fdc5ec500186e22b9c6c680a3073e2b4c53f8aeb02363ea2245c2c509160bcc7c981c9121608c27ffc0a115b60e8c7fe8aeb040608247f78ad69ffb027c569806302221dea769c2c509163ff4572848d1da605442b08c0a9ffb013c1f9806d193a195408884cf03320bd46b74ffb802207aa3d4c6d50da218d43d44ff982ee098c37e4ff780d609a46314ff584c202a456d4f9984be09841328ad915ae3e645764ff3846a2b6267cc09f1b1a29fc1bc820719f13fc61fc8aec90bf06e456a850f838a07040e6809f0146028456d825310be0e8c1ce850e90bf070456c823515ce2b4c267802306de2bbc29584d915d6082442f46a3846a1a8a7f7cc3115a938ee0358e3a9fdb2b647f5cd6f15a13ede1008a7f1f6e3fa60518ae69f6f14742018e1714fe027c5698fc706f235fe6bf86d49c2f09bc100837d1c5930d61f38f4097df05e4116494d891a2fc2392c09f15a619960ba8fb68b0b14641308582845b14641018261049e01ac034800d15b22b445f781eb058a08cc332822d0d4a152c2c2424f84c2014439286291c2e30d40d881b70dee2b541198ad90b0a093c6b682290a960b044a64fe78dee1b627f2cacf1fb711545744fb788aa2b3a331cacf1b22198a7adc20715a935fe63083669a8f0de41c08ae71a1f028c53f4d0d95ba33360928727870229fa1b1c36315a632a409180bd15a205fc0be8ae915be0c1417984c11eb606ba1b1c17302f205dc5688ae915be11441b18e0115ad0d8e22a8d7f15b22b8c730812514fe0e04083836306d31784576436386c636940048d0c86c7100c28e81b700d609bc028872706c608040fe8c610d862b6c56a861518c60da408381231a1e01745698ae1004e05cc0bc817715a22ba456f80bd08a206fc6c0832b00490da67308ad102e60294569431f8a3a0c7c201836896a3351c78f4b4d8736399a592c2db1fb526e607180f08f67171c4dc413d827a1ecc666847308da1f0a58bc46d1f6d1db63b5876d08c61dca57ccaf916492bbe2278c2c95632ac40898b4c904f044c08c811b162d08ee413823b046a2bca413caef046e2d423c2c463125a118c06a88268f031e043c249b98b92172c4dc4d959b2a2d1a5a5cfe516960f545734fe587b20f345724cb7996e2e127e3c3f5099e0de42084f7b803a0dba646c6d30d7a0ee2077c04901dd2e161e68f7a956f0e4c2088c8d00b9288e6228e0d0027004c1b047758eea2e145cc81fd15991dd63ba820503fe2ada3bacb7f04162ae21c5c38b14451d7e3ba875e8fc316b416085688eeb1dd40c8818d0fb11dd6441818b0fc11d7e3bc8775031e1d7a6f5c0c30295371e2d98dde96c303546f58c0e911715bc4454b23831e30a2590c3990a152c0606a8fc695ff0d4c67843e580e20f9257ecdc71641) (ReplayFast.packedGroup 6 0x84080836f0a2a03041378d9101fa2f9c3088fa315ae14ac57583971f510a8681c8007804204041b7851501822b3c13782ef15d211e453f831f01fa36441c98adb0c722f9c1508c3b0c222b5c02e800703dd11e604f902101fd0c7e060826f01fa18e45f38d9118760e4c308847f063e2b5a177c02102020dbc28a843501822b3c13780ad03060fdc2fd80690d022b4456b80c30a5d0406060837102022f9c308847914fe0bbc56b82a115b60ad45738d9108ff3bdc7d48ae1071f3da457542b5873e0e646c88aeb071e2b8210fc01f07f2087a150c01f05420ad2177c47914fe04045f386110c7230ec1774479820218ec36d8371013e0e841ce8ad315ce2b8426790350d864062177c371018209bc177820515d60e7c1cd8d91205e2b9a177c2ef00bd0c7e100903705df001c0f4410181822b3c080817515a6027c53f80fd81822b3c0568d9101f904060608acf015a040215ac0c1159e09bc0568021015202840528ae714fe2b4c087817501f2315c5f3806900061844568805d018603141b8839517ca2baa150d03b043f3624576421986e22f940a0c39715d5030605e8ad105422b8c060817f1fb5030610f8ad31b1a030457680a515b60fe40a0821915be0af456b80bd15a201a415a824e843f03045768c89017a2b440b982b5043e2b940608aed02820af456b805100d209bc0568021003e327431486430dee38ec2c58ad90a96335a15ac2a115c6030457682bd15ae02f45688069017e09bc01085150a320dbc5758bf506e2369c1cf83a315d22b845738c8d14fd0a860608aed02820af456b80bd15a201a4137851d08060ad456981730d82387210fc0c115da050415e8ad7017a2b4413783ff043e2b8c28e82b515a605cc15042b5813e36341bc8e2d14fd087e0608aed07fe0af456b8051017a2b4403480bf04de2fd4574817f043d0a866a38f828183086456f82bd15ae014405e8ad100d2030405f826f004217842d68ae902fe0a8457283fd043f11f464e86f50975050610c8adf057a2b5c02880bd15a201a406080bf04de008414e8aeb02822b8c5f2837107360e7c1d18ae115ce29fc017820115b6029456981731c1a32343058ae90dfa17847f8414184322b7c15e8ad700a202f4568806904de02b4010821f15da14747db840315b6028405280a914fe2b4c573817315ba327431486c719b6190c37b8ae50566050423b858b0a960f2210fc021017a02fc06082bd15ae0a7457585230cc2086456f805115a201a413785ad0bc22ba40bf8c9d0dea087c57282a18ab61c9a10fc17f08fa12ea10cc5510c860c7c05e8ad105be0af456b80c1017e007c10c851519ee148c5718aeb053a267c0be826f015a00840db82b51c7631540a083fb0cba11dc5728c5b0792152c10f429d8406081456d80a114fd08662a88643063e02f4568817d05be0af456b80c1017e02b4010801f0cc2086457287130c7e0f2456c847720290866010831f017a2b44034826f02fa0af456b8051017e030433086290ce21544350864305be02b400f8a6d0cde18fc56c81b7056a0bbc10c85ad08fe0504150829d09c215c423c466f80a2152c2d6855d0cdd267e56c8fa70c7d1c9e24983c88e2701442a5855f0cdf267c56c46618cc22ba41fe8ae51b4616b2330c45515c61c4c1fd8ae48aa30c7c05e8ad102fa0af456b805100d2030405f826f0042184464e855115d219841fa845515c5198601080bf01820c7c30880bd15a205f4034826f057a2b5c0288c9d0cc20b7c00f8ae70152028c56d8a7f040219bc57183fb15ca1c4c28a8c5515b2157c31f47138b1e156c2d6466f99ee40041b7455187ee10045738ae3015233dc1b7900115b50c7e57680bd15a205f415e8ad700a201a413785511912327463186f518c2040c3378ae3063e369457083711cb61c9a337c0bd15a205f4010845515d21c4c6cd847708fa2b9c572836f082e2fca2a8caed017a2b440be82df057a2b5c0288069018202fc13780ad0042007c2d684f50c7e2b640db82b50cde087c2a88ae519123274321814108ee0f22644c0bf017a10142018ae917ea2b8a337c06904de02b43378c5b0c86188c0a0840307fe11dc5718bf115c918fe1188e13045514be29785ac84df09bc15ec01f03e109be056802100322b5c137826d04c2099c5768adf15b62b647fa8ae7014a02845698a7f20820acc7a682c5057a2b44821824b15aa17842c7802d03fa2ba42658d19018210e456783c9021e2b94644863f1bf9346628a80930b5a33dc2918ae315d60df468c8e0b15ca0f2c6be504395ae099c56c9041004200641378aed003e157475c504195ae098456d826d15be099c56c801f04520a041794fa78aba16b26d1c55b1b45360e6ae8a7f0726131c1fb8fa715d60e6c5708ef71b06182c30a86f10db612cc64c847707962fca7d3d0411f4e018456a82051b562b5a820c3f719c5360e0c1817f159e2b446c1903f820e39826c1c02f098e0fdc55b4c8d809a131c1fb86fd0da2326481a83cb17e611dc04a41c595de2ba40e284c715da070456c802306de3da41b88ae1191a360c2188c2c991b0fe42038ae5169640d42a88321191940f60bc8bd8a0770fe481cc0a915cd40de100805e8d871b0c57084131ec22b8a7cbc40b0796155e8188bf288273e5c1b884cf0822104c1fc83cb15da3b8c2ab8cdca06b)))) (q (q (ReplayFast.packedGroup 6 0x2bac0508adb01462b9c04f8ad3007a36ac56b805104c2080c1c3848b159e05d47ff8d5d00ca2b9408383f30f510e1e045800f15d6028c573809f15a60e1c1b783711ffa1c647f24387864a0cb45708ae5070e2e12045c22d15da028456d800f15d614c456b820301462b9c04f8ad309162b3c267808a845b003c575822d0a2a146456b83a31b562b521d1c00f15d608b428b8ae30a322b5c28a83a18a1e07ca116cfe9045a2b8c0078aeb06f6100c198c09f15a635fc7e3422d801e2bac003822d01422b6c101820915ae2b5401e81b9004a0c941988f86845b08b456b885f03e108b6819809f15a608b4574817907422b7c0508adb07461c5a1d0c405001e2bac04f8ad317de4062116c725001e2bac819809f15a6028456d83a30e2e122c56f8acf045a0fe457383a108f10e8e02880070cf619e432f8d2103d6383c57281b115aa0cb401e8024838b09841fa837b0a36104436a8c610cbe334a045c08b013e2b4c0ba826100a2003c575839117b22ba47fe84788117027c569817504c201440078aeb01160e440888ec4801f028c573848b159e0714576800f15c60e8c2938e671aba008c3328ae51b122ba45418ad6801f028456d8f9901462b9c04f8ad309162b3c1fa817502220de423f800f144507160508adb1f32028c573809f15a6122c5678175009e0fe40e28ae302221ea47e3447f82220de423f41c581462b9c1fc858101422b6c7cc809f15a6122c56781750746071456b84cd00d601b40348ad915ca2b446ae85150e5a2b7c76980c6899b0e8c2458acf099a11e457444cd81462b9c1fc848b159e013c0508adb1f32027c56981750c561be42c081c515ae132c20783cb099a155c57244cd81422b6c0518ae709162b3c04f862115a507160518ae70a5607140fa44bb813e133c569448b95ba001c092810488ff05d43a6441395de07d211acdab15aa184c33f860b0cd2001c2098adf08fe2b3c654823502ee2b4a23fc60b0cd2104c56f8dab15aa184c33f8181046b08d40f981f920222b646c68c9b15a5104e6d58ad503e607e40d88c7d15b10bbe0168e0d00be2b4c1039016857b08040038c6d00c2041c0828d90856b2b3c0c0866285430e041c68ae31b4e2b82127c4ef0a2104061508aeb0a4e2b8c28a80a314fe02a456d80a71cc62b5c100826115a6046c12780610bee184c080867f04fe2ba417b81ec8543028c53f80a915b62bac56e80a71cc62b5c1008ad3049e046c03086130cfe0a841cf83a515c62b8438b8adf0bc22ba4080817909921afa150c88f0a921ddc154812f10fe219c079886f05ee0a1c14b85b90e5d09be6cc8ad0849f0e341c08ae115c6092e1928b4c846b01340fc8dab15b22b540358269005a30ca10fc1791b4108661cc8ae1005e0e7c57583710152105c56d8ee300be152c30586c50b0905062028aed01522b6c1fe8ae507322b84017837100be184432a860b0122029c20b8ad31dc6046c264854b0abe066456c82f505ee32f456f410188022b8c1cf902881ff03f45748ad314fe043c079812f09921de207ec0a915a629fc56d80fd15ae178456f82f714fe043c049823518622bac56a8529190e07e47f940fd8e2207b2063ce871add03062af8230800f03047ba80ff14fe03f428a800701822b3c1378021057a2b5c14f8adf15ba031c0ba817b01ee2b4c5688305018603146b780a515b22b6c0db820103d63144305821900c1031e0608acf000e0af456b8add053e2b7c07f8a7f020203f428a804f04de008400c814115b60c0c1798f4d018e08140fe8aeb15aa149429385ad15da031456880690c521bdc2c5854b05060b4c12540c7804200640608acf000e0a7c56f826f01fa14540808add02822b6c18182f31e9a38ec56c8d6f018d05060608acf000e2b7414f8adf01fe29fc07e851504de02b41008141060a2b4c0878cb11da1050607e81410a5a03045678007053e2b7c0108019003e087a0a0c26f020203f428a80ff14fe080471d8ad901822b3c003829f15be2bb4127814100d20bd47f54141849e09fc0068e390cf503fe07e836b0282030407f843508b104060608acf020229fc811810114fe03045678fff014603fc57383f715d105060609024820303040a08d910201087e75c82f2828303f400f81f115ae08141008aeb15b6149c81d8aec8203040404880fd0a2a0304567826f015a01846358be71da22b5c2958140820302440608acf015a1cca07ec0c1159e02b4010836f02022b9c1d08a7f1b2203f40488c6b187e0ad207ec02106de040457383a114fe030456780fd02ea3634569410180420dbc1b880c1159e09bc203810115d20a8453f8d91043e02440ba818102f62b4c56f8ad1014a2b6c2458ad905de0e6c5708ef70c2a1b6c20683cb1bee2d2a18fc02f196e103457283cb1bed0bbe53f837114da29bc5758fa9041a184c30a867f0db63e2413e8411081a15cc2668c40843f008406082a114fe36441b78371159e02b463580fd17ce0fe43088aed043e3bdc0308ad715c208145a68aea854300841b7837101822b3c056809f073a408c5698ae102ea133c635863b01421b6c56d841320690406010836f06e20304567804f04de060c1fb80fd14fe027c8118ad30f521c6207ec02106de0dc40608acf04de02b407e8c6b188a2f9c0018f4e81fb03046c84007800e2b9c68782a115b6) (q (ReplayFast.packedGroup 6 0x2b8c0fc8bbf0a2a2bb413e82331cca152c2c1400b81fa2b6c003800f14fe002c7ad40fd800e009c567800f14fe02a4052903b15ce2b4c57683f701f2043c5748ad70bc22b7c14f812f19ce133c3cd40f980222b8c1fb83f915d22bb429884128023009c567800f07ea100c2008ae71b1a003657680fd15d1002e0dc800f14fe07cc0058adb041a2bac7048529203e2b8a005c0a920762b9c57683f50a622b8a003c00d15ae001c0138acf001e29fc0fb8c3115aa081c1058adb15d602a4052852b15ce2b4c6c98ae2800f002c0138acf001e29fc0038107021e2b746298ad2800f009c56781b304fe06cc0f7860b0cd2009c567817b15a2002c0068ad7002203e456d800f14fe001c0e08ad9036a3fba0e0cd99034235ba0dac1b518f906ce005800d15ae00440078a7f009a07146194011800e01ac0348ad915a207041628d991ada3a6c2bc8b2506120bca006c00b004e2b3c0078a7f000e00340f38ad50366081430586110cd2195456e821f03c62b6c63e8ad900220bd41828ad302ea31a4390815300d209ba008c00f14fe079c56a81b300160034102860b18a207a410f866903c62b6c63e8ad903d6009c56780111ade389c0bd8ad0843f009c56781e715aa06cc00682050c1631440f48add0016003c53f804d021e08b456986fd060a0042102c1e715aa003c53f802d001a009c6c8805a83cf009c0078a7f1b2200340f18adb040a0bd4307800d001e29fc02d81ef0006079a102c1e315b600340058027159e003c53f801103ce060c0ba8ae915a636340f786150db608145718e1706d108160138acf02ea2b4c6c6818315d205ec568800d001e29fc003844f040a087c18f8ae0843f012c1928c20840b009c567817515a63634007839314fd07be0138acf02ea2b4c6c6800f199229fa0f3c1e315b6009c567800f0f7229fa0f1c00d00162b74181801101f3009c56780a515a605d40078a7f009a38f2006c00b004e2b3c0078a7f009a080456d8add015202941818ae715a6043c0ba80110dfa182c00680051889004603580691fd900360078d7914fd002e0138acf001e29fc0268adf0302003456d80a9014a2b9c569810f00222b5c14f8b09040a30f4575800b15a900460068adb15be003c53f8c3115aa00b40138acf014a2b4c08780a915ce06040268f8515b23fdc6368d78801b003c53f800d040e08040f18ad503722b5a006c00f14fe01340138acf15be06040068c630cbe18d407c8ad7053e079c0088df281f3003c53f80f9038b00b47f740f9804e2b3c56f8181001e29fc026800d0dfa182c0808ae1000e30cc8068ad31b1a30c407c8ad48203003c53f802f0389003656f8027159e001c035806d0006003456c8ae502022b540dd8f7315c2078c0e2860b18a2079c6188ad683cf0a7c0f441e3801e29fc100901c838b003c53f8007053a016c6c681c48203009c5678adf001e29fc103900f15ae0a7c39e40f9801e29fc103805f19f22b8c1ca838e8017002c37e8c6318ae182c32f800500223bdc02e81ef15c20df428a8da715c5002e0548ae7004e2b3c0078a7f001603e42838be715c2184477b4027801e29fc01380a515a6046c0804141899612e2080c10102822b5a080c027014a2b4c11a8ae308aa2ba40bc80a915ce0fdc267800f14fe0e4c5fd8101009a078c10f836b111a25c43a881e6843f22bc4c9875d03cf078437e41e3804e029456980a915ce08d457184cf08aa2fec5748101001e29fc02685151b062b9410f81e303ce21c211ac1010d72009c05280a915ce003c53f800706fa0fd46d28f5906ce2bb457285151a2e2b64133862506c633fa0a0c1010d72009c0548ae7001e29fc0fb85151c02114c5719013192104060078a7f004e040456b860b01522b9c1c982ef1fdd04063058027014a2b4c0548ae7001e29fc080820503fa2bac56a811b1dee141c5704101804e029456980a915ce003c53f839302360182013c00f14fe2b6c11a8ad704020404571845308aa2ba40a0860b0da24024575802715ce0fdc1c99004804f003c53f8007014e2b4c08d80611f1e016c1508ad5004e0db46104141801e29fc15e839302822b9a15ec10115c61154574800f14fe2b6c11a8ad7057a1b540a0900715cd0506378810115c611545748adb046a2b5c130800f14fe080402680a715a605e4264821f15ca12e425a8405028211dc5768d5d0b1a2fc2080cadb046a2b5c130800f14fe0804198860b0d7231446a3837b020207ac00a836486f7003c00380ab19522b72198c00f14fe2b6c11a8ad70402001c08281071a1a018211ac007020a08d457184531c0108d60838adb001e29fc11a860b1f1e3fba11ac10715b6003c53f80070d722b746548ccd186202ac7ac8ad515ca081c7c782350a2a0d9c738840315c22bb461a83830abe2b6214ec02f0712017a13fc17515a508b6003810701ee3212080c51d0a36040457642038d8a161a0ebc37d00bd07168068ad2811707f40d9802d00be075c32c8612801f07140078aeb01462b9c0458ae306f60fd428a8330838b022c571800f15d607dc56b80a101460a7456d8ae709760712045c08b04062b5411683a115ad08b60078aeb045a2bb40508adb01462b9c1018ad50412027c56983870db219fc38b8adf01160984351827f04fa2b6417a823320063004179836f058213aa101c08b001e) (ReplayFast.packedGroup 6 0xb4c35f89bf05a60b8c23189b485c70b5c16989a305a60b6c171846d15fe2052171c2d308da063c036803705ca09c475a82e285cb0b4c238846d0a9a063c172454d95fe1e82172c429088e353432c82d305b61afc40b806d006e0b941e7c16300de0d9606e82d3141e143c30781c904a50b963258c031b920b8e57f895c80db1afc169806d1242118c48f846d15fe2472036c6bf00da254a116cc23185101b632c894f0baa0b5c01b86bf0572196416d880300da063c37b406d8276172c2d78c29045a191c327864d0dd2319c37f86ad08c601b449582e3095a243c1b285e685c71214268846d079e1d62036c13b05f60b7c17282e30bce12b4236848509a201b41e783f30e86324a15cc2db100906de2c68d10806f06dc01b891884fb0ecc109854f19a22762133c5b50a7e16f20dbc1b701aa03246a68037131108262a28e3083ff29242b78a1e836f0b6c0648d4d108e1afc23182db10a504c627680fc81e73cbc17d40378192353401b866281b30d4412740378d7e0b5c16d8037019235343c289da806f0b8414685cb0b6e03242dd85af0d7e196416d82d70466353442086390d0a1a6c3848bb7057200dc69782fb1b661aac35380f3021a095c34986330546316c13381b7043615342d2841f087a036429f81ff1dd224d4313894681b3196406c813b1135036616d87dc806f0a342db82e10c721a6c15c8c1b01622edc34285bb022e05543b68131054a181c34987230d5616f417c825f041209f433d867d0c5a19540ca84630ffe036401b8ee88413082477488048263061c06480f3055a04c231cc2e1051a16dc34886a90e3a307415182a505f60be432e810884c316dc170828d1b6a0a5c341868d0d0a1a3c63387230d523d9415c8c1d05f60be41308c1b0166044431c8c6a8e432a640898b1e8e2f15bc49f471383ce309a388c36f1c5d1bde16b892e8db304ec332c0d50cc912c66b584b08d8f0e7c59044e9827613a4638466385b60b4c33146c587a20fcc32d46c3893e0574325864718061ba474946c1893e04ec0678e8d02b91afe2ea84c11659034635f884901a2033c4a546bf8f8e1dcc06a8790838307043eb46a3894612ac42946a185c20ae232cc2d305ae175432c4593895203542c946819356118c4d6467988d62a5a337ca6508ca2932332ce8d0825198e33089b48cbf197c4ac4661903a0354491465f903603544d9462b886218aa32ec2610c73317431c4659898609ba136c5c11f5a116a134c26d04d22e22321ca651d2a2172315c4c31a6618a668484588c4b10c4261828b1a6634dc684845f1bc6163477146218b56409a307c0dd01ca00922fdc17315650e8e27a83a2899b0df426645f785a62d922cec2d91e7109162b882448b1701ac7d9458585b23a022c1c4a91a5915ae1008d9e8ab70fec54643b9879a0ee22abc5f51fad154626281e68a6b13d429a4531823e310a297c02900bd05960b2821e8a5715d466e452988523eaa291c3731cbd147616a8b1c8a3716c42ce451985a2301a28bc4f11e6913762fa84dc8a1f011c6104307846e3e7a17fc2ff060d13862af8bf8896f12dc378865089b7130c7378ee31a6d133606b857f1bfd12ee2dc8f18896b341422d448b8bea0b646b3447f89da352a23cc57f1a610e3e6a68429071d104e06a84a902b910362bd83bb06960fba124c07109562f0c12443a38b1a34442b5857917890e8605f8292853f15cc7ef423b853e08ec57843958856353425e8d01186a116408e84d8871f3d8c26d43899fb20cba1c3c45b016a23ea0e5c22703950e0e1448298821f2dc45a9810f15710df62bb8dfe86f716dc1b4c5af18e90d9e17882a086cb0b7c15c424f8aea093a1b1c5ef05a23f02198c4c30862350218fc3f508190c561fa8d9285df05d40ca42bd8bea32fa15ac3510a250a862f78315014a0c4a14fc06f04762d3c11e8b5484ff01bc11b8b0c84df0bcc2f3426b808e010c0b74235844a05244938ede845b34fc614421f816e053210cc5691c0e096a106c577188d082e0118228840b00f403241ef8af20894169825a83db16cc5e841eb86b2112a0f4c2db02d5079e6f78a5083c7008400e80e8838b071406880d31009071642380cf1291070642e80cf12b506d63dd87bd08c61f020d9cd8f079105ee5538ab0820315cc41c40ff869e113207ec57d0a2103e62bc82250ad1009e6f08349004a13f41138011877e337a007c57f131500361fb81850df9002e16c8316800f002c56b8027159e001c6188ad504d6406a005cadd004e003c005800704da2b7c1308adb060604bc155400b800e029456d825f15b20994576826115ae024c0078a7f0016402c305400b814a2b6c0058ae3000e098456b8cf91fdd002e003825f15b209945768261177e2b5a003c027001e29fc003800b001a36341fb83f901f22ba45768ad7056a07b2005c0fd15b6003c53f820100162b5a006c007001e03f4055800d15ca2b4c0088ae3004e2b3c53f817b15ae0404305863118a206cc20d821901fe2bb20d9cd5d0a2a3fec07d400d804e2b3c00783ff07fa0032080cad302f62b5c0138acf001e29fc08780fd01562b6c003801115c6016c080800515c22f5c28a902b1f4505ee7f78027159e003c53f810f01fa2b6c7c7860b0c2619a433f817b15b2326c0da8ade82f7184c33f860b0d8a03f456d80070022))) (q (q (ReplayFast.packedGroup 6 0x14ce7b68228874714cc29a8bf307451d461128f0b01f1009e01383591bc102260448dd90086093a2b3c567058a3dfa2b3c577077e17842b3472f9a823a142d3872e8e5b1cb42e38a128e5f0efc0088cfb09291cb6397872d0862130c6998e6f09220cb41b7858d0e2a35bc2f4474d886e3ddc0124745994616b23a1c29101d11cf62c68d288e6712fc6ba472d8b921cb4503472f8b92281a396c4c31d921cb22f1c58d0bc51cb62e589a68e4f15e42ec47258986116238ac4f50b1a3a2c2b2470d8b922f22382c2c5029d0ba614380c9184d078614681e105d20a8a37fc0cf184d1bde59c8a9503fa2cda36fc11902262c6a11dca85022608ea364c3f506c11b0e23b83c28d7f15f45e746a785c2358c5db46a58b923aba036c28700d91a8e16d80870afe0972350c5711b9d1a6617082fa8d2b163429c467d844e0b3a220c049088119ee2d682c71f250d9e16883668ce716d42db88728a6f16a42d58e010a6d198e1a88f0c856b073415a45a38a360a5c2cf85a31aad19762a383530b7e174c6b046599e423ae2327c929088a143a0dcc4f30372143231cc2e11e3236f4133463387a21c3a0aacafd1582056c0aa8af48c5b29947678a428c2f05a406b81508c0f3a1c17946018b5a17e62448bc08b13104c7f383f904ca16222c3c2d30591153e13c890c8a9b0fcc1e8840b18f201da25cc60f089510e60a98e56886f10e421b8024895f26844f882e11389108e42c856f1079104e1fc841081df39ac0778510835306a405543fd8af213f4111856487e3044c65d43cf85a6089462f43658b6612a406a8e4085c71a8c41e84a514590ae60348c3884fb0b0c6f5426d89f613f430741d3838a1dc406a878e82570fe4649405b8056045402d412985062e9a093c06b04be318a092c51b052d048e2f782f1001503ce1128f52819b04e4079408d97960ed430040399ce60d442a44037806e0b6c046885d0d7e00dc32c808d05c60ae41698039138203342a780c90c650336529813b01aa12ba01cc0370cb2023452d8039027600dc0468bdc80730ae406680d505c6063c35f803705b619640468f0f0b660b4c209864b0c8e193c60186df0dd2319c6e481230b9217444b1838300723492091cea11379033601b808d05a6033409181250f5a11bc57f89a8824b0b4c0468037057204941438962824b35340648429088e1964169808d006e0b8c0c786bf05b63c3c15c829712c61a2c75a864d04e20f3a091c08d006e196452d82b905c604ec0c785d501e60b7c2f384ad1cb21b0a066c037149a023617182b904fa1afc32c82db05a60b5c2ea85d7046609b4420836507fa023406689b50baa0b5c16982db0cb21afc13e82b905c609b41b283fd011a08cc42085d7019a063c09d8606819b063c36c80d5084203340c785c90b66074c345868d0c9a1b842e881630826110c037813908c20ce401a83dd0b8201dc6db861b0c6a095c09281af024e048c0958a8a824b0fc4092812102522a8a092cb15024a2a3a1f8c0eb0f462a3c13bc0a307e1074e06a8dc912c103360c78107019e06bc07582ab165d02361fe82e305b61754169827d04da0ae42df853b108e204c3f28857103a0b8421082870b9216cc2dc8b6703ca1a4434a86930d0a1a6c38a87030d563ba414b81d31cfe2edc27384e509c60be40668d7104ee19b433985f90d4a023402985870a410ff632c82db109a175416982db04fa09b432c8a3b06ca0b8c0c7865905a60ae44dd8ea10d0a1aa42a682fa86cb196435f82db0baa0b4c13e826d10820b8c15c823314a2175413689bf10a604ec1b28a3f13063cec34e889d0d262d9a1b2c13b0842035436c8ea103121a0c34586e90c9a1b8469184830b06110c1fe83d5006a01dc25c86f10c2d0b8e35f82d713d20b8c32c82d713c50b8e01b82e305ae27c2171c5d505ae0b4c16d827d05c609b44ed42e385ae0b6c15c82d3134620ac09d86d91d4213243a2868285730b5c49782d30d7e196415c892312a618b44a7426d8b7e10a4678826d141e33b2091c123035d09f601b827d12b60b5c01b827d13e21afc01b82db0cb209f478782e305a6175431c8423085219744e089bd031e17244b18dc91d6a1a2c13886630c9a1eb40b18d4d00de0d9422346638b661a3434285d10d52307c23782df1352179434b858d1d05197601b865904fa296c17186590d7e00dc13e86390a9e3a34591454f94a604ec257c9971b923044350403988421c34691844308c212bc2a783d300721b22211c6390d7e00dc16d865904fa3c3c171823317be175463886830d161ba4633864d084604ec52d44239e3e3a7416f8a531276108a31cc03704fa0b8c06a8e59149918ce6a68a448c0f181c4c4462d8276063c48c860785c21a6435045a585c21c122a6c2e113210b8e16d803710ba09f62ea8e7c806f00dc236854c80db16dc613403780da0b8c01b865905b608cc2a6827d04c216943038aff1011181e638868b0c9a2c8c57f896e8b4b00dc036854d04fa196416d846305c631c4345864d108e2c8c51d427d8d7e196416b82db104a153403682e3006e09f4242caff139109f623189d518e21a2c326868318ce1ba414485cb181e118c411813b1852349413e84c90909153635f82d713d201b401b82e318e21a0c63386bf0cb20b6c429854d027629422a6cf3b13290b962d78e3485c7) (ReplayFast.packedGroup 6 0x7160e981c50f89236e2b888da938315bc4e8498b9cde35747b849838ade25f2463c5710ade231a4c0c4a306f5203e271880e92ef10bc1108e1492bf11cc58b490989da242231cc5b50c7105061fb81408eb71d6c69e41d58a8a0752222c5451ba902ee22280ba8ea30b4c3a8475b89e22702310c2c10c4110b6216875a8e030b1438049478b6636b249dc04d1865040625581008257099409548e3806a339213fc27104fd23460bc8cea828305e40a048458af23f8a407c5b31de120361fa8cd4832f05e40cb47a18b962f823cbc57514651d5e17088d08d43007404280491e9118b62d6832b088a0d7a2fec5bb0c5913de4ca84a1131112fe52084a5108912c625884a90936203a258c981093e2032219c02106da10ca245c0cb06f5109e78e88e3095628aa203c2f110490f862458c17055d073e2e585c712bd032e0e7840707c212fc065893b1511073e27b84bf084e3b3427680cb080e14ec0e7870b1386035c6b5857d09623eec4a3897689ef12fc2138ecd07c2032c49d840705c5073e20384bf07c2032c49d84271d9a0cf42d785d10d1a101c25f83e1019624ec2138ecd067a13b429d88b5042a3ca451181cf08c62412213c4bf07c2032c49d84070a7d109624d898a880f0f8447580ca87c312fc57f8e910e810eae4c4846b0f3d0e9e47a8e431369073e2d788a303fe17443468ee91e5207347dd88f48197073c0658cf4856b260c23184710f2d073e0e78215097e29b415a853e85c707fc2318a610ade28b215ac741056a032c25f85af0a760eac19c88b5144613dc518870b0e562a5437081d115050ad625f8a450d2e0b8a065c0cb039f2bfc25f40cb897e032c20d8a44819712fc0658415042a12fc065841514fe12fc29d8a3f056a2a52065c4bf083628fc10a8a7f1462101c25f85af0a761ca454a868f039a0e9c54485b7050e258c7c08fd1050e28c42e8868d0e561b3c79280cb143e23d4524875700e2073c6ef86a107c20c841da84270bf90e9e2d787290d1e101c212833907320e9c3d08e1b0b6e0a1c0ef874106820a9c06480a7182528fe2e38a3e952b2a5451f485388c6214a54ac5af152a17443468ee915112a564ff8a8d88c63cca502ca05108a129c41d4a05895212ac50e483d907a2812544c99508c62622541c7f516c223d253fc4bf083612fc537c53b14462bfc29f4a6d9d9a14fa522ca45108e12945214a45894212a44294a3f9492118c5304215842a254a511cd6b03e2375209bc137016a04d2502ca1f0956211a4fbc047089927ce5828af715122d8a4c9c5cb0b8e21e24c1c79b08d6260a4c2cee3186a0eba4bcc99308c62612405c80b12f6129c4c1480b894612844bc46278862266c75d4433886623ea29bc80b094a12ac4bd44f78a760dac21885371dc213dc31349ab808e0092405c80b09462042471cf1d10a1225644a89790956203244ac4a9094e202a3edc89509521f6a27bc10309ed12fe25f853c8ebb040c48444bf897e14ec2768fbb0eba15f42858dbb1083193c6a644f98132096225fca4509f21d7425f853b144628fc27680d7108210ac4578fd912ee0a4c6168e751dc63dc2420c9ab1082281240dc9f9095620d225fc9f70a761d745118a3f09da13e425f881a89f3238c51189390eba288c39689f309f127de4718a230eba27cc29d8a3f102e24e439684f891c7288c4ba48dd93ee23742b788e293ef15c42b989f694a715fc2ec4a2394462916383875c8f4323344be8ddf102519662948cf1069a196225fc4bf0f4222bc13e8e6c947f13b44d14a2388da3aaa3e6c47308da1f32509c60f1a991d763ae8a010eba15044514a0b8af632b24e1c5cb0b8e270a26ec0eb000d130626084dc93e7284c2b888e4907b12a4253883c93ab069406b49c186963c324dec71712b126b6021804702e126ae2518499144926a62618de293470d5c786499f8bea2f323a0cfd30e82290a43fc42f10fd262e2538a24817702ec5054895912a12ac3ee47db894e1f6a29fc8b50a7e258e52e8463148d251e010801d185e15f44a348b5916a228a4aec8b10942228a4a5cbb910c522d623188b08a7b14f4448853f142114f62a0853d116918b6236862c928f14ec6ed8d390a1524ee1a98f14826724a40994923914a118c729491f8fd615cc417491d8a7636ec28585a709e612e22c8c5a90b221432484c4f10e21117e214845e915f10ac2d6488f806e096a335cfab0cd50d661ac8449088e0d243074359885a10bc3078359089921fe3078448849315cc12444e9893e13a2439c5ed1f9920c620d81a2903b10cc27b481b903a206c41848718d0a21be7848d4c8ac70f042b1486785b6217e043816c872b35241ca48578bea0694005484981aa309a245c1a50915210624e89f490730a4447d48258b1e1792411c42909ed207624f84ab13e5206e24e882e902f205c25584a513e9205e41984a3105d20562c685e89013202440a83d1079a2c3a40acbad07b22c42404cb1317660f545d747c79dd237240e680c90f8d1db61df876c9007283423887b68b4b0a242d247c79ad23bac351475985b61d623decc4308b11eee64f82548f7334140a682911e891eb627d84ea8f533a442318a0c834717b40d147a1897e3df448484948f2315fc5f5478585f2084c1388ddc8ef313d471f476d8aee06da3aece911d9d1d662bf808704b5)) (q (ReplayFast.packedGroup 6 0x197c1698a3e8cf316dc06585bd0e3a1a140af8a94854b057c01b866114c216dc15280cb0b7a1c742be815f12b23f740e686851b9203240da85bb18ee09c412e809701322862330c15f03be21621d3c3531c910a960ef815f105216dc0658959050e309c06480d51a9a27620efc15f0b6e032c0ef85bd0e3a1c8c34286af054a1f1c4ac42a58ae206d40af8c17054a0e9c51542a582be298415281b508c6305c0ff42a582be06d460b82a51482129c065837b0efa293a1d3c46314390a9625181b5182e057c2db80cb08c60da42e58a39113e26ca0efc9ed02bf3a440ef82a502be0e9c0ef815f054a3c5c2db85c701962a3433043a79e2e16dc06585c713fe19820efc571054a3c5c0af81df01ae0e9a330ca4506d10e9e2db80cb0b7a1c7434d83a708c626fc721890482bf1a64152803703be032c5058f170afe00dc0af8679042a16dc2de87230d5e1c7434d86851fba37240e68ee70cc119e62db85bd0e461abc33c88470d0226d20afc15f1e2e192610a85b70b7a1c743428f2510a5057e78b80370afe16dc2de87230d5e1c743248a451486211c4a4818f1fba306463b81cd05be09c412e806f010a057c09c8e131eae16a41a58d728d33077c1528f17006e032c50585b70b7a1c8c357871d0d0a1f1c10a4681831e1a6233cc5b70b7a1c8c357871d0d3625144d8876b1fb9077e15280cb0d02077c78b88db0b8e16dc2de871d0d0a19e437f89da872b0e5467841df836a23ac0da8c170d02032c2db85bd0e3a1a143b08463125a077c46b47618b6e16f438e868511aa077c4954681854a032c78b86810b6e16f438e86850ec11a061528681006e282a340c2a51e2e032c34085b70b7a1c74342892b050e309c77480c9039a2a0a340c46313d115c647581b4887b119c49c42a59d220a92171c28710910a962e380cb05c60a9421e8923106e0dea21ec4290b6e032c2de871d0d0a1e04518837a854b0b8c2db81b50196035c60b87710b7a1c7434d8571054a1da421e88e8854b23c472182a48ae316dc2de871d0d36118c3bf88e7087b390c34042e3887a171c0658571106e0b8c1bd45718b6e032c2de871d0d0a10f42e384290f020dec2b78a2d0b8e15c406585b70b7a1c74342843d08521e041bd856f0ada00dc2dd846d0f0e24cc4178fdd18ee063c1568889039a09c4519809904b91e1e6a880c91b921c5a2b8c43d104216dc0658570887b06d460b85c70b6e032c2de871d0e361a143c3878908ce1da44fa893d14463724514843d101d1e262db80cb0b7a1c7c2d78a1b0ade1a943be8a368f0f032c0da8c170b6e16f438e85c70b5e118c3be833f03fe1c223bfc5c70ade26023b8c1b5182e16dc06585c70b7a1dc438e8463147a1dfa3c0cf030ff91da62e387688eff16bc3848463094e27323becf711dc639ba3b8c5c713ae272c2b784a306d11dae0e68ee68ed315bc253837a8ec7025c050825c8a27038c16985130c1d1d86415892f1e4a276a3abcfe106b11bfe58387fb1e521f6233cc8bf0fd23c9446a45718b8e27041b44513851e088421fc21f059d0a362bd8b690a25077e794888083a7376c07e41b5836a074c3ce847308d625cc57f898683a706d43e9846b036a29240da85b7019610a422482e912b106d60da83ab036a077c2e380cb1e2e1e542b78f170f2a10a46a68aff0f0e03243c982e508da12743cd81d30f31077e0da83ab036a11cc238870715fe25c20dac5c7019616dc0da81df051a10fc2de871d0cf215c43b846798b6e032c2de871d0d0a1d843bf8f250ef912162db85c706d110fe14681df036a1ebc74885b7019616f438e869b0b761e0406b8e430f490a3606581b503be0a343ab8e910b6e16f439186af08d611c44788843031631ec44e428d81961d5c0da81df08d611c41468e91054b035c4d841df83be16dc06585bd0e3a1a146a680c91b921e3a0efc1b5019611cc2388485051a1c1c2db80cb0b7a1c742d78f1715fe26944fa80d713be20ca0dac1b50196077c152878f0b6e16f438e8685050e3f746e481cd0afa10fc79287c4887f16ec3b4876b041210f44ee876e854b16dc06585af0b7a1c74152876313be3c5c3c442a58b6e032c33c41df9d2211c423581b50b6e032c152884303be2512152c5b7019616f438e868510c1077e14386fe836b032c3d782a503be29b40da878b08c61e320dac5b70b7a1c8c357871d0d0a171c2dd8dc90f8e06d42b7837b087e128c3e141df8b6e032c2de87230d5e1c6c347871d0d361a1438f85af0f1e0b6c1438ee91b921f1c0e680c9089211346aa857d06ba3b9c0ef87a30f4e161e2b786a483bf10bc2d589770442077c76385868cf321c42de42a58afa0b6c3d785b7019616f438f871d0d0a1c8c357886f051a32b4238846b0b5e25144d887c70cf215bc352889f146d0a362db85bd0e361a3c14682e1054a0444697486f8b6e032c2de871d0d0a0b6c2be8cad10c311c42398aff10de24da3d7c7af0eaf11ac4ed848588e61212302cee9019621843028f290ead218643086a710f12a56437895890e321c438e4883806e3732302c5b71dd218140fd8f649103220c2318880950735a453fc0a50d45288e2a28a2294db0b6c51fc57d19591dc63e28b070ee1096e118825a94672dbc13881fb04aa3e145b84a1f97da352c4e8c0e701be34e23decaab18b2003a0e9c4bd0f79) (ReplayFast.packedGroup 6 0x252221bc99508da25d2045c95308da24e2008c5bb011a022c2b182ad049e39cc2ba8351006e1d8c1a584ef1c660d5c0088a0b043200944948549036e0fa412e80a513fa04f2008c3bf0022088c01284371816125a2b1c08d01162114315808d049e39cc2b1839b011613bc3d387d38446376c39ac4351405158e046808b108a18ac046808b108a1cd229cc42b09de3a942ba87fb0b1a1e7429c82230ac6030c69947359ce616ec2a4847f8aea13bc3f6408b811a022c739869908fe189e3fd8431098614e440a82c10c4d11fe04687d3011611fc73985450b1a1cd421247d38116023473986990d2b13bc339c5270d290c0e147830285bb07447ee408b8fa619cc046824f0aea022c1a8834b06b63d3416e8cad0849022e3e9808a8fb727e42368a2c8ce7023412788290fb60d4433947db9052022e04586739d221092045c08d049e3764739881d0b760dc41d482ad0d320a0c40887db0fb219cc1b48a7d14f229d453d808b14d520a604684ef1ea12086482846d11c9022e11e808a8fa70234739824f0b761f4a293c52717e6350a118c2310f750c0e7398699039508ae11583030591207629d8e7301952046739824f07520a0c3da48019bf2212a3ffc0a9091e003a10cc22304311ff648284a111e9153e2a788ba8ff716347a947cb8f960ed43e0445997763b2c22c47f980e224322a7c54f13e114e627a858d0a6a2f8c29c47f393a627bc1da89e48e2b0d2c14640c78e2a20542c680c68c4f3e4c38a448b9ee2130c313433f94620cfc2458a888fdf13d42bc87ed8b1a1e740db8bf30a711fa63cd83688917270c245479d8b1a3e147e5879c85770aec69187e384261f7e1d98cd08fbb23342b9897c841b0efc7bf84950b4e176c10640398072093a0dcc57503ea1a640dc47d990c615cc44b47d386a615220efc1df093e12a444d47cf8a7614ac06547c78f4624323e2c57909ea178c30081b6887f089421f47c3886216b23dfc85d094a29921f7cdf907dd1ec61ad85108f5f365c2b447a79cee0c9c66846279dc6189a3d2cafb1652001a3d1c5731469075e01681d68ac7328c2b1802487770eec254849b10991e663cc84a9093e23ba3cec4f50b1a2f142b282f31e8d1e6e2da85b712f11e663f6849b0fdd1e4e4df84a113690f8e1f18a510936290a0c5c18b0f26064442a4795994622ba3c9c7b1031620b23c3ca1513f60ed450447738f0e1dca3c6cb7d02222d7a3c5c4bd0e99082e27d820b0efd1e261148cde831706340c589ea8f0f1f3c0c787b08f03046c5be477f877a337a337c66f0fad1dc63ca81e50f7d1dbe5f88edb11f51da60388a5e82ab055454045378a6e22e23abc4f50ead1d861c68a808dff07943b74377950e2a041bb8afb000e1bfc0ab8b268eaf3adc40e80248e7f2d0c5a3837716911c967158aa08e372d2c6ca8b448dff2cc41bb8b328d9713d47a841fd952207ec549415582aa07f44f946999f0a398c7a9468182262d4a33ccabd06ea2aea330c24f18b23342302c605157e0e345cf460587260e1455d45fd8bfa2afc1bc8abc8bfb0e041c98ba08b330e341c08bab040e2e1a2b8c357083914de44c83b5115912fe2a18bda8813102451a442788523534678839b070d109676785fd14010eee51d849f108d0e9e21288ec854b0a94400849b0ffd0a96254849f1285077e3ef849b0fb906d6813875882bf3dc469983bb028a0092046c15f133a3a44046410197da352c06e80e51a7102360808f1702be06d4152808d0203057c544408d819606d40af8c170b8e109c46383690b320e9c0ef80c91aaa35442268339011a25ac236897a811b171c2d7808d1022232c4c683b50201077e2d7872b0c9a0b9448a89130ff2077c45e4427819606d40af8c17097e109c4bd846d1aa225aa213cd550b8e16bc2b7872b06d2109c36785991aa2113419c808d102226341da8efd111502362e385af0ade1cac367846d011a25ba25fc5c70192260c213c36905ca16d448a891708da288c48843a78b8e25a44b3890f08da15bc172896501923542152c80b182e14da0efc18f1df5057e0af895901963f740ef81d10b6e0a1c61383a70cf21f8c06a88a083bf057c4ac8287019616dc0ef8c2701920e9c3f980d505490e9e2b883a702be077c4ac85b7019616f438e86850e461abc38d868f0d36181446c8f2911090e9e0af81df12b216dc06585bd0e3a1a1477481cd050e309c06480d7074e109c5f684bf1e4a118c42843a782be077c4ac85b7019616f438f8287184e032438e86cb0d0a3ba40e680d70cc21a041d38f290ae608fc34c8bed0fc63c9463b8a408d33032c4528c7710750e9e2b6890308c623cc5f683a708da2372340c15f03be25642db80cb0b7a0a1c61380c90e3a1a1406b837b0d023ca434c86ff02be077c4ac85b7019616f438e8685050e309c064837b0d023ca43f146ff9e4a228234cc5b702be032c2de871d0d0a25640ef8287184e03241bd86811e521724454815f12b20a1c06585b71e0a309a340c9030e7e118c6aa88f28cc316bc46c89e71052118c25289d917da273c6a786a500e227846a98d510672298c4e342a59a9a23ca0efc2a503be057c2db81b50196256414387571d82309a32fc4310e490a962db80cb0b7a1c7434281df02be25641528679140a198479281ff0b6e032c2de871d0d0a25646e485af1b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x10040098e4c821b209c380810d022e2a8a380c8271b8a2a3a37fc6ff16b22d6c579834316ad1bfe0888b7716062dcc1a18b748d671bfc3b246738e4204640868aa882e302940b8466197da0042324cb9108022e5a31cc5d90b0e111a1bac7a506ea2a1a313c447069a183a2fbcd6b004a076c3ad45f586ba3b5a2ecc57d09e6076428845878b4e3a942174585837e12e22b3c87f085e0d3422345638aea267a146c357051914e660281628a4f23dc06a87f6870727a425089da84ab15e42938383039a097412a806f0426058c69582b68a4f1a0c3458c670c9a0adc0b1821300de317a28dc73f0e4910b60f1842c89bf039c220844a89af29942518a34877b0ef4425440994ca102450b44b983921eea13bc09704ed129e1108fae890b088c3ac420d8aee0b542ec8147041911fe4cd874c887b105c61544379f923e1429a441590e61e3a1f0c08103dd0d5614281cd06a90d3e20a834f09ae111c26f8fc301320faa1d8c4f50b1a3f241b58fc487571ac46594313877e03e43a885a706250e6e010814c83970a3c0e543559a4e309435941cb89fa072a1a3c3571ef10cfe27d877e857f0afc38042418b9e090218bc4ed0eb90c4e2b3872e860717dc2f342e9850e0a2443642b5834e0c5a005c2d90016370c18941a98836018c0d441cf8ae628920cec4290971048e2d389d10895031e49480ee8023031c0ce85bb0022048c04683e115fe10da0cec123018e093c0ce8353086d067638381238022048c04682d9033a17bc6e6419d9d22031c40580110246023440e85bb1462035c0e787e909da237c15a8eb1041215141b5873502a206741d88fb0833f0d541a3851c8247031c544881d0022031c2ba819f131225f46f78961094e172c1b4897f0fb9031e09180c7053f0dec04640c78b7600440918927018e13bc2be824f05b60a7c10c8e730fde0c0c2a440c7849e39cc73784c31a66031c6d3429f86f6048e008829f1d22048c40e85b71462035c4c9836905c722c42518896853f048c2db881d05c60a7a172c22714410b8e1278e730b761a6431382e50a910a7e2d787d90b7a1c7c45586a5112d067e16a8cac824700440cf8123053e0b8c19f881d05d20eac1a985b70b7a1c7c1cd847108da108e60b87b685d316dc21182e91aa1108e2db882b10410eae07e89d11c9d0e6e2d78a6114a2161c516433f8246067c2db881d05d23552171c011053e02341d58122853f16ec0918e73049e0d4c2a484ef0d3219cc2dd801102460b8c1278353085630542b14123853e02341bd8122853f0a7c091857d00220b6c2dd8e73049e13bc10c8a6d067e0ab43a084251bb60ea40818a4a867f15f42c243039bb60e6c39a429f824615f414f8beb01190a7e091829f1ce6093c21282e5873639ba14fca6d0021048e1728303053e048c19f430380220a7c480808c85cb0a7c3be412380220a7c046812301ad0a7e2dd8e73049e1a64172829f055a0a0c40887b517fe34d401f82290cc10b962dd801105ca093c2778303084a0d54194c3471d710b962778e730d32093c2ba899f055a0a0c40887b517fe34d401f80a3012e027c012866109be0ca42ea867b02d9067e172819f0846022e57f808a8847004404683ab8b760f82172c19f103a0b92091c1a50bea359409142e592b21c5c2e385b7127e25242538368833f00442dd8e73049e0a7c0cf83530a920b94493853908fd0b9612783530b76004473986990506305c39642e39ce6093c1a985490aea1cca0cfc5bb053e0ab473986990aea00440cf894908c624d449682091022254449386391241067e2ba801112fe16ec00882ad1ce61a641278811050615245ff8d350e5a1ed40cf803f0146025c26f8da90f162e0408f8526853f00442ba82d903ff17bc2ec41ab918215cc49f4011853e00440ff898908c626544c48467075606ac4ba41ff853e20f4172881d05c629240ff848485c716dc172881d05c616f438e868508463c944de42e3853e0b8c21e82e30022192423581ab0f1d0b8e14f82e5107a146c40e82e28dc71084371451b8a3621620d5c1ab08363942324c29f103a1922171c5b705c51f162618ec88a37207424242e58fa62074127829f112a24644c48e730f8a15144cc85b51026035419c82e50fda21143ee42e585ca146c78846e381aa1b8c79247d38b6e093c73987c5073615d4277829f002220742de871d0d0a1f6c10a82870fe23cdc3fa82d70fa61eea3edc81d0b6e16f438e86850aea0a7c00887db050e1fc479b8be90fe91f6e14f883d103a16dc73987c50a8a1a642ba801112ae21a40f28be9127e201404488c10ae601c453883688f8b1f1414f897508ce2622399c58d036e1ccc70247c5853e10942dd8e730a92093c14f8bff1a6a00442fa87db108a0a4c3e247db8fb620742db85bd0e3a1a1414f87f11e521fd647a8f250fe91fc64518f250fc91f6e14f843c8e5b0abc72d87b4853f2bfc14f801106f715f45f5429f8e0e20743f8846d12ea11b440b872d0b5e16dc1bd85bd123e1c74472829f0fb51fc63838803103a022c4ca85b70b7a1c743428f2910521fc2415cdaf1e511fc63f8846d0e5a205c1bd88c48fe31fc446588e9095616dc71b837b019217246aa88f890531f74794890490071c1c458846d11211fb66138e37051225823e6c57d04b9149e293845a8ac71f34401443d887a) (q (ReplayFast.packedGroup 6 0x2daa039c60d0c32182c35c827903122e6c0518ab9013a2c2c01480a716e202a45c583c9026a2e4413d83cb01ee0e7c1d28b8f1ece2e5c1d78073189a0c1c119821c875f054c0ab8b6b016e395a1cfc60d0c3231b455c804d075e26145e9855f1712049c183864902ae12345b5427b9b6e00cc1198237043b2dfc09bc4e1171104d60c48b9b0146029c054832d026e357473385c30a5a0e2c4948893026a09ec22984190a1e004209bc32d0c2619fc30686190c1619a40c48b9b01462ae40538b71013a2c2c0548b8b073e106c20b838b130a3cc42a58b8904be0c1c11b8f9502a6055c10e82f50ebe2dac159813702950f260518ab9013a2c2c0548b93192a2e4407b839f07320e2c6f68b8e84f72dc409a888d08aa13245cb427981462ae4053811b16e1062613c8b8f01522e2c13280a31572013404e8b0b0052019c0538b71071a38343058189172e10140bc86fc831302a4051809d1616029c5b88279171e2ae4014838d1c1a062430886550c1a1864636811b009a2e2c13d8b6b02ae05cc471830700ea01cc0c98e0317262e241e5823305ee100c2fc8d9717f22e345c882c10ac2156419686c717ca142a13dc60d0c32182c13c8b8f01522e2c13280a31572013404e8b0b0052019c0538b7104f63fe437e8b8d02ea2d4c05e838307aa2e4c2468f55186e054c18382c517110e0e03b8075046e054c6cc8b8884f702a4051809d1616029c5b88279171e0624306861908060ffc5c88b93065a37dc4a683cb082e391c6ae8b3b089e14d429289290a1d0626309867f0c1a18646368b8b04ca2ae402687b516fe38640198c4d047a2cec1ea815302ae09ec5c98b6b031202dc7018e57080a2e5a13cc0a9171609940518ab9009a0274585802900ce029c5b882791722100c1c08e0d0c16183430986b90dfa186433f817902e605d45cb8b6b16a60e0c5bf8c4d047a06243da827a870702f405180a719fe02f42288361063a143a19ece47167509e61cc80a9171609940518ab9013a2c2c0148067014e2dc408d827908aa2d4c19e83ff17260f9c5e984bd08390cf60ba8325127639543da80ad0e0235da13cc0a31572029c5b8811b01522e2c132804d013a2c2c0338b97099210140bc8cc5012a054c0ab847708b22daa08acb711572043c08a824598862cea110c6d10c6d085e27b822107c6091410b840d0c1209e44ae4245848a0cf44ac424587c60cf41e48221048a0e0a1f1ca45044208cc19e80d70f250cf619e833107c50ef62f584cc848b0ef4122895c881b0e0c1e4c33d05da29121deca4909422982110c33d0ffa003c52240cd85c203320a2c1cd10390316751895a801f03146ee875905b6003c42f81db1ad202dc0ec80a90f7903160078d6905b6217c05b8087018a1d6c1a5840d109637e41638d7a818b003c6b482db10be02dc0a280c51ba634e407e834b004a08840a840c58d460b6c007885f1ad202dc0a281470ffe409a007c00f018a05142778928828b05142778e330eb61214012414586960ef2062c58105b6021c0b7800f09de14e40628c0a801f021c16d800f195616041e480a70b3635ac2fb8145133605bc2ef80a5017218fc6ee459b9556141c53f45818afa0d2c7ae400f814e003a29cc75b14fd148675086830dd2319c69187e31a490ade2e982db00fa3f5459240cd819a032463886830d0a319c3548785056d033604382db1ad205bc0c380cc8a3f16c42d144e7894a033c6e5818d0a71139610987df090d12ee24683c28847006c7d043fb935a07721b4c5bb0e2a004218cc1a510ae35b47ce42ed85b208462f78caa81ef3a4407b4017802e285c29d80cb0aea36ec1088e7281ef283400b8a17084a005c50b80f7106a11c421142a786b6093c6e942a38af634e4459851c81ef03dc49c420f8ba2166c1b440f7802e285c1078011039a03dc7ee897481ef005c50b820f002203dc29d8017142e032c2ba8dbb042314ac277884081ef005c50b8153041e206c5008463141a084429d80cb12ea13bc2ba852b1ab60ce468080f68423005c50b820f0022073406a829b0d1a1c8c2318a0d1bde16f2107c017142e3c5c3d48a0083c33f842c38f1a81ef1b8c50340f5885233c4224834d00af0dbc1c34017927217ac2df85eb03c2269c25d89c905e217942c0836705521edc44889750eaa1d4c29d85431422005c1fd88e4802f07942dc82871e52074428f86890d06139427386670d1e083c10882a7054609cc02b80f701ea0bb418c8016897725d425d88e51d1e14ec2a18a111122079417544bb83c2269c2f5857d1a610fee181882485d73ca413c8c7283c325d47478543142214ec4488e91141a24e42f581e10f6e357c4e48b6705c21a443498ac30d0a1a6c35588e5189e15f401b876a83c316e40f287550ea61d7434486830e061ba434784bb03c20b7c17585e50bce160425684c30a4218bc50385a1093212047ac83fb0c051d7652c8c7111ca033c35f88348607249c181424584f207441228ca114b11d6e0ed81d900490e860de83a08ea316b40df80c31ee51d3628085ac8e7f02d4195850e8e6739840b443a98752396a397cacb08fa2ab2396c0c91f9d1c962bd8ea88e430c4c27782251c660cfc7a68d45177616b238bcc3108891c0622781be880324a46c54135826a05ec3bb437387e60f3464c431f86e60c7a009c6310d72) (ReplayFast.packedGroup 6 0xebc10f8b9308ee0fcc1d583b6817b025c5858073172a049c5c783d9017a2e4404f8b71099e00bc0c48ccf0c3a187c32a86db081602446658137822211545a94127817a2e440c4839d01ed02f604b8b0b013e2dc40178073172a02f45c7803f024e0f2c1e88b93064e17e47a08e05097611dc5b5815702e604dc09f80ad0e8904de68a8644824f01cc5ca83f5013e2dc40178189101a1b543698c610d7a1864663805b812e2c2c04f8b711c8e2cec03a805b02a6055c23b80c1843e2daa05ec09f16e2025c5858073172a0f64708880c812b01cc5ca8e11063d00ce5c58b7f03ae31fc019405d9f362e4a02dce4700ea156c183402f80e62e545cb84c7005d014e0c48073172a361c04a402f80e62e545cb83f70312016c5c8802f161603045b8809f014a2ae45c58029002a2e4c1e882790a9a09cc7054015813e2ae401480a5171601740398b9507ee062400a840b1c161b4c3da86190e1e08cc11b8136802b02945c5809f1572019c0298073172a0fdc0c483cb07b20a745c78b89064e097c1e2854b002a19b462d867118da188c6fd8f8d02fe2d4c0838e6116d5005611b825f00a6086c6b881b1002a2dfc7b98e5d024e05fc0c18b6b017a2d4a060c06700a601cc5ca8189207a01740398b9507ee062410e8ab901422e2c131825f171a2e2402f86d50da6318430c80c11eb22e4a060c073172a157c14e803316fe06ec5fc80c104660b141908078853b0f2c1ec8f31064e2e3a10ec17900e62e541fb818902821b54379840b07960f441ec8b93171e40c47024141805206246368e0c80bb2e6c02e8b8b014a2dc40c48073172a1c6436886f102810176033805300e62e541fb818904ca104c81e86d50da22dc463686fd0572027c0c18b6b15722d4c81f8f8c805f016c5c88b9700ba2e4c1918097157201cc5ca8b97031200bc10e8b8e805f00bc1b983cd0daa1ad41a2421d97260c8c04c8b7102f2026c5c5805300e62e541fb8189043a2e2472e8126843b2e4c04d809700e62e5410e81d704a22fe4283879683af2ae43da81d716fd08761918073172a0fdc0c48e2880bb02645b8817901362e2c0298073172a0fdc0c4805d0c16185463686b90db6049c10e840b08262e2418e83cb1e622e6a02ec073172a0fdc0c4805d082108760c48073172a0fdc1b0405d81322dc40298073172a0fdc0c486d50da2318402e8e7911a1017604d8b8b04ca097c5cd8b890abe01746fc83c480bb026c5c5825f171209945cd8097157201cc14e8b9480b701cc5ca8b9707ee017402d8b93065a0874585809701362ae45c5826504be017c5cd8b890daa3cc4636829d81020fa42708b8f0f6a0a7210ecb9700e62e541fb821d0c3e1b6c02f421d972e017402d8b93065a087455c80a1013e2e2c5b8826504be2e6c5c48f310abe0f2c5f880331c8e2dfc59d8ea7037626aa10ec05b172601cc5ca83f7067a2e2c052821c867b0cb40c4826504be017c5cd8b890daa3cc463683cb0a5e09cc387421d80b62e4c0478073172a0fdc0c4821d0c16185437886db1f2d0c860ab8b6a843b2dc401481891c19016e0398b9507ee062402f86d50da631b435a86bd0c32016c5c5809b014a02845858b71157200a4706405b831201cc5ca826304ca097c5c68b9b1712016c58583d100662dfc0dd8321171e092c02580951572027c10e833d16e10c861db8ccf08ee11f40a9870516d50876192839d004a0dbc2968928812b15ac297405b84e2062404b809915722dc404a8b9907163ea402d8107048a043a04acb9b031201cc5ca824b171e00bc1e68321068901760398b95172e0fdc0068b0b012e026402f8ab916e201cc5ca81890236013436a86d118da2344001805c80bf06240398411172900360398b95172e0fdc0c48067001a2d4c0278183012900360338073172a2e5c1fb8189043a2dc404f80a515722e2c0268029073e0ae40068b6b171a0e0c671805e870702f455c8029171606240398b950ad640fc7c6860d0c2a186436d838308260e421cfc029031201cc5ca860b0da2017c20584130ad60e461ec83859736092c5c74279957200a40268b8b00ce01cc5ca83f703120f442a6840b1c1608cc11b86d10f6a2e2415c800d1b2e2dac1628b8c843b2e5c0bc806700e62e541fb818904f2025637e80950da211dc20583cb07a2087213cc187031201cc0268ab904f2018c26c873b022e14c459d427989b21d3a0c4c073172a0dc41c9838506f20e4455c8b8f17222e640508097013e0c941258b8b16162dc45cd84cf04ca0e7c5cb818902f22f9413c8453009e2d4a1cfc073172a0e4c55c80a117160de45c8839117320e145c7824b173609941fc809f16e2133c04b8b0b00ce11545a9804f022205d42078109198a0f44183cb3b04f70ebc5c9418980e62e541c28b8f07262ae401f837917220c941c88b99049606242f4427980e62e541fb8067081e02541e583d108ee08765f98b928213056c625810883133d343034073813a028c5858ab9005206245cd827900e6087402e407383122e6c0518ab900e608761c6839707022e3c5cc824b172101ce0c48b9b014e2dc4039817902ee2e5c0c9c5e1171904d622a8b9080e7184432a860d0c32182c31e827901462ae40538b71013a2c2c0548b8b00e62cec0ad8e191a26064c1838b7f04660bdc5c48d9703762e341598d6d194a))) (q (q (ReplayFast.packedGroup 6 0xbdc32a8199002b041c08a4013800a00340a9827d171a030c0a582c71712000c5cb818500e62e541fb8013171602940508b71157201340a08ff68027001400681530186052c1638b8900d609f45c6826900062e5c0c28073172a09c411b80131572027c5b884cb005a0bdc0ad81991676041c01d8742802701cc5ca8003172e0fdc00285a90b56062402a804d0052323c362865b0f6a2e4c1ec8751171d00360398b9500062e5c263802b16e2029404f80131616000c5cb8033011e003413c8b91002a2e4a019c073172a06240018b9707ee12cc37a86d7082100ae0398b9500062e5c1fb8005099605e40158b5309661be432b8111032900be1ec8747199d00b60018b9702f201cc5ca84cb07ee12da009c073172a000c5cb83f7000a02645b884cb002600ae05f8179020a12cc08386f90cae0652009c073172a000c5cb809916e2132c04b8ab903122d4c08782ef0ca6194432b8c6d00261b6c779802b1722104c1c24009800a16a42d58233046e00ca001c00500e62e540018b8f001200bc55c8ef70c16184430a86b90c621ac432a86db1ec22e4422a8b53005a095c5c68b6b015e06040618b3b007e2dc40b28477091a0edc5c9403f899e329c1b981531cae2e4a017c00900062e3c0c48073172a028404b809f005e2e2c5858b711722019c1ec845516a6133c0278175021204ac59d8b9b007600fc30d861d0c6a1b9432a825708ea0bbc5b5843b02a63a5a01fc073172a333c67e815302ae08cc11b8b6b17120afc07840098012027c5b8802f026e2e42017c003171e025c585803500e62e541ec8f610d761af430c805a8013041c0028009017e0412004c003171e01cc5ca8ab900122e44087809916160f6404a400988aa1a02001c073172a000c049809107f20fd41f98b9b17222e4c125845516a6002401f8ab90d0200ba01fcb8d0312028404f839d17160c445b882f7139100be00285a90b56062455c802f16e202640528b0b17160e2c01483f11c4a02cc119823716d600ce33d8b88805f2ae40398b95099e00ac30586110c62195407d8257194e02b421c8b6a80572ae40c48f8d00c22c2c04d838a801301cc5ca800307f217845cd4003800600ac55c813f001100ae00285ab031201cc5ca80a1013e2e2c5b884cf0056116c192839d06de14542f08589173500ae04f8b71012e2c2c0508b8b007e00142d5818900e62e5405f845511f62e44031811f1676056c0188d1b17260c9c62c8ebd038e09fc12988e103461faa004c003000a06240398b95157200245b884cf005e2d4c05f845519fe2e440248d070caa1b9c23a843b006605cc01540339982332a017c073172a00245b8802d0c761b6c31b402d805a0012004c005031202645858f8d0c161ae4318800916a600b612b802b9b022daa004c0050b5206240398b95017e11540828b91034e1b247ac82f30bc20c745c982c11cde06ca001c0050b5216ac0c48073172a2e340018b0b00122dc404f80a515722e2c131802b02fa06045b58b5308aa2e4481f8f8d0c161ae43648f59063a2e4c25d8751079600ca015cab900522e2c0338189191e15ac28387b480132e340c38009157202841888009157202845c582f704c605dc0018b0b031201cc5ca84cf0056041c08b81111676310c5a9402b80ce31243a5874903521ce2004c17700062c2c0338005031201cc5ca804d0052133c08d80091c1a182c30886310dfa195413482e70bf6329c6ce8b6b02a62d4c1638d08800706240398b95012e026c04c8ab917162dc417b81770012000c02f4009899e046c6378e0c800b01cc5ca802f00a62c2c02e8b8f000a0fe41fa83f317362e445c9844f07d237c2002c053161602f455c809916e2046c0398b95099e2adc02e8b8f00a62c2c04c8b71017a2ae40178073172a0014015802d16762dfc0048b9b024e2e4418a8b5308a21cfa093c05d171e014c585809916e2026c05e8ab9005e062422a824b16a60e2c0ba83f0801300140048003017a2ae40298b0b01322dc408d8073172a133c04d8b8b005e062413284131caa1b545a98c6108aa0d845c8405f809a3fe4110405d817a2ae40298b0b01322dc408d8073172a133c04d8b8b005e062477986110c2a195436d84131736017c048819905ee064a029c0bd157200bc0398b9500a62e3c02e8681068604d202ec053171e049c02e8b71014a2e2c05e8ab9031201cc5ca8f8d1b6e182c30a8233047a08dc35886db16fe2e245de8bf91736152c2af83b91725014e093805d16e202945c580bd157206240398b9503063e346db8615046608f411b86db16fe2e245de8bf91736141c2af805307e62e4a0c1c127005e01745b880a5017a2ae40398b950d02046459d80b508aa1144195850f00662e42093c05d16e202945c580bd157206240398b9507960f441ec8b93171e3d042a5812717360fe413281831f1a080c3054183817a2ae409fc1070d0204641224127879600bc0398b9507a22e4c2fc8df080bb02f455c8029005e06240398b95099e383408d860d0c22185430c86550db617ec5b58127171e04fc1e583d100b904fe0c48073172a391c03a840b16760fcc13d4127817a2ae401481891c1a185436d860d0c3201cc5ca84cf005e0f6466783731c8e0c1a05ec02f031201cc5ca8097013e2c2c5b884cf024e2e3c1ec80bd02a6056c0ab8b3b16d6) (ReplayFast.packedGroup 6 0x4e40b186fb0d061ba401380b3112e00c41eb83db09a212b473488ab027611ec19d887a8063225c0e68c030d1a21a400987e51d2222c425285b30ba21a943d085c7115621ec01888b681671e44013c0130fca3a4445884a502460324443818f004e15b406080b3116e252c7b782d3019a3a740b1813900de04dc34286a905fa0bec13882df04ba384c02381d9068e0422066c869024603243258c03024d02ce01385cd002621a444380b30ef63a4445887e5031e129409180c901c609b406688630fb2251c0b18d4b1d7e192a066c0c11d2222c400987e5110e063c43484a50246032416980cd087e0a1443a82971d6a1a2c138864d1dda0f3a071c1230026009c2b684ef018d033618980788183004c43488871d2222c43f2818f0246032443d8c710d0a1aa417d82e110e9009e74888b110d2004c3f284a50246032401386ed10f5009e74888b100261f9409180c910d2129401388b70b8e0302013c86900261f9409180c91d2222c4443818f094a3c4c0b1806f1d3a04e4066802710c60b4c1128d4503de0b3414281cd1751009e091801310d2221c059877b01ba01bc74888b10fca063c25280c900e2251c44b85c9004e22aa066c86900261f9409180c91d2222c4443818f094a3c4c0b1806f1d3a04e4451851f067203344318071128e225c2e48de1115503366a2810903dd004e07180cd10f6004c3ec8f6f124e22da071c87510d2048c0648dc91806033443d8013112e16cc352889f1155033643a80131d220b8c09180c910d20a242e580cd1162221c6078f6f116e13bc3ec82db18e21a14354868318ce15b415985a51dce2edc3bd804703b2084c06d8293004a37e42b440cd9d22048c4588875019a038c451812b88c6357c45d40cd8ef63a4445888690246032423888bb0be6172c00982e302560d02009c123019221a474888b1027e21ec43a80130ef61694176888680273a4445888690246032409f80e31146118c45d821710ea21ec2e580130d061a1463386a91abe221c17080cd176e0d0417c823910c504fe748813f077a22ea09fc1231d2222c423188a301c611c43bd4137824603240938868826b174c7ea8b80825715b45e787d8824735347488123116a22ea091c5530245049e6e488748247228c74888b10237118407b411586a618e2067c4ab019d043e24d8cee821302e473540fb893625b2078c02f12b503be3dc814e81d30c2c11540d98af20862068c6950a69033e2b983e481830d0443a40b385ea02cc0838e22817b129411e823f1e4502ce3f288bb10d2033c05e80b3114502f623588ba816721d40368473002f01ac00b40b19cc20432057c0a10b3902b619a8eb8812b16bc107409389de03e44938f730e420522048c00f0e4100a62c6800d0051023e05c85a90b56174c32c80ee81173f643d640798062211203bc7bf0c8601dc4f88f2712b501de4f886430b96167c2e389c514d2256c17e86a9108a1a1477240758682265a039cd4b002101ae1a987ce80d317bc710406790b6213c1da883e80c71f2c3ea4061808e3e9202fcd1d0a1901763cc81df054a0b74258405b89e2144202acc2f190239da029c13b0a41013e1218298809b268c1ab81228093034426e40418dd61a7415d40298bde163401485e2807f16ec01c801080670bc42f78302805f00cc017894908ce11ac20a80f6807703640084033805e0852018c4ef01f207640ed814907820092017c707011500b602080b702ce03a2015c1e5000100a62ba87fb0a661de200acf3314c1004e1748296801b17bc73d4009806e1f32002c3271c962fca001c7410cdd000600480011616025c00a80011616025c55c809b1716000c5cb800916e201cc5ca8189001a2e2400282510f6a01848168614801b0134035825f207900160008b0b012e2ae4026809b1716000c5cb800916e205e40398b9509960fdc00285a90b56071c114867b05822dac5c6806905ee3e42000c003172e00245b88073172a132c1fb818900ce004c20586d30da21b5c30c8655001a065c03a80010052234455c80a1171609d403c400d80562cec0048b71001a054c0ab80c0802701cc5ca83d900262e3a015c073172a000c5cb800916e2132c1fb81890062056c0178b8f00261d1c03a4013801a01cc5ca83cb07a238145c9400980062e5c0028099014a2c2c5c58013167600ac320802d046608dc0048b8916d605fc0e3822902b202c465c402d8056186c04c8b0b013e2ae4014800d00e62e5467e863300ee2e3c5c983cb1c0900ae0098b3b01322c2c04f8ab9031231b408c8f8c80270264585809f157200a4052800d00062e5c00285ab031201cc5ca80b902ca2dac0bf8013005606f4287831d005a0e2c0ee850704662e3c1ec8cfd0d6e0d12016c005005606f404c8b0b00ce027c55c8029014a2e2c0398b9500062e5c1fb81890a5e323c306826304ca097c30c8b8d17362e2431082c10452157c1198633172500ae04c8b0b00ce027c55c8029014a2e2c0398b9500062e5c1fb81890f6a2dfc2978c8f047a1834132825f0c322e6c5c4863300ee0a745c94013814a2e2c04c8b0b013e2ae40c48073172a011c02487b516fe2e3c297823d18fe33f2006c003000a16ac23b8493001a054c0398b9500062e5c1fb8005018609f40a58b8d058e06145c480131616025c04d809915722e2c5b8858b0996)) (q (ReplayFast.packedGroup 6 0x1141e38aff0102008418b8eb8810315f4033804515fe00941a681111b760db42a44045803a01140ce406795fe10a400d801f00460a3c22485131046262a032c059006e10a42be85850102019c2be8037085202142268065026d021604b8a0f008a02643078bc6810310a40e48447141e284a033c57d111e3534032c42901ba06fc0728025052634e42754059855e0162031cf5f07360b3202cc03700b217bc529870715fe10a41b390270c4a053c1e380650afa018a032c409083a0c6c04d8b6d176605640338b1280c700dc05284f880b31c1c57f82b1035e045c0ac82b10e0e06bc08b805900c601940a58707022e06bc158808080cb10b438381af022e3d340328081816e0552032c4291a7216b2031c70715fe10a400d8019003a05640428f01136d01663838117035e0ac4699805900c61c1c57f81590afe1a82031c0590e0e045c0d782b115fe10a40f5815880b334cc3838aff00b210b42bf835701023d2202cc117035e0ac41e3806316f21e1c03280590a6d056620e840916f505560e08b2e80c70ac40d7808d00c6045c5bc4145804605062bc84fd0446049a09fc0251e9a3efa09bc4b9046104ae7b880631765019e0ab8066810b00dc214857f010a07ac023825a824f0f0c2b4411982b220fa08bc18b0ee504462788336821b234c3fb88c30a4e3a7c47f40ed8ba2303c3468289053621f40e888d281d7049c4a940e993e22994761885c81431754135409d894e035a01ac13d06d602742f78bf70142206401a40b1809600f41d640a1827a0dac06b80350a3102762d5883880af3a0c0078f3c80a3014407540078026015c003404389ea10cc2148d4d0d963eac21189291e9a0a4a003c165000d00d673084b508b9001e02180071b620aa40648d4d0389001e0fb80431b620aa4058803501d6028400380e91b620aa407585f30b7e141c04e851b01ed03a60038db1055203ac050809b027d001e6d882a901d6028400380e9061a17cc2df80ed0e6a13fc18740ed91f604142188bbb021a055435940e99b620c3415480eb0be616fc28385010e6a23ec2188105177603a2003cdb1055203ac05085f3000e16fa074c10d01ee0464359400781d604fc0038105086a02fc3a64007827e001c22d84311776141c07680f701d21aca076c1450282080454d8a9d06862a82074c51b014e0dda050c0a11cb6025c03282050146027c00c88fb020a10c45dd80e901ee0dd435940e98dfe07ec5958111163100d60218db105520144074803480a3078c1b740359b6200d4154810500420dba01acbd5016201446d880ed021a0c141868673027e051413182011516060404c8d5d153e2a6c0038035022e30bc1b7411784661b140538aa081db2f546ae80b11b620aa40768099014e045a076c04301622f546ae85f301da0b441b7832f0256026c09f8dcd185d04ae6d882a90d6603dc2f9811702320b0c0548e1e82331d843d241178e360fac3b840ed87120dba058c0431b620aa405880ed17ae0c9408b81631d11045e6d882a91cb62a4c5a080f5872603da076cdb10552396c0758a93167e0e0407b40b1808636c415480b101da056c07b40eb826e03aa076c0a1012e379410280a31672001c0b3823d166902c605880e99ef60192058c0f706de078c59e838d152502be72d812a8087010c02bc5f31cf9010e0218db10552059407a80f70fa211a4523404382ca057428a8db1055203d40bb817303a2010c05880af1daa015a058c2d90be632aa057c1790a2a3dac0d080af1212116c2d6836f064a30bc7ec824f01ad02be6d882a91cc205a404b817501360414645813f022e0462021c16502ee05cc28a8db1055217cc07a82d90b4e10d42188cab008602c40748305061a06944ea8151015e3d2c28a840101da165c00d81f5045e08ec0ba40e98a2a010c6d885f305b232ac21884350b56169c15480f502fa3794200862d01da165c288801b1f62054406b80e90aae0c64542844f0b3203da0bec5f31b6214540fb80b100860b646558431086a0aa40bc8617012e04340ba4179919202746dc40b1886a36c41548104808736c428a85f30b7e0b6465584310b56169c15480f5037215d42b181790342010c6798055049d010e0218511075239140588174808700f402181750e6604320bcc575080218b428841778be61afa0bac41d02ea07943cf417581ee14542fe8bd50c0905ce6d882a90f0603dc28a84691b620aa407a88f482cf2d040038b3f0a462cf20b2c5471bad058e05a8711125105762f985bf1b620aa445389530f1e11bc2328949084e03da067c6cf019d056e33c838d07022e720acc7c11282289c36089ae828b1b7c55241418146029c086413f8dee07f41038201166904de214838682332abc08c8b2a825737942264127989e26fa091c143067e0df465185771ebe17742b24109850e1cc46e440e385b61c9a066c5b718061c7c77481450b79030632e80f4806307340648660802702cc0138d5f10ea00c443180130fca048c4348e9111621dec07584e700e23c5c44b4031804e004c3f28e91116200c40c6877b1abe02ce45d8875002f21a474888b10246032423188a300da11b400b403190d2048c0648127004e004c0918e91116200c4451812b01d500c601880b3002222ec01385f305ae3732018c1230192004c3f28e9111621294345864d02ba) (ReplayFast.packedGroup 6 0x124047813c809313bc2ba805f1ce616443e18054802b0dec2ba830909de15d400a85471db216443008796802b069c0d08ead00160294157836310ba130c57f804880170dec00584c11e2e109400580950982039c04387b305da032c766869700ba032c3f4801508c627fa04ac08700160bb407385ef05a20bc4764851901de1792043c02900160bb407385bb0bde021c16882f11d9217940778bf7059a16ac05c857b0b2200e464185070a92105c1f54087810e00a401f40878052021c2db85b51331021e2f780870bce0b7c0058095098213bc0148141005e16ec0598dc112c6303454440878016021c0738095098213bc014814105da01742bd81bf083e1ebc1d984ad016203fa070c371084902c66048480812b340c043c00b010e02541ab89f7085d0256277800b05da15ec063808700521ebc10585bb098210d47b980251e1a00f42a484170162114c3a081a7025d021e2778d1f0b59002e74880e701c2002c0088d97185e39dc3d981cd012a1c5c04340e18022011e6458429037e011c7c5844a812b28c410b80cb0b76025449a40878022073410b80cb010d002e2f78011119e052c06b802909de15d42dd82f11d920d9c0738c2f00160abc02a8127061a026c05480e100be05a42a4867b089e02c20a5c5ef05e2179476482d101ce03bc28c85751bd1050629d86630a7904de1b8803b0b92021a095c5ef080d049619583ee81cf17bc3e2828b0cbe130c68580e7002235f41d087c281cf0bb407341159236079443541138afa1d8a088c5c919b104366dd860f09e6042e285864f0a19011e0238f2a8213017c64041058f620042081c1db1c66004204ac0950b2a167c632401985a2146417887c501ae053477c801881cf1f14315406b893e319c374813b09ca3492032c5870c4e1122015c0651156264403589e3055212fc0158a5480d701ac51d894f132217ac7478e7d0a76295445585b903ca0bac47e857d0d7e34c442689bb01aa0b84084406b9322253c2f58d5f13c63a3c73e88ab0a7629540f282eb00d5024e2e08007055501ae00288fc807700ec52d855301ed00ee01d80f701260bc4673809305a2084400881cd1322253c52880e700d63f7207fca5101cf118c51d4093929e024c4c883510f9e039c7488a5081cf118c7ee806d006228ea049c9bb1d2200445128a510946253c0e68c4f0f421a342b6856f0e46295c45583b104ce295201dc0930076253c4dd89e301ee039c2a885ed01fe00440e68c4f0f421a341d3872300d616f207fca25137615cc47e81150d7e28ec42680d504c22642073ca251376253c07f8573002223f40e680e7189e1a343918a6f0b7903fe5128a5109461e840e6801081bf118c06a87128077024c4a789bb01ee3b341a88a550f9e16d42de871d0d0a313c0e6803b0119024e06f80930122023206fc0930af603dc1a8843d1d9a29542da83510f9e16f438e894f0b5e213406f8f3f0e163f7c3848a51077617b41a740df9d9a29542da83510f9e16f438e86850076073414d80df019203fc51d4093812603dc00881cd129e23f44c88a25050e3f742b9806b0f9e28ec1d3833908c6049406a8a5110622132049c01103b2073404680930f9e253c7ee899081cf16dc073854507460232073c5b5131d00ae0fb802a81bf0354231829b03ce36ba06cc32d073230d406c85170c9e39ca06cc3e706bd02e62af8fb8816f0de407b40999f76074c2a440878fd21f747ee81aa80c71c94008404982a6061c08c8099021a01c40244019829e053400c806280f32c041aa836480eb250440380711185019e03c823480a30d4c07b404583a2004a021c07512a500b660780f0800b2bfc01b80450af2019c0458005182e010c0288e61005a05c4043824d09de3f244d48126805b01440028c17008a15e4033808b0852039c06f802d004a143c111888e80a300dc002804500ce022c21484df1a663d2c06f80250a1e12140a04043806e00140228067011610a40f0804309be34cc0a2802501be3d2a021c037008a019c04584ef1ea2030c149875b044632d2002c04500a21b2c2948aff00ce022c27a858d07fa00942bc8d110172010c01280050339014601b804500ce022c214862b00a233c46a680b70c1d014657f842900a2112205bc1bf09fa0362002c359000a1cd204bc2b1035e1d8c0858af90f561d9c3048764811f242c0224067808a089439e8aff006e10a40338c9706620f8419f81bf1e023d7c1b783591442177c22f8ecb1a8a0a4408240678852011442281bf00ce34cc3358f7080cf011411284290f4e111a022c0450bd6220a032c0071c45011614f8429008a305c032848b113e34ec0da81bf02bd01960228c170e0e2bfc214837b05620194053806708120f1c0958449023a027c042cb5d02262b22032c04500ca02143838aff085210746b488671bba1a8c06f850f02a20d241638800810b02a4032c04506f6305c3838aff00ce10241e382b116f601940954067982e10a42bf80870ede0fb2032cbb30fe606445324059855e2ed2022c05900ca0204383806706b201141388e8300ed011602c804500ca019c042835909b60f1c03385290206009401b857d1a720d3408882591ea2113422a808f1d65021602c806500ce14a457f842908b633c41928f4d1d723b7438840818502069c034404580b20194033835909b6)))) (q (q (ReplayFast.packedGroup 6 0x15f465680f100ba015c15680088017003c06140098b8e0ed42ec80bf0afa202420e80a91ba207cc0048ba5014600040e68ac70402002a008c0f1124e0174007805705aa04946e680110bbe176c16682cb042616ac14285a9025a01f41d98ee31e8205bc67480fd0192040c0e6829909c61552008c12505aa026401f80110b4e0ccc2be813f0eb611042884099824a04ba046c75b013101ce5e682b080d3023403980691b8e02f205bc3530ae1027e051809f0b8a042409b80f7158a353421480b702f6115406c8031158e3984397409f8b8a042404f80a3159a1e0405bc4d309aa0e3a04fcbb5013e03d4566409f976a1714084809f09b21e3405b8455176102fe24c849d017d04f609587891d3204b207bc37f01ed04de1cb80f6826711dc1e3401189260042097c495002104b624b801082570efc008412987820042093c4bd002104960a38010824710c40084019919e006208cc331002100362c6800c802f151420e80ef01ce005a03ac5b300ea29da08bc117017212ac0614117822e004424f80b8822f04641ca81168233019425480b8822f025c25280b8822b130c008405f8afe32b2005c00b00bd044e00581148093002c0244075801601d2084c00b0fad03a600580e881db002c07640438016010a083c00b09ad0416005811680ef002c03b40c580160312081c00b14cd03fe0058ea281e7002c3d140ef80161022075c00b0f8d039e005854e81c3002c25740df8016190a068c00b1e7903360058bde8197002c4f840c780162502061c00b146902fe0058a2e817b002c3f340b980162172059c00b126102c60058924815b002c48d409780162992049c00b138902360058898810f002c461407380162192036c00b100d01a6005886a80cb002c526406380163a0a02bc00b00ad01760058a6880b7002c4d0405180162432026c57b0696016a01fc99b002100f621580108017002c57f803e807716b407c8bc105a603e41128eee80731a5c026403189220042017c5cf04823b0c325864d18061ab414d80bd05f9009e38485d10f421aa434f86a6804734cc008401f81aa2d4200dc04b0245002e01f802f0016081400d802f001600f403281dc8037017401781bb09e6008c00585750036049c1ab8276803700bc0de84f3115d002e6a6801f005e0014030800b005e33c41a68503003616ec21482ad004d006e00d801d06ba067200fcc17000a017478b802f01ee3a444af857509de0d341ae8031003e06ec0de8795024d00c61ae81dc805f01742778073007d00ae7948012804f16b40df8f4d05260e8409940118056021c52d80271322004401d80390a8200c44a74017855a04a2008c02b14b600fc4a7884d005e078401780170022076c0ec85670f9100be78b8011039a025c00b808d0aea23f451287c900c6264403880cd1fba19d448e8069048d005e01d801708e6296a00bc0170be2041c04940178056264400b884d14b62944017806d08c61f3c2a080511475005e4c8801714b5025e00380878016296a036c2870062037c51d4063839e23f202fcd5910ed00c67ee803100d901362a4804c807f0174748809700be00fc0e6808680bf017c1138cd11e423a4404b8fb509de00fc0a080b280bf13bc2ba80b119a2018c02f80ac80c716ec04b85490a763a44277806301670734059802e81633a442ba84ef016202e402f83290a1502e62778063039a16ec29d80f101673f7454440b1812e08942ba84ef0b7600fc2a48108812f3a44276805d0b1a15d43fd8d43016200bc674832d012e089c75c810500be073429d80b2812f01742c687fb19d2025c00582291eda0bcc40a409780ba16341fe84ed020603cc058800b007200bc3fd82130b763a442ba80c71a86022c1568437006e1d5c012853b017e030c05981cd0022144408983e9001209c4052812d012d02ce2dd8fdd11bd02c62c681d4812b01fc7ae816c811f0a3c33e404b8aee0b540258f5d135901562bb814305aa048c11382c7024a009201cce910072015416a805d012a0834266808f028602c40918227058a320415140b1854e020c05389ac811f0174106808f05aa02c405082a68163017434c84ef1986072c03183691d71025601c805505aa00446178c8b012a051c5fe826b00490256748803900aa16ec00881cd00ba023c34c853b042e034409b8548811f15d427782d50a5639cc02f85910f2e32041678eef0246381202ac92700b900e602a85bb00ba13bc2ba808f012a0efc3b687af0071025602a805d09de15d404780110f5e002c04a8fb5037d025664581dd052616b4244848f014209ba047c05d09de003c081801103b2130c23f40559d22017402a800f002205140f881cd01a2021e2dd853f0f3616f438e868501d6118c4da8c4f01e10156748805d09de021c29d808f0b7a01540e680630849023e02e8e91001616ec2db879b11be1e7422240558b761c7434280eb08c60152043ce9101c20174277852b1ce6283c6cb8e770cc603da033c09100cd01a610987a680bb002c046405581e23f744c4403580d2069c4678015006a001400c4035800e0bc400a80350255005600381a700161f5c00a85ef0b1a179418082f105be02940d6800b034203c47838107030e0154145811880ab041c0c381c11342299442e89c509ce09543fc4049900e1bb440f4015800e06b400a8549034e) (q (ReplayFast.packedGroup 6 0x1b8400e800905b632b404b84650212005406480db08860ce407e808b0eb5005600e80eb002e001403280f10042018c00a800901260a246018041027207a2010c0170d161b84002806501e215b400e80eb05b632b404b84650212018c00480930512300c02081390d061ba406184ef01960084064819b02d50086032842101e2173c221833907a603f408781cd09920384343401d802e1a2c370864d0d0600140328421018603ac03180f301e2173c2b680b9018a01ac2218093019a0f740198cad01d1005e002806501d6018c078801d0bda038c05c801700a6024a00ec01d000a0194075806301e202e41bd80df002e1b64049401d81e200740498289052a0a5c0e680c900c603ac15b80e2803b007400480d68033045c02d80c50681002e00280648007000c00e8e9101ad000e078800501fe014405c805b050e000c0658e91012e037c017802880073a4404b82d100b6001403280f101fe045c6e486830d161ba4370801900420bc42f78025001603ec19d803d00060ce41d98417056a026c1f54029800a019406a811716023c4c2e485c702460454011803100ba04e4095858300e2030a012c1151d9100166a68f1719e2001401a8029004a2bfc2838509005600b405b809f057a01ca016c0591bca0abc09b8ac8805700d457f870701dd0016012800500c200a601280dd19e20d343ad8047004b2bfc01a828d00720a1401a80290056045c01280c915fe00b420e80ef007603946788907069a00fc2d98297180600d4002811501d617240888042807f00d44a980ad00da02cc7a6818f01620b841168114805b00e414280350056045c01280c9000a241c07581270b9200b201dc2b1035e04145bd4029804a2bfc4848f510e0e009401a890708522bfc678834d1bce00ac064841d01de001408a80290b92006419c81171bb203ac03a80ed0e56012406380cf010d00e60128aff12123d42015c03515fe1c1c50f80ef083a305c0128109015e0abc0424025804a310c2148f2119e20d345094025804a04046214025806a00e40128c1718850096012803b016a175c69c8511006e04740648aff006a34247de870701d602dc0778117005601245b6815716f500ee01285d715fe00d42fa4025816a33c41ae8d39004a3d4201cc121055d00962148cf106ba02d41a6802500761c1c01c403b8afa161201cccf106ae02dc1ae834d016a310c60b8fbd023e32bc4dc802503860474055803905420a0a01cc03515fe0d5c077833905e60bfc01185050b921dd40344035807200d40604039806a39f42a184ed0866174c0858d4c806b00d473e85430ba604346a6403599e20d342148c151a9a3eac32e8de719c21cda010c0eb018616cc02881070042004c14180e70aea07443d08093000202e4044807114e60922015c0ef083a2c4a010c01300a2074406185750042024c000805b01723ca434486770ed209c401a402180a2074408380eb0f4100762ba8000803701742e3834100b5005e277803b08ae2112008c0b900a60192006ce9100050006008800905aa32b406b800101d637fc00685dd0bbe3d4c6a182271ada005a006c2d5195a035c277800d05960b24113801b0a22012c03f8054801b0a3c006801b86960d6c28e400d85aa32b406b84ef0a220034163801a801b0b5404a40018b9200ac5c182d5195a085c00e802100721744346800d0012035c1d985a90ad207e42d587e1051e0a1408182ad0b2200042a48113033e3cb201ec11b00c9008600482d5195a035c00e83b3007a0b2c0108d42807b0b54656809705aa00240158b83195a085c005803d01ae089c6b685c90e561bbc09c8483095a17a42ae82d5195a00ac5c1805b042e174434684eb0a3a01ec03280f108ca37243968108807b00741d9800905aa32b466880d680730b540ff401d803a0024015800b0b920b5465682171706035c39586ef090e04e416682cf0b521594010c5dd1bfd0076004802b0016172416a8cad042e2e0c06b872b0dde121c09c80390042007427d803d185e1b74366804d0a2203bc19c83df018500f61138ddb1986093a01cc02b1706002400582d5195a085c38684ad0b921cac37784870272035c01c82c11e9a179c0508441049d00e616a8cad0056085c004800b0b922e0c39586ef090e04e416582df0e1a12b476485c900a2032c5c182170e121aa44aa8012802f003400482d5195a035c68b85610bd20b042d68df90d86025403f816d02de066c05d400d80120b5465680d71f92089c2c681b7001a33a401c8017086d00e619680d709ea0b5475c835b0106093c05383fa8057002416a8cad01ae00f40158fc9036e1634674832d05ca2e8c361402b80120144004803901d6016c16a8cad0012035c01e80f10b66025c0888c03005500f616a8125007a04b404784df02522882008c1250045002e2108064801315f45f5800b05aa15f403e825d05aa15f4005801100121eec493800f195a03c402e805704e2026c01f809d05be026204ec0bf0b8e07b40654099801e15f42f385e9026a163c2768131041218b201fc09b014a0b54163816c80170b54008857d195a03c4493805d001e015c0e680bf0b8e356402d4009801200fc25680f10b66249c02e800b1b0a019201fc2d50afa32b44938bcf06ba0d342ef809d144100260078009050200d2004c07d0016249c007813305aa) (ReplayFast.packedGroup 4 0x13bc1448021084204ec03586470d06013c0b0400185da03c406580010512003c032805100ae046402282950d0a300c3548041005208e455a402980020a240078051008a0a543418c67176e016a000c56d0002024a012c5ed08f10086091813c803b045409186290045005600a837b0041005607880150b9600742628005042e002c5c180198bfe300c00c80508043007426280f1002a041c00585cb0b661744357872918ce032c0108051006e00540788289001600742e584c5020e3bd40e6857d1dce016a010c01501e20a24005801d0b9613140838ef50d4e016a00ece91012d006652c8012802b005400bc0030125005600a8093000a0174005800901e2171c00c4015802a17240498005001615e400080f1121616cc08b85d10d5e02e4065807900c9005604984ef002d002e03180eb09de00540058093002f019c07c873d02920a3c094808c801703ac2b68beb01e20a2415980cb002e0a5c34286a90016061c07082fa8017002c0788289002e0a5c3418c67002a018c075856d164a0b6c15984ef1252048c08a8023006204e46fa81291a4a1d6c77f400b802a3a4407880b901be002c33281390045005e07580f10192005c59280b901aa002a00bc0f1000a019407f80d30336042200ac06309de03ac2e7856d000a019421080170d16))) (q (q (ReplayFast.packedGroup 3 0x172c00c80f0801303c400582330012045c00080ff0dda3c4c04980cd002a017c03b80e904e201bc1e7801a801703c400480ff022e000437680168013002c00480028017024c07880010016016c0658015001e01442e585b3004d002e74882168003002c0788029000202e403280ff003a1084008809302761b64274801f01be12b416f8e6c8023019400e84210022000407f85cd0122009402e809700b63724341811b1d9a203c081401d802200a400080ff0172173c00e8093004a037c01181391e86016a00ec2b300390046000800301a2024c2778011004100a600080b900ca173c07880c50f22000c02880d10126) (ReplayFast.packedGroup 2 0x46003811a80173a440008953000a002c008400f801e220a008c11b129100067478000801f17ac00040038006276a006c5430001002e2a380008013000c4f440078aa60002001c007000300140048001001a0204001400181e2024c032800b0172172c00085928017000403285b1002a024c7488217001e)) (q (ReplayFast.packedGroup 1 0x1408d8a5c800b00145234003801e0014009800b000214ec7488015002e079417580090022000a00bc0051d2226240088994802b001474888f5120a) (ReplayFast.packedGroup 0 0xe3a44000800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24664 : (runProg 6 (evenMask 217) (s24664,get4 s24664 0) p24664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h72 h84 h90 h91 h107 h108 h110 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4944 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,(R (R Z5669 u56 56) u120 120),Z976,Z976⟩,(R u7 Z1995 7),Z3326⟩,⟨⟨(R u72 Z289 72),(R Z5117 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1222 72),Z6715,(R u72 Z1222 72),(R u72 Z1222 72)⟩,Z2316,Z3551⟩,⟨⟨(R Z519 u43 43),Z5293,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1635,Z6933,Z1635,Z1635⟩,(R u114 Z2590 114),Z3784⟩,⟨⟨(R u7 Z722 7),(R Z5465 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1827 44),(R Z7502 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2825,Z4777⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4980,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,Z5715,Z1054,Z1054⟩,(R u57 Z2089 57),Z3382⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z5153 u84 84),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1359,Z6743,Z1359,Z1359⟩,(R u62 Z2360 62),Z3610⟩,⟨⟨Z575,(R Z5333 u90 90),Z575,Z575⟩,⟨(R u1 Z1666 1),Z7054,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2638,Z3861⟩,⟨⟨(R u72 Z798 72),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1851,Z7613,Z1851,Z1851⟩,(R u57 Z2945 57),Z4814⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5013,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1092,Z5770,Z1092,Z1092⟩,(R u44 Z2151 44),Z3445⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,Z6818,Z1484,Z1484⟩,(R u127 (R u107 Z2433 107) 127),Z3649⟩,⟨⟨Z625,(R Z5371 u90 90),Z625,Z625⟩,⟨Z1730,Z7102,Z1730,Z1730⟩,Z2686,Z4215⟩,⟨⟨(R u65 Z849 65),Z5570,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1914,(R (R (R Z3120 u108 108) u122 122) u123 123),Z4857⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5069 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u7 Z1135 7),(R (R Z5847 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u44 Z2253 44),Z3503⟩,⟨⟨Z477,Z5251,Z477,Z477⟩,⟨Z1554,Z6893,Z1554,Z1554⟩,Z2507,Z3713⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1787 u43 43),Z7293,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2764,Z4734⟩,⟨⟨Z922,Z5628,Z922,Z922⟩,Z1948,(R u127 Z3257 127),(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4954 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z983,Z5685,Z983,Z983⟩,Z2041,Z3341⟩,⟨⟨(R Z298 u69 69),(R Z5127 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1242 57),Z6720,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2332,Z3568⟩,⟨⟨Z547,(R (R Z5307 u56 56) u120 120),Z547,Z547⟩,⟨Z1642,Z6939,Z1642,Z1642⟩,(R u114 Z2605 114),Z3818⟩,⟨⟨Z761,(R (R (R Z5470 u56 56) u91 91) u120 120),Z761,Z761⟩,⟨Z1831,(R Z7568 u28 28),Z1831,Z1831⟩,(R (R Z2850 u56 56) u63 63),(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4987,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5733,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u121 (R u107 Z2112 107) 121),Z3388⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z5168 u84 84),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1439,Z6755,Z1439,Z1439⟩,(R u62 Z2367 62),Z3615⟩,⟨⟨Z586,(R Z5341 u90 90),Z586,Z586⟩,⟨(R u65 Z1694 65),Z7061,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,Z3873⟩,⟨⟨(R u72 Z802 72),Z5530,(R u72 Z802 72),(R u72 Z802 72)⟩,⟨Z1860,(R Z7695 u28 28),Z1860,Z1860⟩,(R u121 Z2962 121),Z4819⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5019,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),(R (R Z5783 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3452⟩,⟨⟨Z440,(R Z5212 u91 91),Z440,Z440⟩,⟨(R Z1495 u125 125),(R Z6843 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u44 Z2461 44),Z3665⟩,⟨⟨Z644,(R (R (R Z5379 u56 56) u90 90) u120 120),Z644,Z644⟩,⟨Z1743,Z7153,Z1743,Z1743⟩,(R (R Z2717 u84 84) u120 120),Z4421⟩,⟨⟨(R u65 Z856 65),(R (R Z5595 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1923 u69 69) u103 103),(R u62 (R u57 Z3130 57) 62),(R (R Z4880 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5869 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 Z2257 44),Z3517⟩,⟨⟨(R Z487 u90 90),Z5261,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1564,Z6898,Z1564,Z1564⟩,(R u57 Z2524 57),Z3733⟩,⟨⟨(R Z700 u110 110),(R Z5436 u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1791 u43 43),Z7300,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2770 u125 125),Z4739⟩,⟨⟨Z938,(R (R Z5635 u56 56) u120 120),Z938,Z938⟩,Z1957,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4959 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z994 u28 28),(R (R Z5699 u56 56) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,(R (R Z2055 u8 8) u56 56),Z3355⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),Z6734,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2342 u110 110) u125 125),Z3574⟩,⟨⟨(R u44 Z553 44),(R (R Z5315 u90 90) u91 91),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1653,(R Z6995 u28 28),Z1653,Z1653⟩,(R (R u114 Z2611 114) u122 122),Z3830⟩,⟨⟨Z777,(R (R (R Z5485 u56 56) u91 91) u120 120),Z777,Z777⟩,⟨(R u44 Z1835 44),(R Z7590 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u57 Z2935 57),(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4994,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5747 u56 56) u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u121 (R u107 Z2121 107) 121),Z3422⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z6783 u28 28),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,Z2405,Z3620⟩,⟨⟨(R Z595 u108 108),(R Z5350 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1701 65),Z7074,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2658,Z3877⟩,⟨⟨Z811,Z5544,Z811,Z811⟩,⟨(R Z1869 u108 108),(R Z7752 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u62 (R u57 Z2971 57) 62),Z4836⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5038,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5820 u56 56) u120 120),Z1108,Z1108⟩,(R u107 Z2228 107),Z3469⟩,⟨⟨Z453,Z5231,Z453,Z453⟩,⟨(R u126 Z1530 126),Z6885,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2478 u64 64),Z3689⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5398 u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u114 Z1750 114),Z7204,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2735,Z4487⟩,⟨⟨Z875,(R (R Z5605 u56 56) u120 120),Z875,Z875⟩,Z1928,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4895 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5095 u84 84) u91 91),Z267,Z267⟩,⟨Z1182,Z6051,Z1182,Z1182⟩,(R u44 Z2261 44),Z3524⟩,⟨⟨(R Z492 u90 90),Z5270,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u127 Z1583 127),Z6905,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 (R u114 Z2541 114) 121),Z3750⟩,⟨⟨(R Z704 u110 110),(R Z5447 u91 91),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1818,(R Z7413 u28 28),Z1818,Z1818⟩,(R u62 Z2781 62),(R (R Z4748 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R Z5650 u56 56) u120 120),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,(R Z1976 u110 110),(R u126 Z3302 126),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4972,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z5709,Z1044,Z1044⟩,(R u72 Z2071 72),Z3373⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z5146 u84 84),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R Z1312 u28 28),Z6739,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u62 Z2351 62),Z3589⟩,⟨⟨(R u44 Z561 44),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1657,Z7039,Z1657,Z1657⟩,Z2620,Z3854⟩,⟨⟨(R Z783 u8 8),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1845,(R Z7595 u28 28),Z1845,Z1845⟩,(R u57 Z2940 57),(R Z4805 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5005,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1080,Z5764,Z1080,Z1080⟩,(R u121 Z2128 121),Z3428⟩,⟨⟨(R u65 Z421 65),(R Z5188 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R Z6808 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2426 u43 43) u63 63),Z3642⟩,⟨⟨Z599,(R (R (R Z5360 u56 56) u90 90) u120 120),Z599,Z599⟩,⟨Z1712,Z7096,Z1712,Z1712⟩,(R Z2665 u123 123),Z3997⟩,⟨⟨(R u65 Z840 65),Z5562,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1894,(R u57 Z3033 57),Z4847⟩⟩,⟨⟨⟨Z161,(R (R Z5051 u56 56) u120 120),Z161,Z161⟩,⟨Z1126,Z5833,Z1126,Z1126⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3495⟩,⟨⟨Z462,Z5243,Z462,Z462⟩,⟨(R u126 Z1542 126),Z6889,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2502 u108 108) u110 110),Z3694⟩,⟨⟨Z657,(R (R (R Z5412 u56 56) u90 90) u120 120),Z657,Z657⟩,⟨Z1756,Z7241,Z1756,Z1756⟩,Z2755,Z4581⟩,⟨⟨(R u114 Z897 114),Z5613,(R u114 Z897 114),(R u114 Z897 114)⟩,Z1937,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z5111 u84 84),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1193,(R Z6363 u28 28),Z1193,Z1193⟩,Z2304,Z3545⟩,⟨⟨Z514,Z5285,Z514,Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6922 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2548 121),Z3757⟩,⟨⟨(R u7 Z714 7),(R Z5454 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1823 44),(R Z7447 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u126 Z2807 126),(R Z4761 u84 84)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z5660 u56 56) u120 120),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,(R u7 Z1987 7),Z3321,(R (R Z4937 u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4945 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,Z5670,Z977,Z977⟩,(R u7 Z1996 7),Z3328⟩,⟨⟨Z291,(R Z5120 u84 84),Z291,Z291⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6716,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2318,Z3563⟩,⟨⟨(R u107 Z523 107),Z5294,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1637,Z6935,Z1637,Z1637⟩,(R u114 Z2596 114),Z3789⟩,⟨⟨(R u7 Z723 7),(R Z5466 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,(R Z7512 u28 28),Z1828,Z1828⟩,(R (R Z2847 u56 56) u63 63),(R (R Z4781 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4981,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,Z5725,Z1056,Z1056⟩,(R u57 Z2100 57),Z3384⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R Z1363 u28 28),Z6749,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2362 62),Z3611⟩,⟨⟨Z578,(R (R (R Z5337 u56 56) u90 90) u120 120),Z578,Z578⟩,⟨(R u1 Z1672 1),Z7055,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2640,Z3864⟩,⟨⟨(R u72 Z799 72),(R (R Z5518 u56 56) u120 120),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1854,(R Z7633 u28 28),Z1854,Z1854⟩,(R u57 Z2947 57),Z4815⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z5771 u56 56) u120 120),Z1095,Z1095⟩,Z2161,Z3446⟩,⟨⟨(R u65 Z430 65),(R Z5206 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z6829 u28 28),Z1485,Z1485⟩,(R u127 (R u107 Z2439 107) 127),Z3651⟩,⟨⟨Z631,(R Z5374 u90 90),Z631,Z631⟩,⟨Z1734,Z7145,Z1734,Z1734⟩,(R u114 Z2694 114),(R (R (R Z4301 u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z5581 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1919 u69 69) u103 103),(R (R (R Z3121 u108 108) u122 122) u123 123),Z4861⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u7 Z1137 7),Z5848,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u44 Z2254 44),Z3505⟩,⟨⟨Z479,Z5254,Z479,Z479⟩,⟨Z1555,Z6894,Z1555,Z1555⟩,(R u57 Z2518 57),Z3715⟩,⟨⟨(R Z678 u30 30),(R Z5429 u91 91),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1788,Z7294,Z1788,Z1788⟩,(R Z2766 u125 125),(R Z4735 u90 90)⟩,⟨⟨Z924,(R (R Z5629 u56 56) u120 120),Z924,Z924⟩,Z1949,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z4917 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4955 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z5689,Z986,Z986⟩,(R Z2052 u8 8),Z3351⟩,⟨⟨(R u7 Z310 7),(R Z5128 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1245 57),Z6731,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2334,Z3569⟩,⟨⟨Z548,Z5308,Z548,Z548⟩,⟨Z1643,(R Z6961 u28 28),Z1643,Z1643⟩,(R (R u114 Z2607 114) u122 122),Z3823⟩,⟨⟨Z770,(R Z5471 u91 91),Z770,Z770⟩,⟨(R u44 Z1832 44),(R Z7578 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2851 u63 63),(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4988 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5734,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u121 Z2115 121),Z3390⟩,⟨⟨(R u72 Z386 72),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6764,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,(R u62 Z2368 62),Z3616⟩,⟨⟨Z589,(R Z5342 u90 90),Z589,Z589⟩,⟨(R u65 Z1695 65),Z7068,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2649,Z3874⟩,⟨⟨Z803,Z5532,Z803,Z803⟩,⟨(R Z1865 u108 108),Z7705,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 Z2963 121),(R (R Z4823 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5029,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z5784,Z1103,Z1103⟩,(R (R Z2187 u110 110) u122 122),Z3454⟩,⟨⟨Z446,(R Z5215 u91 91),Z446,Z446⟩,⟨(R Z1496 u125 125),(R Z6845 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2463,Z3672⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5380 u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u114 Z1744 114),Z7158,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2719,Z4441⟩,⟨⟨Z859,Z5598,Z859,Z859⟩,Z1924,(R u62 (R u57 Z3131 57) 62),Z4881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5086 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5991 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u44 Z2258 44),Z3519⟩,⟨⟨(R Z489 u90 90),(R (R Z5265 u56 56) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1565,Z6899,Z1565,Z1565⟩,(R u57 Z2525 57),Z3737⟩,⟨⟨(R Z701 u110 110),(R Z5443 u91 91),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u107 Z1799 107),(R Z7322 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2771 u125 125),Z4741⟩,⟨⟨Z940,Z5636,Z940,Z940⟩,(R Z1972 u110 110),(R u127 (R u126 Z3291 126) 127),Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5702 u56 56) u120 120),Z1023,Z1023⟩,(R (R Z2056 u8 8) u56 56),Z3357⟩,⟨⟨(R u7 Z316 7),(R Z5136 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6735,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R (R Z2344 u110 110) u125 125),Z3575⟩,⟨⟨(R u44 Z555 44),(R (R Z5316 u90 90) u91 91),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1654,(R Z6996 u28 28),Z1654,Z1654⟩,(R (R u114 Z2612 114) u122 122),Z3833⟩,⟨⟨(R Z779 u8 8),(R Z5489 u91 91),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R u44 Z1836 44),(R Z7591 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u57 Z2936 57),(R Z4801 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4995,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5748,Z1076,Z1076⟩,(R u121 (R u107 Z2123 107) 121),Z3424⟩,⟨⟨(R u1 Z398 1),(R Z5176 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6794,Z1447,Z1447⟩,(R Z2423 u43 43),Z3633⟩,⟨⟨(R Z596 u108 108),(R Z5352 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1703 65),Z7075,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2660 u123 123),Z3878⟩,⟨⟨(R u1 Z814 1),Z5547,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z7754 u28 28),Z1871,Z1871⟩,(R u62 (R u57 Z2972 57) 62),Z4839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5039 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z5821,Z1123,Z1123⟩,(R u107 Z2230 107),Z3471⟩,⟨⟨Z456,Z5233,Z456,Z456⟩,⟨(R u126 Z1535 126),Z6886,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2489,Z3690⟩,⟨⟨Z652,(R (R (R Z5400 u56 56) u90 90) u120 120),Z652,Z652⟩,⟨(R u114 Z1752 114),(R Z7217 u28 28),(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2740,(R (R Z4501 u56 56) u120 120)⟩,⟨⟨Z878,Z5606,Z878,Z878⟩,Z1930,(R u126 Z3201 126),(R (R Z4898 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5097 u84 84) u91 91),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1183,Z6059,Z1183,Z1183⟩,(R u44 Z2262 44),Z3525⟩,⟨⟨Z493,Z5273,Z493,Z493⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z6906,(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,(R u121 (R u114 Z2542 114) 121),Z3753⟩,⟨⟨(R u7 Z707 7),(R Z5450 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z7436,Z1819,Z1819⟩,(R u62 Z2792 62),Z4749⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5655,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u7 Z1981 7),(R u126 Z3303 126),Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4975,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z5710,Z1046,Z1046⟩,(R u72 Z2074 72),Z3375⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z5149 u84 84),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6740,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u62 Z2354 62),Z3591⟩,⟨⟨(R u44 Z564 44),(R (R Z5325 u90 90) u91 91),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1658,Z7042,Z1658,Z1658⟩,Z2623,Z3858⟩,⟨⟨(R u72 Z795 72),(R Z5501 u91 91),(R u72 Z795 72),(R u72 Z795 72)⟩,⟨Z1847,(R Z7596 u28 28),Z1847,Z1847⟩,(R u57 Z2941 57),(R Z4806 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5008,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5765 u56 56) u120 120),Z1082,Z1082⟩,Z2136,Z3430⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z6810,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2427 u43 43) u63 63),Z3644⟩,⟨⟨Z609,(R Z5361 u90 90),Z609,Z609⟩,⟨Z1713,(R Z7097 u28 28),Z1713,Z1713⟩,Z2666,Z4021⟩,⟨⟨(R u65 Z843 65),(R (R Z5563 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1902,Z3071,Z4849⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5052,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1127,(R (R Z5835 u56 56) u120 120),Z1127,Z1127⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3498⟩,⟨⟨Z467,(R (R Z5244 u56 56) u120 120),Z467,Z467⟩,⟨(R u126 Z1546 126),Z6890,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2503 u108 108) u110 110),Z3696⟩,⟨⟨Z663,(R (R (R Z5415 u56 56) u90 90) u120 120),Z663,Z663⟩,⟨(R u114 Z1757 114),Z7243,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2757,Z4583⟩,⟨⟨(R u114 Z909 114),(R (R Z5614 u56 56) u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,Z1940,(R u127 Z3245 127),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1203 u8 8),(R Z6411 u28 28),(R Z1203 u8 8),(R Z1203 u8 8)⟩,Z2308,Z3547⟩,⟨⟨(R Z515 u43 43),Z5288,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6924,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2550 121),Z3762⟩,⟨⟨(R u7 Z716 7),(R Z5457 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R Z7448 u28 28),Z1824,Z1824⟩,(R u126 (R u114 Z2815 114) 126),(R (R (R Z4765 u56 56) u84 84) u120 120)⟩,⟨⟨Z971,Z5661,Z971,Z971⟩,(R u7 Z1990 7),Z3322,(R Z4939 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z5680,Z980,Z980⟩,(R u7 Z1997 7),Z3333⟩,⟨⟨Z292,(R Z5123 u84 84),Z292,Z292⟩,⟨Z1235,Z6717,Z1235,Z1235⟩,Z2319,Z3564⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R Z5295 u56 56) u120 120),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨Z1638,(R Z6936 u28 28),Z1638,Z1638⟩,(R u114 Z2598 114),Z3801⟩,⟨⟨(R u7 Z725 7),(R Z5468 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1829 44),(R Z7529 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2848 u56 56),Z4782⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4983,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1058,(R (R Z5729 u56 56) u120 120),Z1058,Z1058⟩,(R u57 Z2102 57),Z3385⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z5155 u84 84),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R Z1364 u28 28),Z6753,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2364 62),Z3613⟩,⟨⟨Z580,(R Z5338 u90 90),Z580,Z580⟩,⟨(R u65 Z1689 65),(R Z7058 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2642,Z3866⟩,⟨⟨Z800,Z5525,Z800,Z800⟩,⟨Z1856,(R Z7691 u28 28),Z1856,Z1856⟩,(R u57 Z2948 57),Z4816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5017,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),Z5772,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2171,Z3449⟩,⟨⟨(R u65 Z431 65),(R Z5210 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z6841 u28 28),Z1487,Z1487⟩,Z2454,Z3661⟩,⟨⟨Z632,(R Z5375 u90 90),Z632,Z632⟩,⟨(R Z1735 u50 50),Z7146,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u114 Z2695 114),(R Z4361 u91 91)⟩,⟨⟨(R u65 Z853 65),(R (R Z5584 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1920 u69 69) u103 103),(R (R Z3123 u108 108) u122 122),(R (R Z4865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z5071 u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u44 Z2255 44),Z3506⟩,⟨⟨Z481,(R (R Z5255 u56 56) u120 120),Z481,Z481⟩,⟨Z1556,Z6895,Z1556,Z1556⟩,(R u57 Z2521 57),Z3727⟩,⟨⟨Z679,(R Z5431 u91 91),Z679,Z679⟩,⟨(R Z1789 u43 43),(R Z7297 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z2767 u125 125),(R Z4736 u91 91)⟩,⟨⟨Z926,Z5630,Z926,Z926⟩,Z1950,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4956 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R (R Z5690 u56 56) u120 120),Z989,Z989⟩,(R (R Z2053 u8 8) u56 56),Z3352⟩,⟨⟨(R u7 Z313 7),(R Z5131 u84 84),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u57 Z1248 57),Z6732,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2336,Z3570⟩,⟨⟨(R u44 Z550 44),(R (R Z5310 u56 56) u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1649,(R Z6972 u28 28),Z1649,Z1649⟩,(R (R u114 Z2608 114) u122 122),Z3824⟩,⟨⟨Z771,(R Z5481 u91 91),Z771,Z771⟩,⟨(R u44 Z1833 44),(R Z7588 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u127 Z2862 127),(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4989,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5735 u56 56) u120 120),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u121 Z2117 121),Z3415⟩,⟨⟨Z387,(R Z5170 u84 84),Z387,Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6769 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2401,Z3618⟩,⟨⟨Z593,(R Z5345 u90 90),Z593,Z593⟩,⟨(R u65 Z1698 65),Z7069,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2651,Z3875⟩,⟨⟨(R u72 Z804 72),Z5535,(R u72 Z804 72),(R u72 Z804 72)⟩,⟨(R Z1866 u108 108),(R Z7742 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5033 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5786 u56 56) u120 120),Z1105,Z1105⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3456⟩,⟨⟨Z450,(R (R (R Z5219 u56 56) u91 91) u120 120),Z450,Z450⟩,⟨(R Z1497 u125 125),(R Z6846 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u44 Z2465 44),Z3675⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5390 u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u114 Z1746 114),(R Z7192 u28 28),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2726,Z4469⟩,⟨⟨Z864,Z5601,Z864,Z864⟩,Z1925,(R u62 Z3181 62),(R (R Z4886 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5088 u84 84) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z6029,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u44 Z2259 44),Z3521⟩,⟨⟨(R Z490 u90 90),Z5266,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1577 u63 63),Z6900,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u121 (R u114 Z2535 114) 121),Z3738⟩,⟨⟨(R Z702 u110 110),(R Z5444 u91 91),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u107 Z1805 107),(R Z7357 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2772,Z4744⟩,⟨⟨Z942,(R (R Z5647 u56 56) u120 120),Z942,Z942⟩,(R Z1974 u110 110),(R u127 (R u126 Z3293 126) 127),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4967,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1030,Z5703,Z1030,Z1030⟩,Z2067,Z3359⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z5138 u84 84),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6737,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2345 u110 110) u125 125),Z3577⟩,⟨⟨Z557,(R (R Z5320 u90 90) u91 91),Z557,Z557⟩,⟨Z1655,Z7037,Z1655,Z1655⟩,Z2613,Z3835⟩,⟨⟨(R Z780 u8 8),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1837,(R Z7592 u28 28),Z1837,Z1837⟩,(R u57 Z2938 57),(R Z4802 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4999 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5750 u56 56) u120 120),Z1077,Z1077⟩,(R u121 (R u107 Z2125 107) 121),Z3425⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z6795,Z1461,Z1461⟩,(R (R Z2424 u43 43) u63 63),Z3635⟩,⟨⟨(R Z597 u108 108),(R Z5353 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1704 65),Z7082,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2661 u123 123),Z3879⟩,⟨⟨(R u1 Z817 1),(R (R Z5548 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z7761 u28 28),Z1879,Z1879⟩,(R u57 Z3020 57),Z4842⟩⟩,⟨⟨⟨Z141,Z5040,Z141,Z141⟩,⟨Z1124,(R (R Z5829 u56 56) u120 120),Z1124,Z1124⟩,(R u107 Z2233 107),Z3472⟩,⟨⟨Z459,Z5237,Z459,Z459⟩,⟨(R u126 Z1536 126),Z6887,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2500,Z3691⟩,⟨⟨Z653,(R Z5401 u90 90),Z653,Z653⟩,⟨(R u114 Z1754 114),Z7227,(R u114 Z1754 114),(R u114 Z1754 114)⟩,Z2744,(R (R Z4503 u56 56) u120 120)⟩,⟨⟨Z881,Z5609,Z881,Z881⟩,Z1931,(R u126 Z3203 126),Z4899⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1184,(R Z6063 u28 28),Z1184,Z1184⟩,(R u44 (R Z2264 u43 43) 44),Z3530⟩,⟨⟨Z496,(R (R Z5274 u56 56) u120 120),Z496,Z496⟩,⟨Z1606,Z6918,Z1606,Z1606⟩,(R u121 Z2544 121),Z3754⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1820 44),Z7437,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u126 (R u114 Z2803 114) 126),(R Z4755 u84 84)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5656,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u7 Z1984 7),(R u126 Z3306 126),(R (R Z4934 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4976 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,Z5713,Z1047,Z1047⟩,(R (R Z2077 u103 103) u120 120),Z3376⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z5150 u84 84),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1352,Z6741,Z1352,Z1352⟩,(R u62 Z2356 62),Z3593⟩,⟨⟨Z573,(R Z5328 u90 90),Z573,Z573⟩,⟨Z1659,(R Z7043 u28 28),Z1659,Z1659⟩,Z2632,Z3859⟩,⟨⟨Z796,(R (R (R Z5503 u56 56) u91 91) u120 120),Z796,Z796⟩,⟨Z1848,Z7605,Z1848,Z1848⟩,(R u57 Z2943 57),(R Z4809 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5009 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5766,Z1088,Z1088⟩,(R u44 Z2140 44),Z3441⟩,⟨⟨(R u65 Z424 65),(R (R Z5193 u90 90) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,Z6811,Z1475,Z1475⟩,(R u107 Z2428 107),Z3645⟩,⟨⟨Z620,(R Z5366 u90 90),Z620,Z620⟩,⟨Z1717,Z7099,Z1717,Z1717⟩,Z2674,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨(R u65 Z845 65),Z5564,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1903,(R (R Z3093 u28 28) u64 64),Z4852⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5054 u56 56) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1128,(R (R Z5844 u56 56) u120 120),Z1128,Z1128⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3500⟩,⟨⟨Z470,Z5247,Z470,Z470⟩,⟨(R Z1547 u90 90),(R Z6891 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2504 u110 110),Z3703⟩,⟨⟨(R Z675 u30 30),(R Z5419 u91 91),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u114 Z1758 114),(R Z7252 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2758,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5615,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1943,(R u127 Z3246 127),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5113 u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z6495 u28 28),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,Z2310,Z3548⟩,⟨⟨(R Z517 u43 43),(R (R Z5289 u56 56) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6925,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2551 121),Z3763⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z7451 u28 28),Z1825,Z1825⟩,(R u126 (R u114 Z2816 114) 126),(R Z4768 u90 90)⟩,⟨⟨Z973,Z5665,Z973,Z973⟩,(R u7 Z1992 7),Z3323,(R Z4941 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4950 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R (R Z5684 u56 56) u120 120),Z982,Z982⟩,Z2030,Z3339⟩,⟨⟨Z293,(R (R (R Z5124 u56 56) u84 84) u120 120),Z293,Z293⟩,⟨(R u57 Z1239 57),Z6719,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2320,Z3566⟩,⟨⟨Z546,Z5296,Z546,Z546⟩,⟨Z1641,Z6938,Z1641,Z1641⟩,(R u114 Z2602 114),Z3806⟩,⟨⟨Z758,(R Z5469 u91 91),Z758,Z758⟩,⟨Z1830,Z7539,Z1830,Z1830⟩,(R (R Z2849 u56 56) u63 63),(R (R Z4784 u90 90) u91 91)⟩⟩,⟨⟨⟨Z35,Z4984,Z35,Z35⟩,⟨Z1067,Z5730,Z1067,Z1067⟩,(R Z2105 u43 43),Z3386⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z5165 u84 84),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R Z1365 u28 28),(R Z6754 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u62 Z2365 62),Z3614⟩,⟨⟨Z584,(R Z5340 u90 90),Z584,Z584⟩,⟨(R u65 Z1692 65),Z7060,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645,Z3868⟩,⟨⟨(R u72 Z801 72),(R (R Z5529 u56 56) u120 120),(R u72 Z801 72),(R u72 Z801 72)⟩,⟨Z1857,(R Z7692 u28 28),Z1857,Z1857⟩,(R u121 Z2961 121),Z4818⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5018 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),(R (R Z5780 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3451⟩,⟨⟨Z436,(R Z5211 u91 91),Z436,Z436⟩,⟨Z1490,(R Z6842 u28 28),Z1490,Z1490⟩,(R u44 Z2459 44),Z3663⟩,⟨⟨Z635,(R Z5377 u90 90),Z635,Z635⟩,⟨(R u114 Z1741 114),Z7147,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u114 Z2706 114),(R Z4363 u91 91)⟩,⟨⟨(R u65 Z854 65),Z5594,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1921 u69 69) u103 103),(R u62 (R u57 Z3129 57) 62),Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5076 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u44 Z2256 44),Z3512⟩,⟨⟨Z484,Z5258,Z484,Z484⟩,⟨Z1558,Z6896,Z1558,Z1558⟩,(R u57 Z2522 57),Z3729⟩,⟨⟨Z683,(R Z5432 u91 91),Z683,Z683⟩,⟨(R Z1790 u43 43),Z7299,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z2769 u125 125),Z4738⟩,⟨⟨Z935,Z5634,Z935,Z935⟩,Z1951,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4958 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z992 u28 28),Z5691,(R Z992 u28 28),(R Z992 u28 28)⟩,(R (R Z2054 u8 8) u56 56),Z3353⟩,⟨⟨(R u7 Z314 7),(R Z5133 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),Z6733,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2339,Z3572⟩,⟨⟨Z551,(R (R Z5314 u90 90) u91 91),Z551,Z551⟩,⟨Z1650,(R Z6993 u28 28),Z1650,Z1650⟩,(R (R u114 Z2610 114) u122 122),Z3825⟩,⟨⟨Z774,(R Z5483 u91 91),Z774,Z774⟩,⟨Z1834,(R Z7589 u28 28),Z1834,Z1834⟩,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z4796 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4991,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u69 69),Z5736,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u121 Z2119 121),Z3417⟩,⟨⟨(R u1 Z389 1),(R Z5173 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6779,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,Z2403,Z3619⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1700 65),(R Z7072 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2655,Z3876⟩,⟨⟨(R Z807 u79 79),Z5540,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1868 u108 108),(R Z7743 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5034,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,Z5819,Z1107,Z1107⟩,(R u107 Z2226 107),Z3458⟩,⟨⟨Z452,(R Z5220 u91 91),Z452,Z452⟩,⟨(R Z1498 u125 125),Z6884,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u44 Z2472 44),Z3677⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1749,Z7203,Z1749,Z1749⟩,Z2729,Z4485⟩,⟨⟨Z869,Z5604,Z869,Z869⟩,Z1927,(R u62 Z3191 62),Z4887⟩⟩,⟨⟨⟨Z247,(R (R Z5090 u84 84) u91 91),Z247,Z247⟩,⟨(R u7 Z1148 7),Z6031,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u44 Z2260 44),Z3522⟩,⟨⟨(R Z491 u90 90),Z5269,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1579 u63 63),Z6903,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 (R u114 Z2538 114) 121),Z3739⟩,⟨⟨(R Z703 u110 110),(R Z5446 u91 91),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z7401 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u62 Z2780 62),Z4746⟩,⟨⟨Z943,Z5648,Z943,Z943⟩,(R Z1975 u110 110),(R u127 (R u126 Z3294 126) 127),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4971,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5705 u56 56) u120 120),Z1032,Z1032⟩,(R u72 Z2069 72),Z3372⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6738 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3579⟩,⟨⟨(R u44 Z559 44),(R (R Z5322 u90 90) u91 91),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1656,Z7038,Z1656,Z1656⟩,Z2619,Z3837⟩,⟨⟨(R Z782 u8 8),(R Z5492 u91 91),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u44 Z1838 44),(R Z7594 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u57 Z2939 57),(R Z4803 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z5761,Z1079,Z1079⟩,(R u121 Z2126 121),Z3427⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R Z6796 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2425 u63 63),Z3641⟩,⟨⟨(R Z598 u108 108),(R Z5356 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1706,Z7084,Z1706,Z1706⟩,(R Z2663 u123 123),Z3881⟩,⟨⟨(R u1 Z823 1),Z5559,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1893,(R u57 Z3022 57),(R (R Z4846 u56 56) u120 120)⟩⟩,⟨⟨⟨Z155,(R (R Z5048 u56 56) u120 120),Z155,Z155⟩,⟨Z1125,(R (R Z5832 u56 56) u120 120),Z1125,Z1125⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3475⟩,⟨⟨Z460,Z5240,Z460,Z460⟩,⟨(R u126 Z1541 126),Z6888,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2501 u108 108) u110 110),Z3692⟩,⟨⟨Z654,(R (R (R Z5409 u56 56) u90 90) u120 120),Z654,Z654⟩,⟨(R u114 Z1755 114),Z7240,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2748,(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R Z887 u50 50),Z5610,(R Z887 u50 50),(R Z887 u50 50)⟩,Z1934,(R u126 Z3208 126),(R (R Z4901 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5100 u84 84) u91 91),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1187,Z6081,Z1187,Z1187⟩,Z2295,Z3531⟩,⟨⟨Z499,Z5275,Z499,Z499⟩,⟨Z1614,Z6919,Z1614,Z1614⟩,(R u121 Z2547 121),Z3756⟩,⟨⟨(R u7 Z713 7),(R Z5452 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,Z7439,Z1822,Z1822⟩,(R u126 Z2806 126),(R Z4756 u84 84)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z5659,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,(R u7 Z1986 7),Z3318,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4977,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R (R Z5714 u56 56) u120 120),Z1049,Z1049⟩,Z2083,Z3380⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z5152 u84 84),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1358,Z6742,Z1358,Z1358⟩,(R u62 Z2358 62),Z3596⟩,⟨⟨Z574,(R Z5330 u90 90),Z574,Z574⟩,⟨(R u1 Z1663 1),Z7044,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2635,Z3860⟩,⟨⟨Z797,(R Z5504 u91 91),Z797,Z797⟩,⟨Z1850,Z7607,Z1850,Z1850⟩,(R u57 Z2944 57),(R (R (R Z4810 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5010,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1089,Z5769,Z1089,Z1089⟩,(R u44 Z2149 44),Z3443⟩,⟨⟨(R u65 Z427 65),(R Z5195 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,Z6813,Z1481,Z1481⟩,(R u127 Z2430 127),Z3647⟩,⟨⟨Z621,(R (R (R Z5370 u56 56) u90 90) u120 120),Z621,Z621⟩,⟨Z1725,Z7100,Z1725,Z1725⟩,Z2675,Z4213⟩,⟨⟨(R u65 Z847 65),(R (R Z5569 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1905,(R (R (R Z3118 u108 108) u122 122) u123 123),Z4854⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5066 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u7 Z1132 7),Z5845,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R u107 Z2241 107) u123 123),Z3501⟩,⟨⟨Z473,Z5248,Z473,Z473⟩,⟨Z1553,Z6892,Z1553,Z1553⟩,(R (R Z2506 u108 108) u110 110),Z3710⟩,⟨⟨(R Z676 u30 30),(R Z5427 u91 91),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1760,(R Z7255 u28 28),Z1760,Z1760⟩,Z2761,(R Z4733 u84 84)⟩,⟨⟨Z917,Z5625,Z917,Z917⟩,Z1945,(R u127 Z3247 127),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z5115 u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R Z1207 u8 8) u56 56),Z6713,(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,Z2313,Z3550⟩,⟨⟨(R Z518 u43 43),Z5290,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1634,Z6932,Z1634,Z1634⟩,(R u114 Z2587 114),Z3764⟩,⟨⟨(R u7 Z720 7),(R Z5462 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1826 44),(R Z7491 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u126 Z2818 126),Z4774⟩,⟨⟨Z974,Z5667,Z974,Z974⟩,(R u7 Z1993 7),Z3325,(R Z4942 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24664 ok24664)
