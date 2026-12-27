import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 1143997876691861528) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933703852101) (lf 1035940071326974004) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 1103512759985618956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7379382255801213173892) (lf 1116976279532273688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 981868288764755992) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 1144034160575987766) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 16442392656) (lf 958549) (lf 958549))) (node (node (lf 11879456905) (lf 109955995058183) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 1008918473160097832) (lf 1466515) (lf 1466515)) (node (lf 12691792317210304249880) (lf 9150539933640156676168) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227907) (lf 747685504442744864) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635262088) (lf 116557561544788) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235326147) (lf 9150485875051465343020) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1117009263874359380) (lf 1843297) (lf 1843297)) (lf 3244337))) (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 954846689523826712) (lf 11476983971) (lf 11476983971)) (node (lf 13490487432) (lf 1144034160575987764) (lf 13490487432) (lf 13490487432)) (node (lf 109412288176132714901618730) (lf 134700912476192) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 9887797105876965343236) (lf 125353654517800) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 94561624227880) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 8043681241621995257920) (lf 1745107) (lf 1745107)) (node (lf 2089207) (lf 828752500516749320) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 136348770959414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 119853881704488) (lf 16644513944) (lf 16644513944)) (node (lf 999920078253867210) (lf 9371972920119112007752) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 792724800862027814) (lf 3178765) (lf 3178765))) (node (node (lf 14832328845) (lf 1117012562409111563) (lf 14832328845) (lf 14832328845)) (node (lf 97926090784102505085681668) (lf 981879283881033772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 1144034160576118874) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 1143997876691976216) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 954868679756480566) (lf 1679437) (lf 1679437)) (node (lf 2097390) (lf 1103512761596231716) (lf 2097390) (lf 2097390))) (node (node (lf 647215) (lf 981879286095626284) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 125351036878888) (lf 7449600047) (lf 7449600047)) (node (lf 51132995510293) (lf 9150539929242110165056) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105589) (lf 101164197412872) (lf 2105589) (lf 2105589))) (node (node (lf 84022336846697872777953286) (lf 1008916277022687304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575583) (lf 139646433312808) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 9150566957436944203852) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 999900284157935664) (lf 3326229) (lf 3326229))) (node (node (lf 6375596059) (lf 1144037459110920203) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 109955995058228) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 1117019159479009382) (lf 15504007331) (lf 15504007331)) (lf 3244363))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 126455515504774) (lf 900803495471939608) (lf 126455515504774) (lf 126455515504774)) (node (lf 120960037978252) (lf 1035940071326974006) (lf 120960037978252) (lf 120960037978252)) (node (lf 679987) (lf 134703329247300) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 116557561364532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 981890277923356712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254830104774) (lf 1035933474525855808) (lf 135254830104774) (lf 135254830104774)) (node (lf 1153061708849987774) (lf 999900281742016524) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 48929945329673) (lf 1035940071326973963) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197744817) (lf 1008900880973873196) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913288357382577569822) (lf 8486484175180238897236) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277089) (lf 12348883024) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293663) (lf 136347495776267) (lf 53330676293663) (lf 53330676293663)) (node (lf 127007083520195) (lf 105560230330420) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616103) (lf 134699301863432) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)))) (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 7822194189957278826520) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 981901273039798324) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273269289) (lf 1103489670777962516) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1138699) (lf 3489988615) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1008889886529028120) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1117015860944044086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 16442523736) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 112155286749195) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1117004865827602472) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52233044189259) (lf 8486484168583169130568) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326211) (lf 828753601907441700) (lf 3326211) (lf 3326211))) (node (node (lf 10671579283) (lf 1117009265149542484) (lf 10671579283) (lf 10671579283)) (node (lf 8338874188302428700867) (lf 918828889097732140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 8486511200076538052698) (lf 53332690018385) (lf 53332690018385)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 1035911484024455192) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1117015860944044084) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324271) (lf 1103473179177041956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11611021453) (lf 136348502523944) (lf 11611021453) (lf 11611021453)) (node (lf 95119165653132) (lf 954857684640038952) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794259) (lf 9150485886046581620800) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 828753600028393480) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29138736029701) (lf 1008911876090232839) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819259547) (lf 1035951066443415592) (lf 12819259547) (lf 12819259547)) (node (lf 999919527894007962) (lf 1144024264971468872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 909828290939273254) (lf 3293453) (lf 3293453))) (node (node (lf 87971266199692) (lf 1026943867054456843) (lf 87971266199692) (lf 87971266199692)) (node (lf 112713432342723) (lf 8486511174787770613804) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 8265006119719660945432) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688525) (lf 918844280247222326) (lf 51132458688525) (lf 51132458688525)) (node (lf 2097328) (lf 1103489671985922086) (lf 2097328) (lf 2097328))) (node (node (lf 1302673) (lf 1026915282369413164) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 139646432870440) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 8486484164185122619456) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089087) (lf 8781541966586139164680) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 109960223342664) (lf 10671562903) (lf 10671562903)) (node (lf 17114325167) (lf 918828887084269612) (lf 17114325167) (lf 17114325167)) (node (lf 1810645) (lf 1008918473831350348) (lf 1810645) (lf 1810645)) (node (lf 3277079) (lf 104465953521726) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 1117018060974129252) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 123151745204276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604255219359170596) (lf 134701315481638) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3490125))) (node (node (node (lf 1122439) (lf 83572212170776) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 8043699234030272217112) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 981901273039798326) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 16443179096) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 123154631229492) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 105560230330408) (lf 12953460911) (lf 12953460911)) (node (lf 135254830006422) (lf 1144019866924957760) (lf 135254830006422) (lf 135254830006422)) (node (lf 2105599) (lf 828750302298767380) (lf 2105599) (lf 2105599))) (node (node (lf 88520954929289) (lf 1117004867103031372) (lf 88520954929289) (lf 88520954929289)) (node (lf 1153027620231119024) (lf 1144008871808253996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025195679) (lf 8412724220483030745172) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 130854232637544) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 774702701744554008) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503777987) (lf 954873077803057204) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798886) (lf 1103466580496564236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 8486276976612030644248) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 116555346772020) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 134700241584150) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 614411) (lf 109960223064104) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1026904285038542872) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632368042000) (lf 1144039658134208566) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147447) (lf 6272523563778688778248) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 119855827861558) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 1026937269984591912) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 8412724213885960978504) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 792723701350400036) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 1026940570868416602) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021443) (lf 8265096202707324796972) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517712) (lf 8486529214475047567450) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 900803493190090776) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 1144039658134208564) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538181550126) (lf 1103486373316771876) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 13758472325) (lf 139647305891880) (lf 13758472325) (lf 13758472325)) (node (lf 3288719399) (lf 1144008871808172072) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8265060184905422045248) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 8781397851398063046664) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981044251920580612) (lf 918844284206678088) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12752142490) (lf 1035953265466703912) (lf 12752142490) (lf 12752142490)) (node (lf 6241869901) (lf 8412670172889455689804) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 101166210678822) (lf 3244303) (lf 3244303))) (node (node (lf 120957017686156) (lf 123154362876000) (lf 120957017686156) (lf 120957017686156)) (node (lf 125907840311491) (lf 1026915280154820652) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 1117015860944126048) (lf 6778806307) (lf 6778806307)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546787) (lf 9150449835259330035736) (lf 30239321546787) (lf 30239321546787)) (node (lf 12249052440094493458444) (lf 1026930672914726966) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 974947) (lf 134701315325990) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 94567328989228) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 123151745204264) (lf 12819226791) (lf 12819226791)) (node (lf 1098995421161226388) (lf 8412724209487914467392) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529086) (lf 720652912099065868) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143619768341) (lf 1117002668079775816) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 1026915279751774252) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 9150611993433217990732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 999906881764573252) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 126453166194790) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 136347495350324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 1103469878763061256) (lf 125909316706469) (lf 125909316706469)) (lf 3260753))) (node (node (node (lf 1122313) (lf 83572212269080) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 9150503878454858579992) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 116555346772022) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1103490773510832196) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 126453166161972) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 981894675969933352) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332377) (lf 8265060189303468556360) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018081) (lf 828750302432985110) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349909) (lf 1008922874092453972) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 8412580083304722071596) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 9371954912317672259668) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 108857557385286) (lf 3195179) (lf 3195179))) (node (node (lf 15100813471) (lf 918817891967893528) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453701) (lf 1035937872303685684) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 134702523580428) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 83566508015640) (lf 11208532131) (lf 11208532131)) (node (lf 110514207752328) (lf 1026940568519524404) (lf 110514207752328) (lf 110514207752328)) (node (lf 13355992209000575549514) (lf 1103492969715548186) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1663115) (lf 116557561364520) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 1116976278525526040) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704933395) (lf 136347495776310) (lf 5704933395) (lf 5704933395)) (node (lf 17114800375) (lf 828750301493461000) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 126453166161974) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 1144030862041055272) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584816600607743361050) (lf 9371954905720602493000) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 8191237164420267802660) (lf 3227913) (lf 3227913))) (node (node (lf 10805797005) (lf 1035947767908483083) (lf 10805797005) (lf 10805797005)) (node (lf 55531042054213) (lf 9150539918246993887276) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212065) (lf 1035947768177016922) (lf 123710025212065) (lf 123710025212065)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 1008889885857595416) (lf 29140078338053) (lf 29140078338053)) (node (lf 927853687049044106) (lf 136347495776308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 134701180911652) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 954857684640038919) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 112155286732840) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 8265096213702441074752) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 855785093397463048) (lf 1040507) (lf 1040507))) (node (node (lf 14295441557) (lf 981894679258415176) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956087) (lf 126450951569448) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 9371900864724097204300) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 101166478983210) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 1117015861950873696) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 1116987273641803820) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 9371981942711529554020) (lf 15504023779) (lf 15504023779)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 8043681219631762702360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 1144024264971190326) (lf 120960038027460) (lf 120960038027460)) (node (lf 1007699) (lf 134701583761450) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 1144008872681259052) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 136347495350312) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967005335) (lf 9371954901322555981888) (lf 14967005335) (lf 14967005335)) (node (lf 140204310388927) (lf 882806691430170636) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48930482233367) (lf 981896878281670732) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926222913568) (lf 900814488306368556) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364451407) (lf 1144026463994724428) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326235) (lf 111063023091786) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 1117019160754192486) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 981890277923356724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788124324) (lf 134702523547656) (lf 134155788124324) (lf 134155788124324)) (lf 3375445))) (node (node (node (lf 79791760605869320014209030) (lf 1026904287253135384) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 58826892337187) (lf 954846691000483864) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893198023) (lf 1026940568519524406) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 134703328591940) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9731940489) (lf 9329000500) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 109958276907048) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 8265096218100487585864) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 882806692369694746) (lf 17248821441) (lf 17248821441))) (node (node (lf 720660063086346376) (lf 1035944469373550603) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033746499) (lf 7822320301741961707564) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 9371972926716181774420) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 111057654448202) (lf 3440941) (lf 3440941))) (node (node (lf 15100813465) (lf 1026904284635398168) (lf 15100813465) (lf 15100813465)) (node (lf 44535120453641) (lf 954875276826345524) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108012517094375590) (lf 1103492968776024076) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244383))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 123705863905425) (lf 774702702281457688) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874309) (lf 112157300195380) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 1103469879568367636) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900799099506311300) (lf 1116976278524854283) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 9150566928849641881624) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 1026943867054456886) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 134705073340496) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 109960223064118) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 1026932871938015272) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900403601361141784) (lf 9371900862525073948744) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3252619) (lf 101165807894560) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 1117009263874179079) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 7822338316140471222316) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051161) (lf 1144030862041235540) (lf 53332690051161) (lf 53332690051161)) (lf 3309873))) (node (node (node (lf 1138823) (lf 3506539) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 981868287690702872) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1026943867054456884) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 134700912541728) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 126450682626059) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 864785690750451752) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 8265042170506912530496) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 738665112659066888) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 900825483422728199) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 1117012562409111592) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253867162) (lf 9150620998433449492552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 855785095410728998) (lf 3195149) (lf 3195149))) (node (node (lf 10805747853) (lf 1117012563684425818) (lf 10805747853) (lf 10805747853)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564941984) (lf 9372063002007264231514) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 7379562404179991855128) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1008911876090232886) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181819056) (lf 101166210785318) (lf 17181819056) (lf 17181819056))) (node (node (lf 81605370723245044590002182) (lf 1008900883591462956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 126450682724392) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632900) (lf 9371900858127027437632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105565) (lf 891787498379329544) (lf 2105565) (lf 2105565))) (node (node (lf 10256524826167014998022) (lf 1026930675532202056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114341567) (lf 1144050653250650152) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 9371927886321861476428) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 101166881767472) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 1035953265466703883) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 112155286749236) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1144040757645885542) (lf 1876069) (lf 1876069)) (lf 3342667))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 9150485864056349065240) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 112157300195382) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 134703463465030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 119855827861556) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 1008911876090232872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122059885166742) (lf 9150620994035402981440) (lf 122059885166742) (lf 122059885166742)) (node (lf 1153061708313116862) (lf 101164465848332) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 48930482233353) (lf 112157300195339) (lf 48930482233353) (lf 48930482233353)) (node (lf 141300197744801) (lf 1026915279751790636) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321435) (lf 981901274113589332) (lf 15101321435) (lf 15101321435)) (node (lf 3326241) (lf 12348883032) (lf 3326241) (lf 3326241))) (node (node (lf 53328528744465) (lf 136348770959466) (lf 53328528744465) (lf 53328528744465)) (node (lf 13893181639) (lf 1116998268757737524) (lf 13893181639) (lf 13893181639)) (node (lf 57731273252903) (lf 134699301928968) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)))) (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 8043555118842196099096) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 1008922871206674484) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 134700107366420) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 106507) (lf 3489988619) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 1144037459110920246) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 134705073422430) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 116553870131207) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 1144026463994478632) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 51133398278219) (lf 981894677043822664) (lf 51133398278219) (lf 51133398278219)) (node (lf 3416479) (lf 747687705076613156) (lf 3416479) (lf 3416479))) (node (node (lf 1302683) (lf 1008926172358901850) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 1008926170412744794) (lf 53332690018337) (lf 53332690018337)) (lf 3473717))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 83569997676568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1144037459110920244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 1103475378200330276) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758505101) (lf 136347495235595) (lf 13758505101) (lf 13758505101)) (node (lf 96768634421388) (lf 981879282806915112) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728707) (lf 9371846814931498893376) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 7305658325498614562824) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801155093) (lf 1035933474257109003) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819194011) (lf 123152416636968) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 9372062992111659581512) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 101166210482214) (lf 3326221) (lf 3326221))) (node (node (lf 120957017735316) (lf 1026943869671735392) (lf 120957017735316) (lf 120957017735316)) (node (lf 117111478853827) (lf 1008900881645305900) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 9371972933313251541088) (lf 6913040483) (lf 6913040483)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 8412580072309605793816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 954873077803057206) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 1103490771497566246) (lf 958563) (lf 958563))) (node (node (lf 1433745) (lf 1035922481624170540) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 109955995058216) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 981890278997311552) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975227999) (lf 74772696924168) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10671546515) (lf 1117002666804314119) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 954857684640104492) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 9150593979034708475980) (lf 1810637) (lf 1810637)) (node (lf 3293463) (lf 909834889216999492) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 1117018059967332363) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 125351036895284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678058756990325784612) (lf 1103458883646619656) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178833))) (node (node (node (lf 1237127) (lf 774702707851493400) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 8265060162915189489688) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747535) (lf 1008922871206674486) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 134705074077790) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 125353386082356) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 1116998268757737512) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568218308758) (lf 9372062987713613070400) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249067233) (lf 828753600833699860) (lf 17249067233) (lf 17249067233))) (node (node (lf 101715631349911) (lf 981901276328181844) (lf 101715631349911) (lf 101715631349911)) (node (lf 1153027620231119008) (lf 7822284272944942678060) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321423) (lf 8486511196778003169364) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 8191246185913173721150) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225552) (lf 83566373699608) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503843527) (lf 981894675969933364) (lf 15503843527) (lf 15503843527)) (node (lf 108203214755541699262988326) (lf 1103469879031496716) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 774702705905336344) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745161) (lf 1117009263874179124) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076801099) (lf 1103472078994309146) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155211) (lf 109960491499560) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 9150611964845915668504) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 126450951569462) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 6493884492663606050824) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 123154362794038) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 1035944469373550632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961290) (lf 8486511190180933402696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 855785095276511268) (lf 3383707) (lf 3383707))) (node (node (lf 1794203) (lf 1026940568519524363) (lf 1794203) (lf 1794203)) (node (lf 46734412161093) (lf 8412670155297269645356) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517664) (lf 1026940568922259546) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 918817891968008216) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410282221763) (lf 126450951569460) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718439) (lf 1103489671851704356) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835717) (lf 94561490010119) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 3624304680) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 9150503900445091135552) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 6494019600652427411464) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268876947) (lf 918844284475113544) (lf 10268876947) (lf 10268876947)) (node (lf 12752076954) (lf 125351439925288) (lf 12752076954) (lf 12752076954)) (node (lf 6510321749) (lf 8486457149184428113996) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 1071957877524906022) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 123152416636939) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 9150611975841031946284) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1144037459111002208) (lf 7181492323) (lf 7181492323)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 9371810764144247308312) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052438445024641036) (lf 1035937872303685686) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 974931) (lf 1103512761730449446) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 1116987274648551468) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 125351036895272) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 8486511185782886891584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 8191093036038052151308) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 13745439023113) (lf 1144024265575612488) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 94565113954348) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034719) (lf 9150621000632472748108) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244315) (lf 108863999901766) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 1117019159478976519) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 139646432886836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 134155788370116) (lf 1103472077786349576) (lf 134155788370116) (lf 134155788370116)) (lf 3293521))) (node (node (node (lf 79790579942186610048679940) (lf 864774695634010119) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 8265096191712208519192) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 1117009263874179126) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 134703328395332) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 7113965575) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1008916274136809512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 8412634141893413404744) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 828753600967917590) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094446217) (lf 1026937272333533268) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 8486367059599694495788) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 8486529211176512684116) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 108858631127110) (lf 3309867) (lf 3309867))) (node (node (lf 123705863954585) (lf 954846689523728408) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933166964805) (lf 109958276907060) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720846534) (lf 1103486371706159116) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 864774695634239512) (lf 11476967587) (lf 11476967587)) (node (lf 110514207752328) (lf 1035947767908483124) (lf 110514207752328) (lf 110514207752328)) (node (lf 13355992209000575549482) (lf 1103472079396962336) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1155085) (lf 119856096297000) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 1143997876692402200) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107586627) (lf 139646433312822) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 136347495350279) (lf 10403111059) (lf 10403111059)) (node (lf 12886417560) (lf 1008926169741606952) (lf 12886417560) (lf 12886417560)) (node (lf 104576584825607806998102042) (lf 8486529204579442917448) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 999889283538616356) (lf 3260681) (lf 3260681))) (node (node (lf 14832378011) (lf 1035947770391609434) (lf 14832378011) (lf 14832378011)) (node (lf 55531042086981) (lf 9371900847131911159852) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 9150621008329054142554) (lf 141302345490593) (lf 141302345490593)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1026904284635512856) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300426) (lf 139646433312820) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114718383) (lf 134701180977188) (lf 17114718383) (lf 17114718383))) (node (node (lf 647185) (lf 954857688062918700) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 116553870114856) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076869) (lf 8412670166292385923136) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007723) (lf 891813890416492552) (lf 1007723) (lf 1007723))) (node (node (lf 14295408773) (lf 1008916274136809479) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 1117019159478976552) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853205) (lf 8265123241897275113548) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 999900283755282474) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 1117015860944044043) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 1144008871808679980) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 1117018059967381604) (lf 15369789635) (lf 15369789635)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 95668720124038) (lf 8265042148516679974936) (lf 95668720124038) (lf 95668720124038)) (node (lf 112713499443340) (lf 954875276826345526) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007667) (lf 1103489672657010736) (lf 1007667) (lf 1007667))) (node (node (lf 1433759) (lf 9060139060) (lf 1433759) (lf 1433759)) (node (lf 35737416622125) (lf 139646432886824) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577716423) (lf 8486529200181396406336) (lf 16577716423) (lf 16577716423)) (node (lf 140203773386943) (lf 909828289194442764) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 48929945346057) (lf 1008918475777507404) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389105) (lf 918828887084285996) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451359) (lf 9372062994310682837068) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 111063023157322) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 1144040757645852683) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106405347334) (lf 1008911876090232884) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892455) (lf 1103486371437723656) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 110510650499205) (lf 1035911484024225803) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994466657705893576714) (lf 9150539907251877609496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 1035947767908483126) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 1103512763743715396) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 136348502523956) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 1117002666804314152) (lf 3691405347) (lf 3691405347)) (node (lf 53332287234073) (lf 8412670170690432434248) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162371) (lf 999900282681540634) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 116555346771975) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13356277955) (lf 8043681230626878980140) (lf 13356277955) (lf 13356277955)) (node (lf 17114587343) (lf 1035944469642133588) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 6980042832) (lf 3457325) (lf 3457325))) (node (node (lf 12953329809) (lf 1035911484024356888) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745223) (lf 981896874993221684) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720617126) (lf 134699570298892) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 7379472332187444281368) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120437257) (lf 1117004865827602484) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 1103472078591655956) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900803497552822404) (lf 1116976279800709144) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452195) (lf 8412724187497681911832) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412365) (lf 1035951066443415606) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 16442523728) (lf 2040053) (lf 2040053))) (node (node (lf 792721505079361672) (lf 109955995058187) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387172460461703204) (lf 1035940071326973992) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 8265123239698251857992) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 909815091028377632) (lf 3260675) (lf 3260675))) (node (node (lf 1270031589404983306) (lf 1117009264881107028) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14161633475) (lf 8043699245025388494892) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051153) (lf 9372062998708729348180) (lf 53332690051153) (lf 53332690051153)) (lf 3375413))) (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 1008889885857579032) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 1035951066443415604) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324327) (lf 1103503965234642976) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797121270329483274) (lf 126453166161960) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 96768634470564) (lf 900814488306286632) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 8412616123096857378880) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 6272640657369000624136) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029715) (lf 900825487650652224) (lf 29138736029715) (lf 29138736029715)) (node (lf 136352328261784) (lf 1144034160575987752) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253801626) (lf 9371981927318366765128) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 882806693175001126) (lf 3244301) (lf 3244301))) (node (node (lf 14832378005) (lf 1144034161448697946) (lf 14832378005) (lf 14832378005)) (node (lf 97926681115941660810297348) (lf 9371927868729675431980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589668512) (lf 8486529217773582450784) (lf 140752589668512) (lf 140752589668512)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 7822284261949826400280) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 1026926274868150326) (lf 44535388921869) (lf 44535388921869)) (node (lf 1949872) (lf 134702523793446) (lf 1949872) (lf 1949872))) (node (node (lf 1187979) (lf 1008900880973791243) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 7113965608) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632852) (lf 8265123235300205346880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007261) (lf 891787498916200456) (lf 2007261) (lf 2007261))) (node (node (lf 87421443301523) (lf 1035937874518523976) (lf 87421443301523) (lf 87421443301523)) (node (lf 140200686117039) (lf 94561624293420) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843421) (lf 8412724216084984234060) (lf 1843421) (lf 1843421)) (node (lf 3211543) (lf 104465953325118) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 116553870131252) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 9372063008604333998182) (lf 57731139018789) (lf 57731139018789)) (lf 3391821))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 9371846792941266337816) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 1117004865827602486) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 134703731900490) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 119856096297012) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1026926274868150312) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830104726) (lf 9371981922920320254016) (lf 135254830104726) (lf 135254830104726)) (node (lf 1148553160883421374) (lf 909804096448970764) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88520954929301) (lf 112159515033676) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288670369) (lf 94565113970732) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 9150566961834990714964) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 130854232637528) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293657) (lf 1144050653250650123) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486189767) (lf 1144019866924613684) (lf 127007486189767) (lf 127007486189767)) (node (lf 65428391780423) (lf 134699302060040) (lf 65428391780423) (lf 65428391780423)) (lf 3178841)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8264916047727113371672) (lf 2885984291) (lf 2885984291)) (node (lf 57730333810761) (lf 1026937269984591924) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 1103473178237517846) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 221195) (lf 9328558120) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 9371954879332323426328) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 125351439925302) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 134706147213416) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 116557292929078) (lf 5570207763) (lf 5570207763)) (node (lf 34638307680295) (lf 981901273039798312) (lf 34638307680295) (lf 34638307680295)) (node (lf 51133398212635) (lf 9150566955237920948296) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 8781397866791225835556) (lf 3449251) (lf 3449251))) (node (node (lf 14698143899) (lf 1008926169741606923) (lf 14698143899) (lf 14698143899)) (node (lf 42336097181763) (lf 9371864818334892130348) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332689952801) (lf 9150593986731289870426) (lf 53332689952801) (lf 53332689952801)) (lf 3506485))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1116976278525083672) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 125351439925300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291503) (lf 134702523777060) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552868493) (lf 136348770959400) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1008900880973791272) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 7822338327135587500096) (lf 1728659) (lf 1728659)) (node (lf 1693419988130267224) (lf 7453232278088559411208) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46732801122309) (lf 1035933476740448320) (lf 46732801122309) (lf 46732801122309)) (node (lf 12013887643) (lf 1117015860944044072) (lf 12013887643) (lf 12013887643)) (node (lf 6510321755) (lf 8043735291414593568844) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 101166210547750) (lf 3162383) (lf 3162383))) (node (node (lf 120957017735308) (lf 1035951068658057312) (lf 120957017735308) (lf 120957017735308)) (node (lf 125907571876035) (lf 9150593961442522431532) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 1035951066711900256) (lf 7181475939) (lf 7181475939)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 8486367048604578218008) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249052440094493458500) (lf 981894675969933366) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 958547) (lf 134701315194918) (lf 958547) (lf 958547))) (node (node (lf 1695889) (lf 94565113888775) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 116553870131240) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653364932) (lf 9150566950839874437184) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826438225983) (lf 74773770665992) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 711652314142883974) (lf 1117002667811340360) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019871287591070) (lf 981879282806980652) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1826911) (lf 9371954907919625748556) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 107764488208452) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 1117018061242564708) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 126450682740788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604253569890156580) (lf 1103463281693196296) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211601))) (node (node (node (lf 1368199) (lf 774702708119928856) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 8412634115505134338072) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 1026937269984591926) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 16443179112) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 125353654517812) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 918844280247222312) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 7822338331533634011208) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067201) (lf 101165002588180) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715094462601) (lf 1008922871206674439) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231053472) (lf 8043645201829859950636) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 17114603743) (lf 1008922871877861460) (lf 17114603743) (lf 17114603743)) (node (lf 3309863) (lf 8781650082664010203198) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919787536) (lf 83566507917336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486430125394151096454) (lf 1008916274136809524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 1103472078054785036) (lf 131407143526599) (lf 131407143526599)) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 9150359763266782461976) (lf 6644097059) (lf 6644097059)) (node (lf 110514274869385) (lf 1144030862041055284) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 1103475377529241626) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 112159514787880) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 9371972893730832941080) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107603027) (lf 1117019159478976566) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 828743704423596040) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 125351036895243) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 116555346772008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961242) (lf 1008916274808094792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 101166076330020) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 1026940571136852058) (lf 14698111123) (lf 14698111123)) (node (lf 55530505183301) (lf 8486457131592242069548) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600452128) (lf 9150612001129799385178) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424567))) (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 954846689523843096) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416439491) (lf 1117019159478976564) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911055) (lf 1103490771363348516) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758734477) (lf 94561490010123) (lf 13758734477) (lf 13758734477)) (node (lf 7449485359) (lf 105557411659816) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 9371864829330008408128) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437688) (lf 828759097586614280) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14295408787) (lf 954873081225707592) (lf 14295408787) (lf 14295408787)) (node (lf 11946770586) (lf 1117018059967332392) (lf 11946770586) (lf 11946770586)) (node (lf 6510321741) (lf 954875278302806092) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 909818391173873702) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 123154631311456) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 9371972904725949218860) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181459523) (lf 9372063005305799114848) (lf 7181459523) (lf 7181459523)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 7527172385566955733016) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249052440094493409292) (lf 109958276907062) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 974899) (lf 134702523826218) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 126450682740776) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653250196) (lf 1008911876761583680) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544365527102) (lf 828753600296828940) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48929945346069) (lf 1144024264971190283) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028256) (lf 1116987273641361452) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701903) (lf 9371981929517390020684) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 108864000032838) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 1117019160485757030) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 918839882200645684) (lf 1630279) (lf 1630279)) (node (lf 134155788370084) (lf 1103475376321282056) (lf 134155788370084) (lf 134155788370084)) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 900803497418096664) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 8412670144302153367576) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1144030862041055286) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 134703328460868) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 9060565044) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1026930672914726952) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 9150503904843137646664) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105569) (lf 101165136805910) (lf 2105569) (lf 2105569))) (node (node (lf 101715631349897) (lf 1026937269984591883) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033730115) (lf 9150449846254446313516) (lf 5033730115) (lf 5033730115)) (node (lf 17114587355) (lf 1026937270387376212) (lf 17114587355) (lf 17114587355)) (node (lf 3375405) (lf 108858631192646) (lf 3375405) (lf 3375405))) (node (node (lf 10805780625) (lf 981868287690604568) (lf 10805780625) (lf 10805780625)) (node (lf 48933703852103) (lf 1117002666804314164) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846502) (lf 1103489670241091596) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 900803493190074392) (lf 12013838499) (lf 12013838499)) (node (lf 110514207752328) (lf 119853881704500) (lf 110514207752328) (lf 110514207752328)) (node (lf 13355992209000575352874) (lf 134702523744288) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 42334217707533) (lf 123154362794024) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 9372062965723380514840) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 1144050653250650166) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 6272631650169745866760) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 136348502523958) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1026940568519524392) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 1026930673317609544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 828755801064947750) (lf 3293449) (lf 3293449))) (node (node (lf 10403094669) (lf 119853881704459) (lf 10403094669) (lf 10403094669)) (node (lf 46734412128261) (lf 8265123224305089069100) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589668572) (lf 9371981937213971415130) (lf 140752589668572) (lf 140752589668572)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 83569997692952) (lf 55528894275589) (lf 55528894275589)) (node (lf 981896882577490058) (lf 1144050653250650164) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1144045712428351662) (lf 1103503965503078436) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 385055) (lf 954857684640038923) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 119852807651368) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076821) (lf 8486457142587358347328) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 101164197216264) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 1008916276754251848) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216672815) (lf 1144040757645852712) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853197) (lf 8412697194487219961932) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 101166479114282) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 1117015862219309152) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 9372062976718496792620) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 1144039658134257764) (lf 15369789603) (lf 15369789603)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 8412616101106624823320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027404) (lf 981896874993221686) (lf 120960038027404) (lf 120960038027404)) (node (lf 811091) (lf 134701986414640) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 109960223064116) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 900825483422728232) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966907031) (lf 9150611986836148224064) (lf 14966907031) (lf 14966907031)) (node (lf 1153061708850118878) (lf 101164465651724) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 18143619751945) (lf 1008918473160097803) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691389089) (lf 954857684640120876) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 8265123246295321624660) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 999910180299456586) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 136347495776263) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1026926274868150324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273482311) (lf 1103489669972656136) (lf 57731273482311) (lf 57731273482311)) (lf 3424597))) (node (node (node (lf 110511187435657) (lf 83571944275992) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 9371900836136794882072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 119853881704502) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 134703462613062) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 136347495333899) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 1144024264971190312) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769369) (lf 8486457146985404858440) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 828752502127362080) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 116557293109332) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624713411) (lf 8265042159511796252716) (lf 13624713411) (lf 13624713411)) (node (lf 17114587295) (lf 9150621005030519259220) (lf 17114587295) (lf 17114587295)) (node (lf 3522861) (lf 130849266401360) (lf 3522861) (lf 3522861))) (node (node (lf 15100813457) (lf 83569997578264) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 1008918473160097844) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 1103503963892465676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 8265006124671624741008) (lf 7527046284777389129752) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57730333745221) (lf 1144026463994478644) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 134702523645972) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900803498022609030) (lf 94567328481320) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 783720904639398026) (lf 8486511163792654336024) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 123152416636982) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 134705073340504) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 112155286749191) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 112157300195368) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52233044189267) (lf 8412697192288196706376) (lf 52233044189267) (lf 52233044189267)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 1117009263874179083) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 8265060173910305767468) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051105) (lf 8412724223781565628506) (lf 53332690051105) (lf 53332690051105)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 1026904284635496472) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 123152416636980) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 134700912672800) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887797121270128132100) (lf 9329000488) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 96768634470540) (lf 918828887084204072) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 8486403099391829803072) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 6494001586253917896712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801122323) (lf 954868683179196480) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819259563) (lf 1026943867054456872) (lf 12819259563) (lf 12819259563)) (node (lf 990912328639266970) (lf 1117002666804592712) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 891813892429758502) (lf 3260685) (lf 3260685))) (node (node (lf 14832377997) (lf 1026943869403299936) (lf 14832377997) (lf 14832377997)) (node (lf 97926681115943860034904068) (lf 8412724198492798189612) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140752589652128) (lf 1026943867457142880) (lf 140752589652128) (lf 140752589652128)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642914) (lf 8043645190834743672856) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 105560230330422) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181819056) (lf 101166210834470) (lf 17181819056) (lf 17181819056))) (node (node (lf 1187975) (lf 1008900883859898412) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 136347495333928) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 8412697187890150195264) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17181868252) (lf 891787499989942280) (lf 17181868252) (lf 17181868252))) (node (node (lf 10268893331) (lf 1035937872303685643) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117023) (lf 864785690750517292) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 8486511192379956658252) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 104465953390654) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 125353654567012) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 119852807667764) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604255219359170628) (lf 1144050653250650218) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3457357))) (node (node (node (lf 581639) (lf 126452897726475) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 7822338305145354944536) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 1144026463994478646) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 16443179088) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 123154362794036) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1035933474257109032) (lf 11879702701) (lf 11879702701)) (node (lf 135254024700054) (lf 1116998268758081600) (lf 135254024700054) (lf 135254024700054)) (node (lf 17249067257) (lf 828744804740546580) (lf 17249067257) (lf 17249067257))) (node (node (lf 84122774184073) (lf 1117004865827602443) (lf 84122774184073) (lf 84122774184073)) (node (lf 869299194036617376) (lf 1116987273641377836) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862875) (lf 9371927890719907987540) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 122058139566174) (lf 3162407) (lf 3162407))) (node (node (lf 10625612834976808763408) (lf 1144050654123114616) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15503794375) (lf 918844280247222324) (lf 15503794375) (lf 15503794375)) (node (lf 61029808136231) (lf 1103464381473275916) (lf 61029808136231) (lf 61029808136231)) (lf 3227993)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 3422855203) (lf 8412490000317058220056) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852041) (lf 1035944469373550644) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 134702523662358) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 352267) (lf 9328574504) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 8486529178191163850776) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 1117018059967332406) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 6051162634893771505672) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 116553870131211) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 1008922871206674472) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 9371927884122838220872) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 1008926172627337306) (lf 1269907) (lf 1269907)) (node (lf 46734412128323) (lf 8043735273822407524396) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332287299617) (lf 9371954915616207143002) (lf 53332287299617) (lf 53332287299617)) (lf 3522869))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 29140078338083) (lf 1143997876691959832) (lf 29140078338083) (lf 29140078338083)) (node (lf 113813212455107) (lf 1117018059967332404) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503516619794991923246) (lf 101166076616740) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11610988677) (lf 139646432772107) (lf 11610988677) (lf 11610988677)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8043699256020504772672) (lf 14698569923) (lf 14698569923)) (node (lf 140754200477940) (lf 747672311913824264) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10182836929063844724740) (lf 1116998268757737483) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12752142506) (lf 1144037459110920232) (lf 12752142506) (lf 12752142506)) (node (lf 6241869909) (lf 8265096220299510841420) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 999900283486847014) (lf 3211535) (lf 3211535))) (node (node (lf 120956615032972) (lf 1035951066443415563) (lf 120956615032972) (lf 120956615032972)) (node (lf 117111747289283) (lf 9371954890327439704108) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 9150621011627589025888) (lf 6778806339) (lf 6778806339)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 864774698452910104) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 1008916274136809526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1007735) (lf 1103503965637296166) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 94565113888779) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 119852807667752) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269653364884) (lf 9371927879724791709760) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544902529118) (lf 74773770731528) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253401) (lf 1117002666804314123) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 1008900880973856812) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 1026932872340865100) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 107764488273988) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 126450951569419) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 7113982004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604255219358924836) (lf 1103466580228128776) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3244369))) (node (node (node (lf 1630343) (lf 83571943833624) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 8486421091800106762264) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 1035944469373550646) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 134702925938750) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 126450682724363) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 954873077803057192) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 8043699260418551283784) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105593) (lf 909808493958610964) (lf 2105593) (lf 2105593))) (node (node (lf 88520954912905) (lf 1008922871206674443) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027619828400288) (lf 8265006130714777223212) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321375) (lf 9150593983432754987092) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 107758045757508) (lf 3162411) (lf 3162411))) (node (node (lf 10805829785) (lf 900803493189976088) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 1026930672914726964) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 1103473177566429196) (lf 135805726941383) (lf 135805726941383)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 9371720692151699734552) (lf 6644129827) (lf 6644129827)) (node (lf 13490503876) (lf 1008926169741606964) (lf 13490503876) (lf 13490503876)) (node (lf 58830516477995) (lf 134702523695130) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 116557292929064) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 9150620972045170425880) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5704933443) (lf 1144040757645852726) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 828744803935240200) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 126450682740747) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1117009263874179112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357895706) (lf 9150593976835685220424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 101166076461092) (lf 3211529) (lf 3211529))) (node (node (lf 10805797013) (lf 1035947770123173978) (lf 10805797013) (lf 10805797013)) (node (lf 42336097181701) (lf 954857686116761644) (lf 42336097181701) (lf 42336097181701)) (node (lf 12986944727638820388896) (lf 9371972930014716657754) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 981868287690719256) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 1144040757645852724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 1103492970386636836) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 94567060127788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 109955995041832) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 8043735284817523802176) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754200461496) (lf 792708308187611144) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10268876933) (lf 981894678989979720) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 1144039658134208552) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 9150539935839179931724) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 1071947978162110502) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 1117015860944044039) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 9150620983040286703660) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459491) (lf 9150621013826612281444) (lf 7181459491) (lf 7181459491)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 7822320290746845429784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1117002666804314166) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007715) (lf 1103489672254357546) (lf 1007715) (lf 1007715))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 7113981992) (lf 1450033) (lf 1450033)) (node (lf 14967005383) (lf 9150593972437638709312) (lf 14967005383) (lf 14967005383)) (node (lf 141304358887615) (lf 855785093665898508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143619768329) (lf 954875280517398604) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047604256) (lf 1144008871808237612) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701855) (lf 1117004865827848268) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 1071965575314260038) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 1117019159478976523) (lf 12819095703) (lf 12819095703)) (node (lf 12027628456416746422278) (lf 954868679756480564) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1099004218327990436) (lf 1103478674856214536) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342675))) (node (node (node (lf 79791760605864921497911300) (lf 1008889885857349639) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 8486457120597125791768) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1008926169741606966) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1103503967650562116) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 7113965579) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1035937872303685672) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 8043735289215570313288) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105537) (lf 828753601236353050) (lf 2105537) (lf 2105537))) (node (node (lf 6789122479188201341064) (lf 1026937272601968724) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5570601027) (lf 9371810775139363586092) (lf 5570601027) (lf 5570601027)) (node (lf 14967070879) (lf 9150611997831264501844) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 111056580640842) (lf 3391789) (lf 3391789))) (node (node (lf 12953329817) (lf 1008889885857480728) (lf 12953329817) (lf 12953329817)) (node (lf 57729796874311) (lf 1144024264971190324) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071983720075411622) (lf 1103490769752735756) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 918817891967991832) (lf 15235063971) (lf 15235063971)) (node (lf 13490503816) (lf 1117012562409111604) (lf 13490503816) (lf 13490503816)) (node (lf 13355992207350703931434) (lf 1103489671583268896) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 9887652990688889487364) (lf 125351036780555) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 94561490010152) (lf 97318390292621) (lf 97318390292621)) (node (lf 12470404363979179180050) (lf 7822320312737077985344) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17114783975) (lf 6493992579054663139336) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 136347495350283) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 1035947767908483112) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410684874907) (lf 9150611991234194735176) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 828759099599880230) (lf 3326217) (lf 3326217))) (node (node (lf 14832328853) (lf 1117012562409111559) (lf 14832328853) (lf 14832328853)) (node (lf 55531042021381) (lf 8486484153190006341676) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958095008) (lf 1117012562409242714) (lf 123709958095008) (lf 123709958095008)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 1116976278525100056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981897982089117834) (lf 900825483422728246) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248936113) (lf 134701181108260) (lf 17248936113) (lf 17248936113))) (node (node (lf 647199) (lf 981879285827190828) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 123151745187880) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 954868681233039424) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915397509212) (lf 101164197281800) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1237015) (lf 1008916274136809483) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 136347495776296) (lf 12953575599) (lf 12953575599)) (node (lf 1810651) (lf 981896876067078220) (lf 1810651) (lf 1810651)) (node (lf 3277077) (lf 855785096081817648) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 1144037459715145824) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 105557411676212) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 9372063007504822370404) (lf 15504007363) (lf 15504007363)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 126455045701766) (lf 8486403077401597247512) (lf 126455045701766) (lf 126455045701766)) (node (lf 990904631520952460) (lf 1008918473160097846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811059) (lf 134702926594110) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 116557292929076) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 954868679756480552) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716375) (lf 9371972915721065496640) (lf 16577716375) (lf 16577716375)) (node (lf 1153061708850118846) (lf 101164465717260) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 48930482233365) (lf 1008918476045942860) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691323553) (lf 981879282806997036) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913288357932668928030) (lf 8412697198885266473044) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244321) (lf 111063023288394) (lf 3244321) (lf 3244321))) (node (node (lf 53328528793625) (lf 136348502524010) (lf 53328528793625) (lf 53328528793625)) (node (lf 13490512067) (lf 1035933474257109044) (lf 13490512067) (lf 13490512067)) (node (lf 61029942616135) (lf 1103490769484300296) (lf 61029942616135) (lf 61029942616135)) (lf 3473749))) (node (node (node (lf 684626317392527492) (lf 83572212711448) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736873683535806474) (lf 8412697165899917639704) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14966972615) (lf 1117012562409111606) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 134703462809670) (lf 958565) (lf 958565))) (node (node (lf 10805715081) (lf 136348770959412) (lf 10805715081) (lf 10805715081)) (node (lf 1466531) (lf 954875276826345512) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 954873079279550536) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 828753601639006240) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278472) (lf 116555346771979) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14161584323) (lf 8412616112101741101100) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161129118) (lf 9371981933915436531796) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178801)) (node (node (lf 15101075617) (lf 1116976278524985368) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 1026932871938015284) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 134699570495500) (lf 66527500755045) (lf 66527500755045)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p36010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a404146b38d0a1aca34dc69b0d5d3eb60288faca17301ac0269048a0e741cc039476b839601ac0b2876aa13b023484e50b78f161dee416877aa16b1bd432450b38dea1672858c06b039605a40a6509b81e6426a0a0c1bf00ca0c440a050af8afe42b625485268f871e643e14fd580a23f5203fc04f00fd1d3e423874ea15700cc1e850a9846e3e5a853c1cb01c1429601a83d0a1470524273473387ce139a061c0c30e66209c3fd855ca1430b3c31e509f80d20144041450d8a2214343dc4fb180a23ec284ec10b030901fe0b3807e8e7f209c39f509b86a2079a84cc48109d542063d887148e5b030c840872ca12f058c0f447bf90921efa84ac0970586038221dc0990875424e17780e0887f026421f50918f96123a847c4050911423681f81ec8e3b0c4438e508b8c261ee283fd07f087d422601c80a2a10b119403083792109421e030908587f20f62841c0a905551cc639880c2a103211c3e5848aa0ff00a407047318e621c6403b47378e6e030a0a1c06102ae050a7d5c58d1f55410638c87cea0631cb4061424d849a0962418c84f1062198a3c0c7190f011db62c6848e8e9702d4154471d80c21c743fe876d04ae004400390308e3b018438e874b208140de061903703d91dce3fe8772a0fb0b2431e47ab906e1eaa83dc247049241e610d82a68f771e643dd507780ae0a8410d82448e5f1cbc061503b818640ec0c24fab8186123c7d5872ca0eb0b243205073a07e079a838c2ed054d41be03080e5013e01d4836c7190e4905060878140a05301b4814427b811e09ea829c67d20a541ae16e8358a0d31d1c3af50678faa1e6439550658ee61ff4394506381fa0a8c1795061824606aa82fc83d0f3d417602b81aea0b70b1412d50598d52415e35f883b109e213282ac36902e20db23c1c0c901aa1e0a355c67d092a13dc29786aaa0530b148144fe19fc2164a829c68d0d51414642e87ed909e1fb2827c6230c8520f641f883c8fb7213c3ed470b8e161afa826c5ab209717fc7cb485990b6216480b473b8e76212438b504981fe05a403f5047890615fa822c21904891dbe423876e8ed320dc3b4503f8ebe1c6641b87189f9b018c0a14f9b809e3f32391c8490e451dfe3bf82e08f73198c35f8f9b105d1b4e38986d28ee319f438990168ecf21243b8470783fe0dba37ec7670eda1bf438387150f7240fa821c731018540fe81f80768f6b20dc3da504180e600140a04783809e01fa3a3c8370e8d0b8e17187070f0540fe00483d88e87211c3a1503380c640ca815c0c320561c523aac8270ea940f6034807e8ea321243a847b1908e1ec281dc75110921cba81cc75b03d140de815875aa06b03241795033821e1c0e06187310e061d1c0a1476b822605323a4c749104e1daa818c14100e61d0c4238714a05f1d74816c8490e753efe04c8fbe903b217439ac84f103909363b680c30e0e1cd2123c247003e09323bfc0c30efe40ae423872ca053086412d408580d20212813c68d0da240967c586a6a0471a4c810c6d10e272164389884b90961afa7c6c68d1f19407e37486330dbd1e5e34483b50a8e1332388c7110f2d3fa634486b2844b088c11286788e1f152c7f446ab898a1f84355870f1085407634486c6a03702ac23050198d1e181435350178d1a401a80ac83b0f0f213c3c3470d907a1c343cf8352a0170b5c1a945958d7e1654805884c8d5f1a1437786aea027087c01b50118d2a1b4a807c1e506a91e4642d8790a01b16443ed900b909e2002804c6890942152409c84cea00f1ae436947898f120d54386879ea00b216442d8784a00715243635001860e3f0635f8fc10f113ffe33e86aa9ffb0bdc12a8312906720cc33147dd907e1f723ecc7d90fd7216c3f54ffb82060bca7fcc6850d5d3fde386879506293fd6198833305fe0a1a7f9c83f0f113fc61b68fef85e20ba40704fed8a9602ac0fe81ac9fd708a416782869fd307ec05581ac9fcf0b2c1434fe58a8e0f0422c4fe38b223f8641e883f1005174e34385d28d631b9c3584fdf8d2a0ce41894fdd803a00cc1e5421d843a086c19a4fdb86620cd47ecc09704360b341434fd786860cc27eac069020201fa7d4c3831f513f4e04c8479070610fa765caff1a6e183469843fb87f63b2c1fb8ec487f73b1c76683fb1d851ad634e86b49fa31bb43634ec7881a0fd47634fcf80de1a8c1f64fcd80d203fc0b780809f970024002800108ce0fd41eb81431f931edc7e3c8270e913f1606980d9006d3f0e35f880d1f8320fc428421f843a087c33c44e38d46138c037847907d93efe23d843e9f7b1a743574fbb8c8219241648fb9890603827dbc54308b93ed6336867309c91ade37986b69f6715442ca4fb181fe01a40ba807e8fef211c3fb4faf8a8611827d6c0690202020a7d5c8470f953ea604c8479086d13a6274866f09c53dfe35f8353109a213c3ce470b90a21c343c4884d0e1620ec7bf4fa78d2213f43554fa58cd23e8e2a586c69f4314c435e84271f3f144c7cec6bf0fd63e6e42d884a9f331af4213861c9f2f19f435485c91f2b20ec405c84f10153e4e2a186c69f231af429884270a313e3e29685149f1b1aa43688f8b90723e2642d88589f0f19cc33785f90be60b4c12d4f858cfa184427c86ac9f0719f434886aa894f129425380369f0319f47bfc6ab0caa0c12353c67d0d4d) (ReplayFast.packedGroup 6 0x131432e917d8c3e273a8bdc4a922f314fc8b051778c3a276c8bac68d1ffd45ce1db8460a2e320ec7ff516f8dee1b1a8b6c6531ffd1876374861ca2d70c1c47751698276134a8b3c5bd0b7600da8aec4ef09860e2c230501d83263e6625485228c3b40744d78f99133214e42b3861c9f3340744d7856d1f31424e17390929f3345743f8881b203a26bc30e854312c2432c04786231f32273a30ec61d0dba459633286c68c3b45743f8881b0c39458e33486c6a27314bc89c51618326148a8adc63b0c72456a8afc63b01c1417e82f8354a2bb40744d7856d0d421b7431c863b22a6219c044915b8b4245660fe81f101c1455e35086e0a2ab206c4175153811a024429585390a82266489c8978a2970cdc1aa501da29614ac299901d12f1452e4e786bb011a0244047914b22a6213442587f3102a187c32e85190a7e26628a9c08d0122023c340864b0c9a25e430f853b104626643f98518a297452c4e786bb109620548a289c322a31a1c363514f8d7e193c7ff514da0ae1a9a8a5c68311dd4526167914784360a1a8a2c091011e44ea8a1c83d103d450682b8ffea27f1fbc89ec83d1ffd1876048808f0c46187289dc5ad0c3d187630e89cea273125428c51378d421b92238c09108e21ef289ac09301f60382899c01d048944c629e8526a25f10ec21f837d1f5d44b639187b2a1030f648408076a2571a1c12451298a8a06c2893d08100e944962b99123895214822d2c5a50d86167a1b0c2c705e60d8436351218cf2087c01b85bb0495447e25485390ac6148288ec0eb008a112c05145ef8bda17bc33c511ba17606a281dc6f10d8d1d2604782b92075050618881410e92095a88cc3810795445e1f38a76a22b04f42a481aca227128426651118c721b72887c4950a25443610e8248a21711a43de51099f820c22883c6a10dd615b43705105807210142258075220741b40505101881e01d438f87d5091d43fe0ec814ca1af013c86b50fd88d61cb2853c06b214d43ee37686dea1f30d0407050f783b63ee287ac4a10f2d43ce2c78488a1e30dcc1eb50ef8bb60fb2876c5370d7d3ee616a8fb8a1d71cf439250878072039484350e988960282873c743218d439601a8248a1c70c143c3879d06a543862c781e8a1bf3f347e38704a1bb0dec1e550db80120f5a834c58b03d241a47e6503981ea40e286cc4bf026140e62c787bd2071435e0b9903ca1ab04c4869c73f0e094196832809e9f7b3ef403c50d18e3201da867c7090f094336028903ca1971a8436e50c982260532863c1bd021e3f32862c5ab1f2d430e1db85d2a1831b6c16a834ca17f3f0c2e6508f86f60f32331c7110cc542261bd83cea10f027c832827ca0df1d1c7e650318d7e1e8c1aa438187020dfc33c502783821ef236bc2d50dae0d32808c6eb0d4215b436e4fbd8e2a1d0c7e64f8f8f221e127c6c531100d3b1e07f816f10b7013c81e4857909a20142c848558f922132429c723013d214601c809e849b019412646d38d721b4a37ec0670df9138e27184e4909f03c4847476d88d21db23b8c6b90ee12126045906e908f1ae47c646b58d0a1ad20a1c1b7028520fe2339086906f022c84448358d72409a419c6b9202120b62078ec680ef018403b407380c201ca03ac06100e901e603080788c431aec310461d8d76187230fc6bb0c3d186e35d861a8c331aec30c451b8d7a146a28bc6bd0a2d144e35e85128b9719fc2e545cd8cfe17320c2c08d0309095e03282568147022c05140a78116029a13fc08f04fd09f6047827c830f02340c343d980ce0f6204fc08b013d10b6048842c87af019c1eb43dd80ce0f721edc06707b5096603282588857024421540a181160282052c08b01490c263418308860f1a0c183430b8d060c2a263c681098d132e34084ca89931a0426444c58d021312182c68306091aa633e86a88d9f1ae436745198d7a146228ac6bd0a2920ae35e8f8e8d5b19f435644c38d02130a368c6b90da11b5635c86d48b9f19fc2e745c78cfe171a2e4c67f0b9120a63428fbc80ff01ac03f4821907e20ca3cac83f0f29203641f880c900f213c41a47c5909e1f123bbc84f0eed1c0641b87008fcf20dc3f3473d906e1cf23dec84720611bee42386fa8f4b211c3de47a38f4a1e8a3c7c7a50f1d1df63d2877c900b201c40247f3900e1fca3f0c8070fc11f2640387c8903720b441047c7905a1f1a407c82d101d1c2642d8708902b216c40d479990b6205224fc799093d209e3cc882a8fff1e643ff47d58f321f523d7c7990f5d1ff63fe88288ff7209c3fd47e9904e1fa23b0c8270ec11bfe42486fe8f5321243d4476590921d9235fc8570d7d213642a86be906b213435f482f90a61afa3ebc8510d7d198e41a86628e1320bc331449f8fae127a00bc709002d1c1638280168e031c0400b46ff8dfe005a37dc6fb002d41ce076806120e542f60da909ca17703e4026903ca0b701b482d504980d241227f4c69d1fd13fae04b8fea9fcf025c7f346b18d0a1ac235bc6850d6d10de04c8436816f024c05b45d58d0e175212dc06d04b510e604c8438887b026421e425f80da097a12ec06d04b909860368260850f025c14344cf8d12133a1f6c06f07d90536035814c810301a4040408780d2021a2ecc6870bb1175e34385d689ab1a2426a44d18d121342266c6890999134e34484d28107)) (q (ReplayFast.packedGroup 6 0x4a0e30c881d0d9d4a0634686a68973197425c85cca4ff16e42e9527d8f9220424e7c5d50ba6017c4e74455905e1f1c22a527b8a5a15442895279816a0a9a93bc3ad077e00da855c01d215549d611a82dd053549ce19c8354a4e33c7479486151e6549be12a8f30a4db16e4935c3e70bf149a63eb8ff30609499e34b85b30f71407e34f901ea4cb1bdc3215263846a173a930c099012a497e29f8524a4bb00b412d525b8a7e481a92cd1c90b2548d62a19234a4af1f842615255812600ac00d8095027a06ba929c54b08b93bee2a88efaa4a3188c368524f90764062926c12b2491492e19b9106a4930c1c3c79247908a3ffa922c0930036025c01682490551490e3068f96a483024c04b82a6a47f1a447cb523d901e1e2a91dc2f7060d48c60498095246148e609181aea46f271445085ff11492716303860d138948d604c809308b948ce2d685c8a46315140ff81aca45f109c30c522d884e144a915c495098948a63429002a44f026404a853b2445489626283070f1e1f8a88ac0930056006c04a91150351488e2518526a44307dc190521f8126025c154521d805a091290dd12b055148661549217803600b41245155a2aa186a907d20f0d5141c6049809720e1485604c8095095215d42945213892a15447d052118d2248427fbcff710bd47ee3c791faa4230c547ff920f8e222112906c8431f05482e2b685a0a413154428a5207813202548565205807201d48368836a40725ac277898ea403024c04a854503f206b28ffc82110bd0dbe176836ea3fb266426146b38de61aca8fdc8450d5147e6165822104b947de20582730b8a2bd28f8c2c523e147d602c80b6a0471ae43129022844f089c1148678a3e719e41148334a3e3086412e51ef82060d9417951ed84ea3cc28f5c0fd053e02da8f4c6930da1479e08181cd01c1479608191e3839e0382866c0ff2199478641e8f8090b3216441c51df9f2a1aa28ebc06b23ad47762d685cca3b7471c07080950669476682b8f82a24f449c1eb51d780de13a28eac039088a02828e9c50f0855474602d813ca39f06f40878184a39b0b1c17951cba082122a8e4c8051099436602490d8a38f025c16680e0a38b0b4412d51c38e7a04c239dc409097e01d439d813090a7214c38b470380c61c0a837c1bd20de1d4c0c251c1841a0a3c13d51bf815a0a9a1ecc4750bbe0f628dec61b23770cdc8dcc277065d46de32886cea36b3fcc3cf51b38ab2189c36751b18a9602d40d851af8b5617223ccc799101146b62a285a093af1bcc36349c38a821332227c44f13ae1bbc4e151ab8ba60e2c26151a9899a19cc2e951a789461e5a8d2c2cd0699468e25184cca3431a148a9519f8b8e203440f5187816a0aaa1e9c65f0b990f261e4802107a5454e37786c693b7016422b89cf86fa0f2a4e1c44f1052275a4d7c2f70f1e0c124ccc7e1109925e62a8852d0b25228e29d84a3099d187641d9174889f25e441d861d13b6414c22788a3138525e622789cf138521ee3ed880b0b8e1974261444f889e26bc37a887b10761fb422789af22a64542263c0b508c1113e43d883b0fda131c3e2844f12f214cc30e89db0cfa1ae440349618a7a02d44a3c193035d113e30e89db011a0244045919f230e46244cc853b09a60e2c1dd83c1128e2584243844ea33f14ac29685351332258425191778782134a43dd177128e18744ed868d10f626bc27c8ffea2ef21ec4d784c70c3a276c3468fff09de25e41dd88ef8942134243dc4c711de15148ce897922ee466c27b887aa33b0eec26a519b83f2465a8ccc1cf1f75465e37a85a6a32b0bdc19c831491df18744ed868d128e23bc7ff517d905e3b4640d861e922f19cc2ea85d300be0dfc1e548ef898e13cc4bc854110cf1284267459f902a1dd2263d195133223bc4bc859f122e124c33984b1095e3b444e184c7107645da263c12310ce02243ed84c70716064c2eb805b043a00da768d17d1076273e39a9145139d228e30688a2922f3b4447789790a6626bc8ca89990a5618744ed917d10723e240c989170a46153480b517da2ee167e76888ef12f214cc4d79195133214ac27b887b0ac607e42cf48efa32a26642518ed10a5623bc4b08535135e064c2b1852291df23bc09c887b02460244047917ca32b3b440918091011e14c4297896112f204e443d88ef22fb465441d87870e6a0c1c32f917ca32b18744ed868d1ffe13fc87a8946a2d71a244954ed19da22664091861d13b619f435c808d0122212c3eb87eb1fe61464330916a9da312a476889af0a7218744ed891703261dc42a68522a3231a1c495c6f50d8d245e19b85390c3a276c0c983310cd61b1c48b86f9067224aa8bfc33706613b46768917f12f13b462508ed0a2c30e2c2664ed19da218744ed868d0a9204e443d84fd1ffe210c40285910a9a15448b089989da345fc4bc8ed109fa402443d518f8776174a768d17f12f2022c8c78999232215342c6853b0946148c0ce81971da1464e2de8036a32345fc4bc861d13b61a347ff883910863e2440286cf0b26188c09c864110f61bdc0f2892aa31f18744ed868d011a02442a8913f0a2d4636250918b8a9213328c4c5510a2d461e04680910926128c28c8998a30b1f844218ffea30702340489139092a46063f787dd098945fe277861d13b61a347ff81230122023c41d87db0e6a) (q (ReplayFast.packedGroup 6 0x4a629e0c4ef09954efe17582aa93af1a144eb53bd85ee499a9ddd09305554e9e9d38620a77321647ff46218b66189431053b78436175a9dac78f060d4c0e9818f82a767206c9d8c8610da14ebe82f8f82a75b0edc20d53ab907a414a9d4cff3060d4e9e410881ea74b19f43408c12a747072407053a185da49929cfc3c508c14e76403883b20a545f635d917ca7371ae4403883b2501237676188dca287450c946539989da13bc68f539789da13bc6935395873247729c9c83b0d4d24d67618934a7233034608938f8cfe4e2a743c8eb271623d2712ce870b12163c712538b8d764e2a9c6c4c50cc20c1a9c5c5ad22f94e2635c93878d1a45029c2d0570d594e0e94093819f062f4a743ce230b1a3a1a9bfc1d109d54df618e8e68a6f713b42778bf4a6ef1ae435d8c3aa6eb13bc2788a2ca1a303c486852a389fa4a8a834c1bb20d11d260df8748a69b03c49a652918bfe4a42004c0f1001149be303926ea12f03b484b4141857a05027dcc0931f714c76085931ca62b010c98a50e981d643a28f3c2c723cd482e375920aa0df043c83751898a5a4622882c0eb220909ee15c827a8edb03d43b6484980722122423c67d108d3ece2968fb2a24714fc891535b8a764d7a9a1c1d526854a962a584c686df1bdc1b7528f867220ca860c1db2181460e2979182906f039441b4fa78cfa3e9a4d9c6e9251d26a602692a48d6f0c6435b48c5a6ee022c04788c513524d6c4d9536da6da4dd405b5379887610e4251837d09a54dde462823b13514dd600f8021050e037c21c40078bce001a9b9c65d0a314dc60c9936f8a4619dc19a536d81960334143803508714dae24182cf01c14da6338832ea6cf08ec14c536582460c2a9b1c83d0d514d860ff91aca6bf064c9a5535d8432096a9adc2990b3e45129acc603046a46ba162c2c504c14d5e018801d049143ee35090faa5e3044c00e8033079e4bc41e653558432097a9a9c00f07ad4d468a18ffea08b19d42fc425980a24112003c00704b13dee24181db0db615fa7b8cf5f1ed2185479e4ecf873647721fdcf7107f53b3619a829d1fb520b67b88ecd105a3b3a7b8cf7b1ee14d3e6be839b1aa54d1601c93449f7301a407c8fb8a69b103c2c7848e84af082c15e8256a697128c29153498cf20e049a3c5c1006d409634690250d9d3f9e1108fe6a68b03944298072a68711ec28e857ea683040c9928206a67f1a8c2f947a983ae0d321b9c40108960114075846706e60fcc3d987b50f521f3c1d084f109114cf63da83d6a5231a3c2d59290a6770bdc3dc5291a5221aa299cc52f092a130a980c83b0a5e125498053378d9e3e2c7ff52fb84164bea8e4d1c90b2d4cc60db9330a66b09142eb53338a96117a980c7db09853b0e9808ec2a66303cc381532f836e4cb60848fcca65706ec0f452ff838a3f32761d2ff1d854ca645183caa64f14f422e53258a8a24aa762c06f0032009c8958e349d8701bc0348ec31d894c8e02080e701414c8637389b89d8701bc034882d1d854c7e2a48866a63b010409840158082039c00a531b8ce6134a98cc06f00da4c5e35185f8a62b0a44051531390821ab2988c55d0ffe1d32987c7a306a54c36037806b0ce619b4275530b8f1e0c2a984c677260f19c427553058d524c0e80a8306a60301bc0348f7b07f64c041fa8ecc9ef70ff47bd530180de01a41fd8ecea5ff01bc7b852fd90b2414a97dc2630499270e25089c2a5f300a400c86890d0e0f3a7bdc3f907fe3dea7bac54722253dce32a83069ee33dc420784111ee93dc67b884131ee54bde41d87db09954bd634e86f11ff1085697589a6842708541098708801b1edc3da8fc7208600347e652f38b72175275bc6730cda139a757ceb71d5d1c7615e871c8bf71e1c18545f78bf619b42fb52f18a8e219a977c41307fa3d52976c3ff1ec545de250854722ed4bae35186fca5d31a3436752e78dd21b1a972c6e91f454b1634f92c4a5c70de42155033837a40ca875c83b21031e1c1824015814243ac0984007802a001c84052e188820f4296fc52d0da54b7638a87b107ad44b689680a0a5b704ac26550e385ee438a373c6e723ad4b66037806b09cd433e86783048f0348f418246e78d3a4b4c3738ff885c31e0417052d381b20354037806b25a615fa357c69d0d5d4b5e037806b0942139a379c6f310514b5648989ad04aa2272969c4a909cd4b4675f81591d2d4b3e0a88e969dd33ba40ab815d1dcd3ba677481531de14b36012801902794b2e19c883306a621963d188649d6f098c75b52c98a7e064c0d552c78f0e0c1a962c06f00da18cc2fd52c384d63a7a960c6e710514afe1a1836ca57b14fc36346b18d321ac295dc26904ca3c3a37ec06f00da0ac62dc85f880131c6c3db83f907ae002403a424d8562093212cc6fd04b10fce1b983f307ad434624490d10f9d4ae602680f901014ade7e283eca56b12041f651118dd24442959c45725630df421b4225844a096a957cfa3016d4ab61ae832ea55712ac1c38678a55314747d452a78a7a10c489252a581f2020a951c1e52543417c356529f8cf24a7623e838708714a6e2b686eb0b394a668ac91aca52f20bc40d8618a52b206c3f85293a25e3eda948c83b1016171a947c6330d3e1b72946c68f0d4d4a2e1cc92898b5a171a912c6530caa4892943c3950c16171a942c1cd238d) (ReplayFast.packedGroup 6 0x2b1223cc38308f210e2a39c41700a6107a9bfd3690dc14c1e983937ea8e331a419c8d66a8df060c28b546d98122f5c5e28c0b18263054a35c55128d30ce43b841c983920734199543b99023e0c6d1542f8c463a1a983c1d303ae4c1c19a537f865e0ccc338937ea81f12549d353e78c1a46fa94bd0fd20a546fe35d85ad1f86172287ec2f721d53a1e35d85ad252d267684991bf01c118868bd862112f70a0c9c84621a2f602d42a5833b04ee108c1418e8727ce26744bd90fd285e1884a1d8974933b2674a07897ea6bf18443028b30a5e34d7c141939126be4bc22fdc5fb1ffd519e32f861ea8cb026425384cd099e0df4a31c135006d4bc61418099281202cc2538fd321ea151c04c84cd09d20f0c1be92f1006d5186a2e945f9a2213fc542545d89f213f452e40b38a8e0f0c0598460a8b703741a654598ca6401aa2bc60b254551563508678a6bf151c9af51698a8e0f0c8b454538cfa19fc61751578dd2455aa28cec312a5513e27c939aa89b3b0c4a649259d862492a25c339275d25267618948a8930a04a0491110dc210fc193834b070a0e1c1be867923b61b140568460a88f037c21f515d89de4574356544599d2504c66a544385ee0c22a20c0b50a9646c40d6812303060c1c3308518a87f0edc952540980525022a1ec1dd06a940ee342903aa7fb0b5c1ac433ba2f63a1c14180b50a963f4c13b842327224f9ca05833b12f643f4a17862128764ff49e98d68a7fb1a3405a854b084615449fe8fff1076210c3f688052312164c0c181dd03594ff64b9809909f213f467d93fd14e950ee341943984ee4e2a310d40b0d0602d47e9842328361884a09913b2167152c85994379b4a50d6351943389c219cc99f543182561aaaa17c683084650bc9c58d78a85f02d421184950d06152c9c5942f216636aaa17c4ef22ba3e0c64850fd8a964684341842321fa50bc9c58d76a85f5074a058423283644ec2a591a1084650bc9e98da8a85f33742a893d90fe6218c9e5d28f191d43f6341938b1b7d25eea0e940b05064e443418277084625ec9e590fd2716357a87ec68d27a61a0c05a827708464e2c6638d8709de507c7ff822d107621148ae82ab0f0e1e8c33082d7060e43f41ac541da8164e829e5c68308464e2c6cb497b8a96468434184232716365219dd17b2816152c05a93e705064e448d08e8704ee108ca0e940f1b0636049d08d750d06152c22093cb06764f4c6b6433b8d1a25ec2a8942f231249ec0c18661035e06b409181dd060e1e143c687871f1220143ce85931f660d6427c80f7067550be3f7883d20a650b63068b14a81f502c9c88fd327a6503aa15c1832271503e24a854b016a108ca1294290d1a504ca0789b101324ffc27b8a8927fb4a94274837d07724ff2a14c0b51b7a36cc277915d0d5a509e3068b40a84b12542a591a1084636c46e3855124f64e843f98ce72847218c9478c98a1fb077409191b08677401c36782c1067643f2a0ed40b0a9602d49f38283272246847438d631b2636846cf93a10d1a5074a0f8d8b278e1bd432381f90d8e0a74a10c3251c59507e2778fff107645743c386610609507611b8b20a837125405a854b0846207c41187dd0fe644e40c181af02461324a0cc38b2549505e34a83390da150560f780e0a78730bc61e93c318514f9e9e2916521520cac21f93e7035e06b40198021282307d409e4e8785064e44743540f9ffe20ec3ed87ed098a44e40918183035d4e462a586870d8e02d48b786f5254a0ec49c8940981b210fa263c4c7182145762a5915ca723152c04c83b1078a10fc01b80cd01ba063c0d781ad0266081a8aec83b0fb64572743c0b50a9609dc21193910d025024a07938b1d0e30c48d08c2f0d1a5044a0993d31845504e24a854b27b21fbc3ee915ca823108c311847d225e308c9ec85510fe6218c367540f9d0e502c2a584232342131c9e9c6f50c81131e2a593d30716131aa06c18b01c13a1e21182770d023a1c04c940b0a961ba48b290a92126191aa05c47d087e0df49525409983a4e2c60c54078d4617f29d3c6bb0b661a3c41893f08d3b1a7427053738d7616cc34993a68c9b1f84408464ba6e6192c326861f252a14629b9c84b22fa1fac9b95405870e0df42e954038452086c2ea54018d1a13bc89fd13f27b14eae9d5885ea7ff13bc2798d14a7fb051c01b53b18ce619b427046218d26189431093fd10360cdc9d853fd892a1aec2d986930c42207c41188210fe60bd49f29138a7f70edc93f53f986722f3a9fbc4ef22814e367ff883b0f0e1f6c9c653f58cc213129f9d0eb0d594e7635c939ca7e320ec35453ef9b8e367c35c93e0a3034f6424a84ef23014fb63469363a6c6207a9e1d3c327b14fae41d86ac9ee7201c3eb883b1fe63dcc35453e98cba45f29f3c43f0052471a9f2c18306614f8e4cc84c8a7c33e749ec53df84b617da9eec5b322f94f6e0a684ea8bf717ec41d53d9892a49ea9ebc6a122214f5601b8301105b12b433c46998d3244421fdc3fb10591f6624a87d922714f4e60e8c27187230ec24a84ef24f61f663ec84c2a2cb44443749164a7a321ec41d53cf8aa24bf29e6d23b236a0d62854c34b278933862d68c478c1a42a2574cce719c2311c9378ae8a79732fc9c58cbaa793008412453c78dea168a9e2c6e922ca1b829e1c5ad1da33b443f85299859a)))) (q (q (ReplayFast.packedGroup 6 0xc0c8ee542ba826361a9fbd51527ee1aec340942b27c230a2a15c4950d761a043469401184616b48be884b0f7209dc3f582f528554fdea8a86bb0d02305ca418c1e8c63108c9fb95172a3e1aec34086311b7e2ef4a90c23b0fae3fcca598c9c8c631254a8f86bb0d025484743938f299a1f5c42582bb024e20f43f58513227211dc0e081850eae1ff4a3f8630aa431aec6d584ef28f21a446485517aa3e1aec3408d8f1b46365c5d2870b89de08ec38555078caa0c129fbc6bb27ee30f2a49d5010f71506ea73841709e613bc682513fa272060c859c34d1fe908f68bd823d0dee0bb4a40941d08750cee3109278847b1aec340917b0846524c89f823d2166506c66b8da91b1a26ec297849506763a1c42592790fd60b5ca838512a8371aec340917b084614cc31080b5055208b49f093e78d7633344258815201542ce8bd84230d1a545c859852f1b0e16b49f382772276207c41e86a90c1a2c6a9f3c0b5055208b4921d243163542cea8b868d0d761a048bd8fd30846188405a927905520b5c116940b216616b49f3849528361864a90924315c554864258f7f0fd61b3428953e7a7ce2c6a859c6811b0e42cc59384950c4a181c42393a7066e547617a832eaa2f1a342998621016a0aa4116941f8a66507a11ec2891fa6108c21e948f06fa545ca8e8da9047a352aa8ec2890d761a04a8e93e1047a3502a8ec6811b2a484c6a85517a91e0a24a099517082e08f4a648cf0aa2f539c20b84f31a21504e27794e6a27f524c8bd8423227e54543109413016a30bc60f8c2905524f6411687ef101a50648ee55158a5e14cc60b54138d1a45ec2118621016a0aa411695172826308ca8a8abeaa2f306455e95158b5a490a89fcfd3084610ec21e80df070a0df4a47913f183e54749e1548f8a5e14dc2998d3aa27f44fc6118bfd182e1254a8a84f3082e2fb289fc68d09de545c2d6913f17f60e6ca4795198c1a2af2a8bc4ef0d1a44fc60c54938d761a048bd84232a2e524ca8f86212a3249e46758da305ae1f5c403884b1fe61e743f594cb2881547e29785331b1d54663408621016a0aa411695191b564f9c59755198d0213bc35d870aa3c33fcc8f054938d761a047e98423087610f406f83852a3236fc6d18d5b0a5e1f5c40694931d9d5466a8c8dab1a9a14dc9c7951d84ee4c1aa8dc12b2449546627785330d7651e434584e0aa2f45ec2118c31184230f4615852f092a13bca8a8c07016a2b24306915caa2b0e6c26187df101e1f1c40d8ecf08a644ec116809b04ee0aa2a89c035050d460635c86812a262e848c08baaaa2708ec9855511a66a526421f550f83060ccaa86cba327b22eb2a85c6bb0d0236a49f08d94aa1308ec8df54cd8d761a04a6655078d9a3dfa786c2551e19541623e8640aa07150c2ce542ba8560cd2a80c2f5066953fe33886750be541365cb8c111aea35ec6388d8104761a5c82654fd972a53045ae54fb8d0649a28e0c2331621419613b913a847b0e6c29b86bb0d023a1c417938b0c52203c3e38ecf08a6113411e91c101d64192a7cc237156153de29b86bb295d53d629b882ea9e708cc58a54f198e62d746368c6f0bfe16b411d868f1f2d452e0ee914aa09716ac347904aa9df0bdc34b8708a8cf1e1c39a9467060d464e2ec85d5078a464a805c6830d7e1e8c3c783050cbe0bd48be861904ee188c1978645066e402aa76c623296d53ae91e830aa9d3183458754e78d7253963469478a9c7183458c5075a0ea192283ed07d0c9153860f291c8a9b7536c61e54df8cea3f6a835c7a320d553762d4822d0ba9536e9bb93f6a9b319d42e954d78d0e0edc23085d30bb219cc3368057224147f634091fca9ab46846dd54d3991252d45d644b78b5a1aec34082f70d2a52cc3c58785101e1c2425b91dca9a308ec87ed0fd1f0543ae11d82f721d63ffa260cfff1076202c3c391dd09820c2a8b1c19322c54fde3408bd318561a4429993f6a82302ac0d69411035d44266e391091931533e37b86ef19cd53363eb8ff3107a1f7418583070cc2195426485c50d51532e0ee8358a9931a04279860b2735531e19b832ea98b30f43128c34a517182c94554c39856189461254c18d2e19fc2ff9058a97f1e042e6527d88a649f42e654bd8dba188c30c547f8d1e51faa5dc38b0d061ae4403883b28f2105c829840719fd52e669894b518b552de16b8644a96b08eca59c2f7060952c625f91dca95f0e6c340884d0fae4e2c3e4880d08a60a3c76753718a7e4dc2985d30b0d7d52b65de94a1176d52ae417881b294152a63778640a94f4bcc2fb90290c89529611692f2a94708ec1855335806a008499a549981be0334a4c54a18b66189430c549f8c461902928d2510c81527631185f2a2c7458c291549b866e3fd24d7c9af0d7d442635c82f7221152661799480a66b0e1c1be9334a92f01ac2755495a47a0c22a49c23716854e3640888130f1e1f84a498308a6d320ec39a86190c46432a946c5ff25194896912938ca60f4c1c270834d26d1524e33084c8a92308b4154548f8b8e3e54940548d8d76522e8ec8bd2a91318947435015a02a1a9aa43c09924ee174c2ec8387048600daa42c22d0609520e34693f6a90311f43234fd78ce23f5aa3fc5ff0d5151f63c6878f0fc21afc32c84c8a8f70e6c94854798d0645029fcd3f9187551de61694758c1a) (ReplayFast.packedGroup 6 0x14b4697537f8d0634b46ae8d670a6a1a348a0841709f233da94cc6830d764a649b48d7f1a6635ac34685352282105c27c8cfca6d31aec34785ff0d5220ec39a8807294214b46b852999a5a35746b38d610a6a52228b2c6bb1abe35e46bb8d690d1a14b4a3c841709f233ea89bc23d18262f5c9b486f52532459411e8bc51366303c2d9917b1812108ca3f883b108a1cd43d186190c4644dc19b937f17f2150ca1e93c6a6ff1aec29894c0a5334da437a823d253245968b28c0ca53345ec9b486f526fe150c9e39505225e02d494c5143a94217fc8a1537f847a30548bd93a518123f4c211843d17f20e142989489181e1a8c2705369847a304c8bd842328361ba44d98c0f26d24dfc60653698b664da4a3f541b847a302c8bd8c090a5a51b29e2d4a1103a25ea9bfd511133a4fda92bc2dd21c54596343951c8dc71ba48bd8343284a1b8c4ce91649023495c408516588fa10ea551c23b046e2a8a11ed17b047a506c854c99d284a507ca04843f006a0df4a11863b050e1ba47d1854b26fe19ac854901b23b52676374917b281202642a586c722ca4f148548665069251244ce54258dd20d0c371937f08fa18eca89843ea037152c80d54238dd21b743328fa2a83f1ba4a4c541b847a45ec9fbd3d708754fbe29785371a794ede7e19288a37314bc29b8bfaa29716b435d868126762d823fac34d065e19c43bbc25b0bf908f68bd823d0dde1a147e986c70a961a7621e83850d39131e09584c4847b08f4181c6f52a2d08f611e917b0606131c3439335087a3e8c7e984c7266a10f421f847d294e037c21186c30dee1fd43bb914b1b62533c9ec85510fe6508a8c0c5bd276d452e346914b19aa191416b91811ffe524c9ff51818132108c41d88450fda1e8c89c83530306526a8a5c4232801370e619860715891dde5d08c1d1642367c3468d8b09de332c7ff88450f4620ec3c3877704660b74a0f830506a6026c17a833723720a4a3fac6210132108c6d08c3b1b8e36cc6e18ce909de1a3c9128fff024620ec42287ed0f4644e40c181ab22963fd2263cfd308461fd42638fa30cd24fda263c6210d02535438586b927de54b42638db117561a348c0823b0d7e20bc8a0878f101e12fc1e9c3d306094fbe3108c1d1b3e504c6c5470b8c421a046d08c3b1776371c6d986bd0e154f863c795068feb3f4c211843b087a11f41be86410c424f84a6a44c78d0250049f74303a2f608f431087f5098e3e9418144c78fea45ec11e862106060cec17692a5098e3684a148dc68feb45ec11e8621286e1fd2987d40508791fd637b917b047a188421194d52992506c26392a48c4314bc2998d8a898f45ec1be843f08fa108c11e84c7016a502404c833b0c420b5c154822d26ae017c01b82ff043a0cbc0c18337283e5094a229139261e1fd2a0fcd9f1b161a34a0f44c7aa2a131aa64d17b047a108ca6a941b1b42371ca8f9429892a50a2a0dcfd3084610f4a47837d27c3549ca97941b27c236c4a6484171a294f86a9386b9291e4f82a0dd48f2836367aa97cc1d2a5b30e4a008c26aa4f523c6d08dc71b66356435e849509de0e6c8fe54d58d86364c6de94d52802369a11ec23d22f6549aa95d335087e54a623e94a8aa4f1bbc3428fa30dde0c0aa92c85d12f5548e3439324aa3b1514363513f8a5e14dc6a1423da27e08f437a917b2a3a150c957d3c72532037c066948103fe0bca94cd409013210fc897802101f64abc0cc866b066a4a64198551d847a1bd48bd8302aa1753dc602513f847a1bd48bd950b227d545e2a2859caa1702d4a82912ea817502c320513f8dea0c0a318c34d066508f68bd823d0d0e18c499a843d227e520e2a5916ea27f3f4c99a843f08fa529c06e80df0846520c89f852f0a6636246c694a1103e20f48298607163544fe21186bb0d0244fca859517295636baa8bc6bb27c31a049f0550b8d7652ac6cd513f8846542c35d86810132504c89f86bb29563622a85c6812a2a5334a6d93d90aa250043f98c3510c625eaa6dc6bb29563092a66c6bb2956306aa41d335087e3f4c23e843d294e037406f86bb0d020264211951f29b6520c6d1913f909a1fcc89f5483aa3e3f4ca4184f309de3464a49c3b7082d520e35d9479192f1a3c3488c96a7231a3ca3c46318c6208f24bdc6250d261b3a318d17b2906523c4bd80b50c624e42a1bd4091f4a50daa43c49523f9520e7d2917b281250de21e803500660e1ca4389ce9f4b45ec9c88621016a18c612082a8847b45ec11e8fd30c621bdc7d2542b85ee20c48b84fa59f4a152c8b793f78cca13829f3c39b10f5490e19b951d104146ee24a85ad0d1a1aec34093d90aa21fbc3f887f31042206c43182f5227646ec80b46cb846a3e5a318c6f70607541421d423d847a1aec340917b1fa6108c31893f7248614bc18186cb27c2335a365c52f0d761a0434686cb28022dbc11d94cd0fae20348ee84bf22811b2ea008cd08607125429786bb0d020c0ca8585ad1d0e4e3c42582770fd6144c89c86cb0306524a181c4950a5e1aec340868d28024f9c2d694cd0fae539c3dc84bf101a0c0a9f3c6bb0d02201c425885d102a5284a1b8623282e320a25cc4b90f71490e21193e70a6636345ce8d870d1a08ec2d69242a7cf1a04a158ba32a1608ec9f3542b8d761a04346942b0b5a53343eb94e7096a203441084bf0607)) (q (ReplayFast.packedGroup 6 0x1984a5b4cd3847a518434492e519a5518634486f51f45490ea6a8332a2e349e415482e71eeb092410e82ff03164d8a669d4bb19a608f48b88f7d1eea0ed4a73900928c145c62a3867d28121aec34480991efa1f5c41e84a1201243d4266916928c23484a329479203200c417f868b269236e27bec547078246a2669c23d19a645c47be8cc70a5a33428b8d17104793df61e092a499a7108c8b88cd30a5a331c667933526a210fc664847d0c4a4f142c285831ef9334e33e86bb0846334466c8cc507824d44a23868d19a616cca5093c527ee207c2839242a2e345c42968f7507820ed46cb8d0709f2541e19d8c78a88f4cd4a239180a8cf151c26651718a8e50242118f7507820f0c1be83b51b5610fc34680df01ba5194a75827710ce048c09c946728c245c2a75c2ff26c553a67ff84d310764b1e09192c6a9ab09dc8be514d8cfa4532a67cc471635432e37490caa9933f847ff54bba6b608f2a5cc7d7296f3fcc40683091ed61732a4dc38b23bd52667ca86a6a927311c550548996d21a446238ab0a7db18149f694a0a8db048c91d54498c163e5aa22c6bb1b5e52ac6da544199c61aeca558ceaa75351e43eb865527513556346868f1aa950b61198b26a83b53ac8ee540b8d464d22957c235157d3db630595089ed70e2c09184d29af7311c571499d88fa1912371c33905ee3e0ca259211107620e442281b70f0e1cd43c887a3296618647ef83530c4e1a6607992fa86770ce47c1944b1072161c7c48832847b45ec11e86e30676267434c952b1b011a668bd833b133a4cd421f847d226e08f4371917b0d320cec9a88d7b133a4cd421f847d01ba037c6b18fd3197e544437a86e91ada360c2a88c71069a0ce497e8f6b0bbe3db2826c5510fde217c8c48fa5a02e060c8bf499d86761a648bd823d0dc6358c7d295230a5a35b219dc699283e08f43718d75067630446c0917b133a360c4d9904c933b2e5c11d8d630d7a3f4c4ce852b0a5a35b437a92ae933b1a3434187d71fe62034182865f2976173219dc23d0dc6360434c917b1ac60cec2968d6d0dea502a19dc23d0dc61a644ce8d830d1a0ceca1686a8867721143d1883b0fda1e1c11e86e3182245ec34c941d197e358c211833a8d3345ec21e8699266a08f43718d350d322e5c608917b1ac614c435e8d75047631c4769c683135d1a668bd823d0dc6358c69a8531087a0df41c3843b08fa1af46088fd30d32174c6ba4699a74232fc3418ed31b021bbc34c86471b0631c416b942986723dfa769c6830fae20f4a3f8d7b1366360c82984170c1633fa371ced30dc6507e34286ef1f454fde31294a1103a47a2769d17b087654a437147719ace14c469c46e3a2f61dc437b86e30d0e3e8c769530f9fe652ca8c0d181050d3b4e21d843d08fa4e8499a46e38ee23b4c8bd86f7283a1b8ca048fd3013244dc23e843f006a0e1c9fb930ea83719ac8b753f7867e0b3c197866b1f454c3e31e86f70c920bc482d930f27bf19c42fc530f81c20a1c1a0832ea26f1bdc32050a998d214b46354f1b971e14b45c84ed38ee21b8c11e917b1fa6108c21d843d01be11f401a8021070e0df48548ed31aca36146bb8d370a621a0c743862527be35f2769c6f726c2108c06f847d215203349d080b704963b4c34882f708fa037c21192991e353e3634188069e371a0c9d086bb1f1a44dc9878ecb0a621f5c7f983051e3308ec8e04ed398da31d462d8c6918d62d7411d85511e363c642258ed2a6ff1a0c636950916b93e3634186bb0d5220ec3c39137261e3e34a5c530f97262e6c8a18b94a26f357c6b391431ac142a637b8c09182a4d846058551278a4a6460747718ee245ec85493f69aff52dc7bf470d8e1a1aa23b8c23d22f6108c3b895231afe32dc6618cb90aa24c3c9a89136a61f3f4c211843b08fa529c89bd3c5197935fe3b8952322f608f489b8771261e108c9a88d7f1aca36146b78d7d26d315449e253519fa616e4a5385d308fa0ec421f4d7f8d0635fc11e917b1fa6108c9b493510a5a35aca50881f107a414c302949319f14d463468d5d1ac24f14a50858326a14da634186bb047a45ec21188071096217440a94a11ad635842a8928f18dd35fe35d823d22f63f4c6b38d710a5a3e9499a843f08fa201ca53883b1afe1a3c9b486a9076e18146815363869a0cba3b8c3030ee1450e34685ff26c652823b8c23d226e45ec211941b0b5a1dc465b8cc3198232e42a893c5197a45943119142a2cb186440e92e8a28745ec7e994348ee3459434186bb26fe450c2118fd30ee2507c2968d710d1a16b4a14838b29d2477aa1ec33921c550de04c80df01ba10bc01b834d06020cbaa14d2a5172208eca748f96a83f1a0ca0f8e86a84b060ca11c3370665507e3119434a6d3450427c84171a05450e6b3868d0b5a4da41c5914323bf477c9445369a54a2e3c11d8f972287183458647718d06450c9b48d7f1ad615442968771067231ba8a1cd5d1ace35848a18625278a160c743541ba2f608f489b8d5f1af235dc65d8d690aa214b434686830da60ce4636433b867651049e3c2d7299545967e98423087610f406f80dd08fa00d41c3837d22ca32dc6618cb90aa24f1465e92998d461dda8b2d1650d061aec94c937f9aca36146b785510a5a212c7c4928f18e54a6601a86bb25320d349bf87770ce20cbc13b938f0a62) (q (ReplayFast.packedGroup 6 0x134c405878707160f4a61bd13d20991a7611e85470d121b1c37494bb047a0f0495284a1186d161e6d885fb184d02ce059823d0b0e3f4c318869ca2a708eca5c4d3d8a6a14b469e46318dde1a247d14587847a02cc29d868922a50e1611d8237155902ce11e868919b252ec059843b27ae0e121e1cba3296a31fa1c2d4bb016610f41c38035087611f406f83c31fa6108c1c28c1f185230f42a893c5253230d21c2d4bb078602cc3fa843d06fa0e1c1c28021006a10ec23e80df1fa608f421185872742152426985d30c6209dc94c8683271e45f4805c5b31b6d18c606e80df04920aa40ce86308feb1fd4298852d1a951fd66c685351a81161ea5d80b3078608f421e838506fa15242698139006a4cd421d80df050e0e1c23e80dd1fa60264211858722ee1fd49a883372532493c2d686830d761f5c417884b288a206c3f5944f295a08eca5b47f5806a1fd435d8683105e206ca2094ad0476402a8bbc035253245da2c3c38506fa15242698139006a4cd41c38fd30d7602642118c1b0b5a161c9a8833725324da29a8c6f71fea065c978c32106d502ce11e86890a8e4b9c1e194bb2752307c614823d0a8e50247e98689084630f42a8935101661b1c97880b524f20aa431f946504324f142fb8c34a6a30f0c9d48c292976307c61e85510a5a08f435d8423278a30d4a30849324f61fcc426935128a551866878be31852307c61e85510a5a30dca29880710ba4a3c5e853a9847a4ea4a23c68925c94ea69d49363847a52ec0598d0f0a8e5024952837d28ca10fc17f828301be03749b153a9847a0f0ca5d84a1275150e663f8ccd0672368a9d4cd0f0d06151c35d8423186e4ea42d68587100e1f5c425885d0fd650e4a23944f296e08ec5ba8bbd16ce515e2a8928ea89f198417b927b1939511e5d69437191150e663f8ba3286f08ec76945878d06161c2968cd7175a36d4644833904760bdc34a94b72966217c3c290070a0e1c222c3cc7f174636346668da305ee1a5411d8339296e1e7c42f92730b0e401a9d4cd951b7e36a466e8c1b191e15448b2c695286d30de8b282ff186d4da6927852d1b6a4fdc6d7524f9b364fdc6d151779b2a36fc6d493691b6d30de2a383c1288e134c230819d0669306e6ca852d1b512f9611d8bdf846e2aba5b9cbfd0a62305a337c68d17be309460d8a290aa20794a6443c3a97632c411e868925ca08f468794bb078600d417f843f01be0374337828326c519bea5d83c3006a10fc23e80dd01be0bfc11e8d0f16e651847e98423275230dc5f2866f07160ed48cf94eb0cfa536c5f8860b289d19be21182ff17ca00d421f847d01ba037c2a3867d1fa611848bb84930cde19cca9386bb29b653347ce927aa2ef0bfc21184d3033a50e419a4be597ca30ac9c78277065e0cdc80490f5145e515c5fb4c37a75200d421f80df05fe00c42a3867d0d7602642118c370d1a45dc60c8c230aa2212c36987eb066e46240c18ff4986f19f4a0486bb013230c4615935129ae30dc5fb880709f2493a9d4c035087e11f406e80df1a1e3f4c21193a922ee2ddca89838b233e5444a75d4eb1fce17da8cfc5ad294217fc8cf5513a75200d421f847d01ba037c17f85471fa61184266866f0ce6544ca939510aa27026421193f7066e13540ce8ff4aa2330942968c1aa2ef0bfc2a383c1288e118419a819d22ed0f0e11e94bb0785519e33e8c1918622f746118bcb0aa21a34a1bc3390da50f0e2a3940901320f0c2a3940922d25192a1ad1710ce217f43bb8fe705a20cca9d4cc210a5a30aa1e1c4a701620f0c2305361833a134a8b8c33506620b3414351659a1e151ca0483c1266a511c230843f016250da5bbcc190a5a308a5b9d4bb047a2ddc5b951438dee4d825bbcd0f16ed3db633e93a89aff19f48ec8c9099a7334c29685351a8535ee641852d18f1343e344854722dd342633e914099b315044954cd39a9a14c46c74b73a9762dcc658cb77047932be5cf8cb10a6233125cfc52d0a6a32ba5bbc43d0a9200d4a04802128c92dce11e868925ca334c2e1823d29762dcc05980b525e245c25b9d461173e34242d685470d762ddc5b9838b076a16b462391df194f182c56e4b738b5a1aec2a38b7716e633625bbc67d0caa1a345bb823b094252e25b9c5ad1fa6108c68791431af615448b2862321ea50d433e8b731eda329a6bdc5ad1af5343e2d68b770476343c20b8caa9a13151c33e94090d76108c743938f0c4609dc6849169099a0df4a32843f01be0374a754d098cfa19dc19783371afd2e7ea308b9f0b5a519c2969499188e342495254998d1a54a2a33c5ad28ce311ca9592a4a8cf1a34a894d7b988e2b82687c60b09f252642e44cd98b5a33643468d7a973f16b4a308d0f0d1a311ca88852d173e34261c583b523be182c5784b9f8a5a3f4c2118b9f28ce19bc33984a5087e11f42f94aab84762aaa5cfd1430d1a16b45cf823b1f2e182c87a8d08aa2316b4a308d0f0d1a311ca88952b87160ed48ef860b15e55446a3084231a1e450c2d68fd328ce19bc3398677094a10fc06f80dd08fa5444a93c5fd1fce4d8aa88c68d188e2ca2687c5ad1fa654442968ba5047654a47cb95270c160ed468755298d223202a93c23b1f2e182c20b8d0eaa2316b47e98baf0476544c7cb95110c160ed468c55138d22322aa88c5ad1f2e182c20b8d18a9ab) (ReplayFast.packedGroup 6 0x55145ec55499876154460e5547980a301c50f8bc317aa55160f2944aaa7330a4a9c8a2509fe2fb2aa1cbf517ee2fcc5f5867d1ed926362a48a8d13193f5e0c18fd6aa831af435d8c1caa7f1a448a6498d8a92468c4c6548d8cfa52324c6c54920121a1c8b7952b0ba6152425084d3027604d42de85bb131a3f14a9ec0d50afe4c32a9cd539185130de2138c36aa77035c14355398cfa30ac5b99388aa6f305c5fe8f91184d54d6a6d8331039a06aa9c2c67d270954ce29a852d17f554c62a48a8caa5f0cc419980972a213f5e2a68fd6aa5b025404b8332aa5703140679529840e4452a93d511006e544e0c79170aa230bfc1808036aa1f025404981aea9d707d40d880f902f153862de822aa9bf14d480042138a922a34109548586660cc404b86712909400634190009faf3f5c669464f8d060c1ca6f878f1fe6193c42287d70fea3e0ca5d54df8d060c1c9248ff30fea53643eb54db835606bc07d8206a9b31af435d8d9ea9931af435d8c7ca29f21148a754bb8a6a14b462e42c385860a1aa42c6ed06863fd41999361859e1b7a7f5c32f1fd619e2973c131205e07a2669c6ed06861b825cfc84b0fd63e42546c68725cd084e2a4821309464d6c0c9852708f61334534c3c110ab0df421c46318d1a4922109d4bb151a18c466986af0d06084c534918d1b46371c1c583bb0d7a21545cf4f6d884e49ea69dc68705fe16f433c4a8d87822a325cfcd5b1a56109c243844c94d329a469d838b07820eec6698b9f09fa13e48048a64973f1a0c35d85490fae20f43528d55173e50ec35d868310961fac41787c7084e114c04d81af030651e43298518973f1a0c3eb883d0d7e1e3c5cf94a51f0135560918f6c973f3554a3c4a698d0651846d0852d0fae20f48c683bb236645dc7ff46319a760eec1e0821314d22e7c31852998d464a625cfc6b90d06152434391a122de1fd44258f89173e35046868ccd090e4d84a31d00915054d8627d94e0973f154493d842719664a3c632463194d234ec1dd83c10716084c31886b90d06152434391a122de355c6cf8ce71a4e154424384550b2a026c0ee81e5036204e454c4a699a760eec1e0821326c2518c53494e709fa13e48048a5894d31524343916f0a6a2e7c534833b18b946f62d98625237a47a2a31c52d0d0649ec2139389288b13f427c900914a94d8634686b90d0618c43eb883d1ffe46ce27e84f9201229828d4c2772a1d29a627e900914d144f60fd836c9fcb109c9e24a8d8a92117c2e985d90ce619d49b08fda84271a0c2a482131b661aec8c683c10776334c68c87d7107a46846da9009151a13fc7c18c8a9a7715248d44cc5860a08cc58d498d8a9219cc2de85bb28c6134a4aec2f716021dee11983048893060c7c842dfa90a175a126c5d329be1762109c6b929761524343916f23423f941098d8b173a33146c68d3b049a46a41dd8d0505be3624979822d18ee3b4ca5984490f161e143bd8f8905321854a0b42df8c4a1814423833918ed09362a491a11b1a1a34343916f198a362c5ce898d23520eec68293ed1b124bcc1168c7705ee0ce4a5990e30f0a1e3c3c382dd05be3e243c888450f3a505c9478fdf062a3e0c93986270376093427f801120d1084ea5d8fe50a92468435c86832992084c5c38bad084e14c44179389273a1f1c8d4838b077611342068b7c84274684343916f0d721a0c4ae84271a961a348d483bb19e232bc6a392f3045a317c1098ed2995f1814829939d10723e24284897a92bb4684343916f0d721a0c4ae8c890fea3b4ca52944492bb1ae4341868d23520e2c1dd94cd29b24bcc11682130d7e1e3c89e42138d721a0c2989487195e257417b83392966438c3c282dd05be3e243c891b3251e3f7c2ad850704260932a6cd4cd0d72351c6898531105e4e249ce87c729af103422654cd8d1a1ae4a50881f103620f441786a90a62181467854c98a9246843418db1136226d4a648d490a624e248d483bb1a2a13fc8048a88a9930f04a6c85490d0e0f0422f80b10ba61764339866d1fb6063c89054bb8132161c23d93430afe52e606d81db1fe952b63438fa2a4f714b435d884b0fd620bc40d8551231249ec0c1865d0ca6187c369942384ee508aa43cc770a62317a14bc7790f3e0d4c1ac833703ba0cbc0d8827701360a5aa30c6b90d7a368291cc6830fae20bc7f9877b06120a6404d9238a89f326459f9441846652caa04c4f927af1a44a3c53a98d7a521a9b4c68f0d22324a9b1c22d0b72175a9a8c5330a5a358a34fc69f26914a6601b82ff2691493e1be843ca2ef1a343488c9a9edb3db4327865b249142068298cb19f2e20ec32f90808f0319543c04587847a1a2466c8586935f08ec4d7469d8aa21b4a2c3c587297632c2318c5350a5a34fa2c3d4bb016608f4318869d0b0e307461c8c27185a514c29686bd100e20ec87a8bf30c1613e480c939b186626cc61d4587847a151c34492e726c61a74059823d29761a0c2a385871b4236cc6de8bbb0d7a14b43eb823b1fe644f61858a818246219a2c3c6310d72161c6cf8db1177236ec296823b1da632622c3c4a10c62151c346858707a6539c27e84f9099e1e5c09c8a608b0f1a34250863107a614b42c384fd20122a022c3c52d1a1e332c19d8c7c87a7151c5d58da704760f4c26787970272345427f8a8887a7161c7ff81231076))))) (q (q (q (ReplayFast.packedGroup 6 0x8b42eb4557a91e1a0c27785571202196441d8f8309de1a0ca648c4d109a0e4c3f0955f0ca651e2480c557092a1af427786830cb24ea442686bf27ae20ec1ce8393071e1f843f9878f120a240462a8b59098a3e447d081270aa606143a98f810c9f08bc380455789de155c69f8c5d0c531aec9eb45578d7a13bc341880727ae4ea441d8c490716406493f8c6088ab0e4c3489184872f523c34183971a96551c6c68db1277a3e842a689b2872f55c4a4786830d7e1e3c42687f32b0613cc9ff8fb319e234145be893b127e109c17b8691092a44e480083051f421ee4085812d045e07042da94cc871b084c22a8d2d2aba1a0c42687c90aae31cc6b28d011b02260c5cc89871a6e0bdc2438427089a11441cb838d0c5213ec34186bf0f1e4004182822f051e192c08590d3263918a66b28d2d0d0655744268d371b02109c3e48451013631cc17b86bf0f1e47240ee94b30c9e0a3c091864b030606a22abcd2d2aba155c3148c69281233da314c6830d7e1e3c42687f30f9218a427c8c4b16f233fca52c2f7060a08b49cd93e9871617629cdc427089a114c2c4828f27d2144a314c683100e20ec42687c927ae31c46258427090e40642268c6f071649fa2abcc5b281233b222acd2d2aba1a0c6978d6f18d633e46ae8d6d0d22109c8a0884d100e1f2441d94d70d510276109956d291e5294a3086832736213435f884b0f921f84402878f102a55946868c7f1b3e267c4d08ba31a82368c2768393090e0bdc8fe84cb08aa1644226865d092e1264096809d08de155c182822f051e1c0430d862920855596341884b1f1221343f995732aca5614276957aab0b34acac08d26aacb1a0c6ab8d5b18ca49ec34a855105ee143430986cea73713bca30868327ae4e6caa2d38919014e6e341884d100a13bc9eb93a927360e4c62c956918a94e6e6338c49273615442018590a94b084ca52956ca30b461499c54a5a91e5184341884d0f921f843f994a51912352c68b8db5137626dcaa38d8d1b6255dc17b83930d2a3e843dc842708a655140e085b70b6a010409394cd830a1d5438254a5a91e1a0ca3086bf0f1e5594ac184f327fe3ecc6788d05084e0bdca668305294a344aac1d48f0d0621343f093d718be313c63b8393267155b6a3086831a5a560cab68d6719ee359434684f922813f8e7f18ffeaadb1a0cac3958509f255b468155879b0234dc7b68d84ab0b5184341958527ae31c47b68c74ab0b1a0cab68d38ab0734b4a3086831a5e35bc6358d7119f235746b684270d224504426939d0f92535e20394d6ab03109c9ec557daafa4ea40c1838b2aff55447ed85d6aafb482489c8c07084e30eaabdc393275155e624a882aaaef352caa38d8d1f2236c28c0d171003e00d414283cb230155d60d581af01f602daab9d2092272356c2138dc6aac712547c846598fb6201c35e86590d76558c26155718d7a1aec6c54d2daae214d42968d2caae334bc2988d5caadf55447ed85d4aadb4e2427c8ced19ee3db467f556b99da14d467c5569884e5002a30c6bb28c15596a478d191b1e559427993a8aacf453c3c783050cb619548a05209892a482267eccfd0c0a181c57755659a9a0e4c68c55639a7e0e4c68555618aea45ea1b0c3610a962a32aabd557292d557e99c84c30a6631da67eccfd0c222c4aaaec6bd0d76358aaadc6910d1e31baaaccfd309c14e7e2a580b1273d4ef6a6c8683191236bcaa393bd1b61555e27884f51a2d55566b884f91a05554e17f832ea88b32242768c56a2430bdc348831286c30d842a58fe58d0e45ba1b0c54b0d0e44841d883c506c25114aa885d51fb619dc338954d078a0ec47f255518cea16f48b8554f8a6614bc6c65543aa8632e2aa6d17b0952481c2bb954d0ce2469419a554d8cf24b4ca88544586620ccca9d82ff28893f962a586870cf234ec1808fc5087e1174049951101aa035c1a64361a2420ec40c7854b0326062c7f28360a8071954368530d85ba0d4a7f2c095268615fc06c80df0906464c22e90630c890d86a56912107620f1404a940303160edc1b08fe5261a19c4197834d0dae0b1c322554b97ea30d43048ac6aa8f363424a8d6e86c352b4109823d22420ec41e280952806062c2a586870cee0cbc1b0845caa8b36346b7852f09914dee9bd8bf5185213b4609537baa8a4dec27c8be8aa8b2fb42798c0aaa8713e464f4fb398d613cc62743618a9602ac1b086d70c891e861aa879d0f421e1c40294b318fe32747d98c88a92f2a2c53184ed14f54c360c780951a764adca4b9526a24309342a5821322424d0c22c5121831e02542a58687047a117c05885d30bb219cc33a866d261a4482a5cc0cf297121d67618874aa770254011952ea78314cc9e047d98a5e1f62a01d403288954e6a88832e8457009c115828501c152362968d64a88b54eca9352eb812a033c068834d2a5d325e04a802d22e1263611e84588cdf1a3464b42138a9246844c6866f0a922a341094a6991d2239ca93466f8a92128c9ad81930a4e11ec5344213842626341e383bb07660f042a4868722de1284804952b2a723f9433792eb2a8613e427d8a2ca5d75114602466faa72551c33795429fcb1a1c97992eb0d46087ca93466faa8e121c3378c39187a307c61a85511fc919bea99948d0b22200c41e9381203219baa46d5332a9252342a88bc71446) (ReplayFast.packedGroup 6 0x55e2126c4512a82084c1c68553083a16d4213824c8c9f47645e6424d89de1ba412687ef0fe21f7440d93390716174c2d4949f0c31093689c8183049a0e2c9d445b589de5504109838d093110764708bf911be213442587f3102a1a8421386e9083a060c7c885170cba1534a5e4553aa82084c1c68c1109de132e8ec8bce892f0d8404e823904264e94228838d08aa125c27784cb0cea253c9d444cb84260d8411c93a5092e55041c6884d0fe655f224bcbf91eda305222acc11187613bc9c444518426302c24a838d11ce23a4aa0884d0fe654dc224c183083b55bc12682ff060249da1d1c6390c810966351926a84730d8404e823904260e3412c868329b22e8c3eb8ff318fe52cc1198b22871f4cfc169825a85f30f9c20f42df8c6a3fba12cd4d90d06084c1c6884d0f921fcc12c849505be0e3c1d1841d1f22109c7d081830a9a16242268451097e132c1ce82f916cd0e7617b900085f30e74213868329b21f5c7f98497192a0be49ee828f0611107634187d71fe62e2c63282f70ef62c221d1c213071a536412c838f092a1a0c42687f31a9655dc7d081830a9a132c9de438f8d060e8a16fc259092a084c1c6868329b221343f987e1275213141c58127025a107422a844905be2e2c5b38f911f42499c0c1854d09962eda16fc68329b221343f98495071611243eb8ff3092e499c16f8f91071e3e840468553030a1d4c93f89d312090b7e16f8d52892f1254a6c884d0fe6319448d891f1f220e3c2138fa1030615342a984cb030a32543a993dd04f21c02224c2f505ee55fc2248c6488ab0e2c24a868304260e34a6c87d71fe621343f98d4b137626dc5d69577071e3e840c181c12afe061417a83050c9e1d4a20ec213071a1a0ca6c83a38fae3fcca278bb884b3084c1c694d90d06212c40a8d6f1b0234dcac384270dd2190431186330c3216cc6be423986c2027411c8213071a0e8c341845509de16d435d849727ae47f41c594790d161a3c63d85b907ce175c2fc8259083916d63418c7d17420bdc8a7878f0b6a0c122dbc68328c24f5caa245b584662c8224bc65322810b7e2dc82de88ab084c1c686832aba1f5c7f98b8f18d20bdc182823316190e9627b951a87471a0cab88b9d0fae3fcc63b82f7198908e61b0809d074a08e427784950d7a1a0c109838d07de21343eb93d727521f843f98ff3107a0e2c2628127025a0e8c22a84ef092a3e447ff8f8126c64da21d1c38b09de170c5ad83a308ab060caa886591f010e8e483890909de44e41ba83a30f4e1bec1178f808473115424a86bd0d06084c1c6884d10961fcc40a8497084e3e847c8854d030655442da88b90472132c5d445b58ca21a443478619190a188c212c3e7267d08e634186bd109a1fcc24a8f91011a060c7d0854d084e1f5c7f9884b0f2250c483788b90b6a0bdc3dc830520020c5c2db823900ca109245cc5b327ba1c2413b9500892f1a0c109838d0d7a125a22ac4950d7a1a0c109838d0fae3fcc64382f70d2211543dc45b5990a132e1f386a32ade19dc270449d8d064f5c9c48c8a892f1f5c7f98b8712ba317a22ad4dd06090e9635e8213071a0e9422a84cb0b6a109c35e8683109a212c3f98815093a1bb41a184970cba45f430c82770c460cbc33886de893b109c49f84fd0d061af43eb8ff3120222f445c8b5d05ee1a44a599001008e242c32e849b093a45f4098820d21a5242e34186bd0fae3fcca59804705ee21343f9933b0b6e1092480c427127e1a0c35e87d71fe621343f987c9294a109c49f86830d7a21343f987c91216243c620898309fa1af434188070f3a1f5c7f9884d0fe61974330917d20020c1413c8239051624042c583589307109c7d08f910b12060c2269551129f0e2c2e9493f8d7a1a84341884b102a51e4328955b0c3216e41f3949c9203145c289810b09364352265c455074a084c35e8683071a240421384cb173631d417b87d71fe60c141198b1892031af42dac683172e31c417b87d71fe653cc18245198a9a51ba265c68324f5115610986bd0d060e345c187d71fe6316c17b830504662bfa1d2c2130d7a1a0c1c683ef0b8625bc4b68b911ada34bc213884d0fae1f243f98ff318d60bdc3488307060a08e411784250cba126c24e917d0df60a3c3d383a508a5109635e8fa110423e440e085b5021653321c6d48f1a5902761b0809d04264dec212953308aa30145fa8c13183e30e424a84270719115604e8361042610949bd9541274a11542658519178d15862a685578d42334a28cd53323b1132ea999541274a126426591d91781132e24a8393071a4ce421387e1241a2f3a24cd1d91785125e2898fd70a31115604e836104261094a99937b2a824e9482b8f83178910969bd8bfd17da2f246148c0b08aa305a04ec36101390e5e24a842709da0e361c98487098611343e387de813b084c04e838d072e523c36486830aae5364403884d0d7e20043e487e10f1e24046868c7f1b3e267c4d08ba31a8213b41c9848723fa132c8e48591089a125c24c812d037610942b089050ff1240634186bf0f1e21343f987e1092a240449f9445272e13b417b8fa124ce15344d98d22927f125434184c52752049c0968393071e315c4a7894b1702349c7d08f910aa606143a989058e0208bca594901892a1a0c6ab8cf518ca13b417b93a924ce0e2c93f8d528cb3)) (q (ReplayFast.packedGroup 6 0x41ac2778533169a2d4c24a8b450b5a19fc3488f83107620c417a8331065e060c13b956e8b2f41ac2778533066e0d0c17d82fd85fa153e27785330cfe559c40393a90b8a4faa17ed06b27ae2d7a17dd06b09de14cc33f8b4d16a622d44598b47168a12542d686911f0620ec421884510161f6c41888050f464a2c99c84c505f60bf41cd8391073e1c0438287cf0e7e04bc0f283570b26165c2a78bdf81ee122a327c73311f613bc29995610cfe093448e84ef0cfe1af4299880710764a34989864e849b19fc126891d8476559a47dc7330a66558433f86af29b22f7c47d86af2ac2536439985330d4219fca7e87d7109a3fcc40687f323b64ffc6b0823b296a47741c5923f124224742a5898d0dd215f480d8fba9ac3301437492e50dc219ac2a68d61066153f6357956129b214cc1e148fb8d5e5584a6c87330a6619fc47d8bdf96aa2d9c3eb8ff317be52ca47dc6af2ac2536439985330cfe0f0c3eb8ff311f6476e61c94b5193123eeab0834b069219fca6c85330fae3fcc40685ad27fe48fc2a592e50cd6325ca7e9509239223ec1c5898d203615ec8ed54fd8dd253f411d94b50b9a24741c583a320360382a7ed313186a180c56353138dd2546a1e1c67f183e3f041e1523f980a52d46324f1b8dd21b7a6b0c1832af131764079312972b4b9462e4b79a7ce20ea399d5610d421abc04e95650e661144376834319a602540c586df0af62de445d950096f32de48d293512a6e4d8c11d85ad247d2de65bc86ed121a54025bcd55d286e1bb446f95008e67557433f873316f23c6c403883b28fe407c5ca4b7996f214b48d29351047631a42968d6121a92de6aae89af935e2f14638901f29e126be33f87d71fe65304a5a901f181d1cceaae83370e6631c465f8b9726a255ca399c6a10cfe16b44d78f1b16962d7417b8691100e53f49eb87b90f2613e4249831516f204fc39949af935e14b48d29363196e08ec87182d726ff1ba432449af935e55cc5e2937f2aeb183456655738cfe1f5c7f994c11efe0b5ca5a8c0f0c6619124d7c67f17ae26bc6204f959f2a1ab2ab7c7ed0e6a145491186e58a9a188c3725565aac255743578b991aca5594609556d99a6062c36f857b2a01559611d852d0cfe1f5c7f994b318e5557e2ff860d16514abe55f92af2ab7183435355518d7a4f5aa15c691285555162969268aa6f14b46b0c5ff203e3582260c4c1097612f4a0e551fa3ba12fc185551b8c661902353c6a71f2b3e54919551389de13c451f49d393a64772a80c63b1fde53e689e80e0a9e70e6c1cc8cf0844f15240c984a3044e149c8b491be8ef70bdc3eb8ff30ef62c9aa6ec2f729af2a0480054c98dde48a29ffc6bb27fd4abe11d92aea97f0f9c2fb50cf85ee433aa5ed51f1ae152be0189512a0ff026483f54a5816211e421c84e7004255d405b8165035902c629f8193086602c4a88549d840e260aa47c31b0d61521629591a0a807201c42e869510661ee419b9402903b08ec40e4aab846e2aaa987c23b261d51be299852d1acd513e0c181aa903b53e45ab46d5a446207436a51b7a36e186aa04c23b05ba0a52a01c2f506614ffe21394aea7eb1544296832f066a0cdc0c186d327db194c41553bd8aa21a0440393bd10ba46da9f4c4f102561f5c80087dd27e94ef62a8852d100e212c42e87eb102a1b54904861b066e46a29dbc53302564c2a9d9c38b0b994da611d9238a6c714cc85453358a663c6a98ed28f200b4014a5952958356536c06d81cd1fe948f69d99222a41b4834911c5ad0c35483640f881b1fe62184a01830699bf1a0c36986552001242e66f8a95176a365c4858b36a3e747cc8b851c98d764eda8dfc4332a2102c609b80b1035d46d6299852d1abd4696299852d181127ae11a89eaa30b45a41d79510a303402455450d5a96648f4919506b8d7a1aec5d050658d7a1aec6c9490b8a5a242a82bd00f236a0c1a2f4c2550bd1089e2a59057192e45c419a8331003e009c01882cd044e0d2c07084a32821415e2bc84310a49403694a86189faf132432692889f8708ec9344ecf84662cca696d009144d33de5d0823b297d33168048b96995f40245154c7b8a92064c9114c61884e113260bd4b304662bd25adc58908992d661cc93a88fbf04ac1ce47d9884e0e6c99c87d90fbe060c40d906506692c8611d899e93a71fac40449b78cfe46fa4cfc6bb0d023f0c76748e1803e00c44704983835606b402ac05502790896169822492bb1aec426494f9ffe3e2c368493f89f6340248dc4ab28a90e2625583df0711243e33e93889217079483586be921311ec21d4907995e4fb2482d02d0f6524063f5851491d3079492c48e1827a55d245ec393090e13b48069338917301640d746fb8a7e468232cd2770ba516d619a91a50661158614784528aa708b49f443619ada14dc6a4423985ba4b2a04ec6af0139084e29a853317f102761b082130472027224bc80710ba1b3a228c34329090eb635c86bb1b8d08e60c9853f047245ec1d686770a4e4cd4224c47b08710eb68c08334847355442e9956f077e0eb433b82ff06023f1421c8526813b0d84109838d04724e9404e8c1f182e084c60484ef049b55048ec8bc6813b084c11c824d18260d846029541274a0e3404e8c39084e23ec47f884d0fe6112489c424d86c208e410993a5013a093424b441d8ac2) (q (ReplayFast.packedGroup 6 0x201c41d938127ae23ec5b445fd869a0b5416885f688a751bc33e8b9b1b063054a719508883b2eec48e8c3a852b0bf4357809d075a0a546df8da91aee36ec2998681083a19dc17a866b0cea0bfc6478695100e217422985951b2a125493d908b2779165664786951b76064c29f91790a4e15344bd86cf1b6e188c25cd48308f250d2229c09d0d5e0a546bb868105fa0eb46d48533083a201c42e8c8f1b7e337445a928f0aa2365220ec09d0d5e0a546bb86811b7636a429982fd1b7e0eb420e8d95092a30bc3eb927b277a184c1a08c8e883b0a54357809d05fa0eb46df8da9083a33744e6822a883b35dc3408533100e217420e8d950aa24f2a20ed4af1392064c29f8331066a45c400f803522f612a4a5c85730a4e471ca088438852b1abc17e83ad083a0a546da8db1175a114c61444b78c4650d2229c23b19120c3e25b8ed2861b0f9c31185f6852b1abc20e867f05fa0eb429987b9052a2ef45aa8bb90b5a0c3433b866b0ce219d45b3830f174612541a087ef2a1a10ae213948317150c3e3578bb911ae2ef40c9853f22f2149c2a694b90ae6108c9e28bb7061e3fd419982cf1fce17f4a418478861f235c4698337067e20cc070885d0e1e07ec3e28b8b035a0e6c04d8452861b1abc5de8533075a0c345d184950aa20c3c0c192090fde2d9c1a0c2f70d2a2082187c33116ce0cdc17b869523fe20ca186c6af11ae08ae0c983351fb645c47f38193066a08a401a8331068214fc8bd84a90ae6149c115870f08710a563dc841d05fa0a5433582f50cee14cc357867f075a0c347e185330d5e19fc1d68c3917a216b434a830f183e12542a888210fde144c1c8c42729063012187c6af1872064c29f85270846520ca85430d85ea14cc33f83ad1f8630f214ac7b9083a14cc357867f05fa0eb44708b51052a367c2a88807109621743f5920903060cc464c833710650a562d686af16a214cc33f83ad061a08ec35f884b105e48fc3c787eb101e0a5413b93f518fe0bdc34a84b906110a5611d867f0a6620bc40791dd073e0e441cc884b102a1fac35f878f0efa16b49c5861b26ce0a5431380e901421c84395874f0f4a1f54215848b0aa248242ca90bd06150c362d685330d5e19fc1d6809d17a2307c34a84950aa235840c192090dca1fbc3f887f3066e208440d8863065e0c3418791bd0d9e09dc7f38c350c464f0c2138c052906199c7068e4f09ba501a6b0c55106620cd419b82770daa188c89b4b518a6619fc1d69521187923860c983351fce45c47ed853f192e2d4447081f7035a4db48564b5183260cd41148331068214fc387822b0862149c33494828f73107429986af0cfe0bf41d68b510f722ef45ba8ba30aa2201c42e8c77a51e2d9a3dccb510d5e0bf420e85330cfe0eb435f878f18ee0bd46b091db0a660f0c33f884b0fd648240c184950d7e1e3c2d691c10f72152c93d93bd0d2a18549b48bd09ac330f4a5a8c9c98ef1abc33f82fd075a107429986bf0f1e476c33f86af05fa0eb420e85330d7e1e3c5a891c10d5e107417e8b5118ee19fc1d6853310962054403885d237a20bc40787eb1ac2060c9048c1f1b3608ec8ee838b073234349b7c3e7082d358635782fd083a2d4463b83ad1ac148fe299867f1eda48e64cf823b183d47061e193ff247d35862d6854b066a09dc198867f0a661afc3be85b50786073424a8551035a500c04d936717a131de33f83ad0a6620bc407884b0fd61afc3be8c3d19d6368c11d93ff23ba356c1c5854b18ee060cabc854d131931de19a827728122d0a5a8c77b116b14fc0c982fd0cee19c418091790a4e481c2b985772166035c06594a529391dee0c9833506620b3464b82fd22f652e485946e58a66154490490511065165e2a88a82883b1abc17e8d6f173210746098c730476361433f83ad05ee165caa28d648b2f0bdc11d867f032614fc2cb8331066619ac13b93690a6a520c69b4597832626144c4833706820cfc2cb85351a6e1c3c95380e08b2f14fc0c9869505ee48e436982770a9a4dba20ec6af1ade0bf41d68c130b2e3594296841c8b2f1abc17e83ad1b0a304c6608d810b5a2e64639823b0cfe52d417b8695263a1e14384854d092645e220ecb9904763b4c63942fd85fa02742cb841d1ad2308cab08d87190602746d386bb0cfa2e9c297877a8b2f107417e809d0b2e14cc27786e516a22ec435d93d716c51b9620e809d05fa165cab090650cfa14cc27791d91796559c1198ad28b2f165cab091b48b2f3034636867d1aea1aec5c987d71fe64704a59441d85fa1abc04e8da91aee36ec34085330d76165c2288183032636547ce841c8b2f02743578c2f1b522ecc6dd86810a6655846ca84950b2e1aec64782f724ce407c6db459799ba1aec19b8f7f05bb0b7459a42fd8dca165cab082fd2ae219fc45a8bab169e2e742d6852f092a2d84348933a916b1b94ab082fd2ae222d46138621286e321a45ad56105fa165c3729571116a14bca8a8c7704761a4426048b58cfe201c3eb883b1fe6203447d947f116923ee33f823b294652c4ab348b5a6263092399d06709111b9617e8d6d0b2e2e44605823b18d643542ff93131ad5193e4ae884b0fe6205428a86e50c35165e17e86af1ade5584aa795710cfe30a47e094d285fb558439988fb0c9e165c17e48b38dda22fca8042fda0d613bc29986a105fa) (ReplayFast.packedGroup 6 0xeac213919f253228a2186c39103be13f418684530d12128480487a1145d077e114852d07220274214888b0aa2077c515900928ee304494081e3892a23a20efc5510d1a23cc47b852d17aa20e4421883d11d23e24402904d0936405c36785930b22119416081e303be1cdc3e188270ef92f56a3b928091d320ec41c87ed1f123e9428a488b861a10a4229888b187510a61868229072210a447485510dee2a7c306949f204923a6186845316ae222e34484a10f411cb6a418b48885310a4186822907221cb434684cb1a1e30dc55c488988aa3ffa396c4290d120c34114852d0d7a0e4433f84a10f42522a214c2290722114c34684cb08522aca265c2352ab510a62a8868d0a5a1c2c55d888b111246ec3ec842909963ffa385c5ad0e15132e41d88391086202c3f68f89100a4a2c90490170b2616440da833d01ea1cb222ac6f71072210c7c48805202e164c19b81dd25e10c36114852d072219fc26584fd09de145c1868caf08a9145e5a5900914050c362d68391099613f427c82290a5a1af433f830d0a9240242508a1d099a257487a838b0f921fcc3eb8a1f101a4e6c2e6430d8722132c27782290a5a1af433f86af08a64dec346855112ba1fcc40393f510ba3f9c4bd86cf061a303a265c2290a5a1af41c8867f0a2e132a22ac2fd08a9145e114852d0d7a0e4433f938718ba08a41c8852d0d7a19fca4584a120121a2429686bd295e19fc350945523e6060c67b854d0a2e47644748a188a2f4024344852d14362efc7d3883b0fda145c21392e517a933de804818b029a3ed264ec68d2771317611483910cfe114c2969388977b14b435e867f23b10bee5a382fb06722d12586cc5d0b911c3e344870e8d9751845d28c810d2216da114c6cb0d1208a4387c54922dd1b2e114822b0722114c34686cb0e1e0e441148453045619fc586935127112c361c8822908a61b2c346822b0cfe16b46238b0d0a664e22365c22b183a16b45a6868d2a321b2c55e45b78b5a15245de8d0f297616da5c5c53316191c3e2778d630b5a311c5864229872208a43648b8b11a6160c2a490090e1e2db45af8a0b16a30ce427e81e5275d1c3e25086890d1a1ae411d8b51210217fc305870f177a52ec87a8c4c8e1f16a42d686790d4636622c1c583171e14cca0945838d7208ec12685330e1e42a465b858326390936126943709de31a25dec23b0cfe433c2498b66971708a4364839111a62d345ec8bc711c230248048a2307862dd627e833a91c35454277824c91a7064c470917a84530e4464b84530d1215244699009094226345ba906b16da2d7c5d288bf14161a4417b945509fa0794a3c9249275e14d40918337170a134c1979169075e08a4a934b75931a12842a48b5116ea368464085ad16cd2dd629a898d0942152434494550b522e545b3c23b05ee0c143c5880f22c217325a8c42b099a195c32d86bb071633da469c4530d120e44804898d18421b561e192e52a650f0e5a68a2309fa09321c8c6af052a0f0c1c88b74885719fc64e43918d1212843d0852d0d7a152433f8bbd0aa20e4436a8183085608ec3eb884d0fe6234c415442b8aa21a245dc8b670b5a1a545a88277065e0cdc803885d0fda10ac8c44b519a1e2e2c2138ed123111b5633f833123e60cdc34586d287231af4296868909421e845de855118722f4434a86d503062d4413b832f066e401c42e87ed072246225a8cc3916a2208c68787f3180a109c8c446d598720cc419a91f3066e09dc35194c50da92ef625085490cfe30f45de8c9d847635843eb4c778aa214b435e8c3917c628b40f28f6d24b2301427d90f517e92dd614a84a1078614b435e85490d5e19fc64e85511c1a1f5c4038d6110ba08ec63b8b749c1b2f8c8b28bd0993b0a542509009078614b435e85490d121abc33f8c9d094219fc3eb8ff31ac208ec5b38a8185ee2a041834d61901a3fcc18583050246197c9d984d2993b2f8c61e8a2d0d42079481883371fd63c6a5a8cc390b5a187c2138d0f1809234e32e94d490430e2c26a43c3852a1abc1e1822b183e53645d18d9f047631fc2d684a10a921a2433f82f7296e1f5ca4187f48f430d0c3508feb21f51616250916128390f0e41086c90d720a5435788d30326307c5d18ccd18fe518ca1c83c304764c740f285850f41234e14a84a120121b242a486890d5e0cc419a85b52a6a47cc19b82772972048c351935b1b36307c6cf862524192086410931f0529208614a86af1042234c4c6d35b032615d4470c5770b69234e5558c1e90431abc14a8139064a0274123868910420cc48b88335066e08a42509455177a33ac64e8c3d24ae2d0a410c19703263bf466681e515051df62168443252218ba387c52d26c60cec65b4453852a0bf438784530ef91f1633e860d28c22c9424a87d91616212c9d4854b0f731fac3e2477da8c214cc3be8bbb193650dc61d477da8c213bc299867d0b5a1ee43be95092a7e2f4a3bed4610ef91ee65d284950f711f161c5872088a7114c115cc9704551ee633e8b5728562da23bec60d15922b6ca1b8ab08e1f0bf46c185ad17360a5463a869116321c2e30686ca88a70a5433e82fd0d5e1deca30946f08a613bc38586bf109620bc3c787eb101e1c3c24a854f27521f641c58c070a961c864c684590a9a108c289470f974a23ec610461b8cfa20bc40786bf0f1e)))) (q (q (ReplayFast.packedGroup 6 0x14b419d442987860c3412685850b5a077c33582fd085213bc24d8b9b0c3b1a346238aa8893716b435d849b0d1a311c566943729060e3224dd46f286e31d2214c2fd07860c342c281df05ea10a499a8629093510a635d867f047643f49b19268878716140ef830105fe19c433b83c3201210a427e887111c110a60ef8585049a0c341e1861d0e5a0c04357886f169a2d5c5a28551085121be30e83c320120c34126858503be0c0417f86770d5e238c50b868d111110a6804886f08aa402425993831f4e182c438842890df21bc51148e3a01215242d68a170aa2238c5e388e514463e9c687883b17f6202c9438beb16a3133c36a84cc8c3b0f0c804830d049a16140ef830105fe19c433b86af0dda0d0c2288cd3012a1534470861d0e5b343ca99461da5e21aec33f8c368787161417e861d09de0f0c5a5461d85fa0c34126858503be19ac17a861d169a2d5c5a591bb084e1cb230ec5ad0d7619fc50b868d09962af455d84951062187250bcbd30d221c2c564478b84760c243c5880f22c247723d0c14d14ae29f427393c5222d126e2d68b690d1a524a17dc2fb1ffd0f0e60a868d09350c360ef853f0cd645bc12642fb907620e439a8f892276508c80b424d8b0a16b435d81df05ea19dc33f8e0d049a12cc2a490092a560bec1e18b510a5a10ac18684f909fa1e8450b430d8a5a0c34a738b6896a32e545058ba516da2d445af4b9584762d9c1828c81146e1e3c34684fd248d0f0e2a486bb0cd60bd433b83c30a5a160e6cc84ce878740242a485ad0d760f0c5058b5f09fa1a44a3c8d610a6a2dec87a8b84878715246aa8b67067714d45ca42fba0120c0417f86710cee238417d833b0a5a1aec33f938729150cee5ec8c21178e0cec1e142fb8cd6160c17d48e1a012152427c84fd25ae133c2668a1d0dab04ec30dc3ab006d160e29690090d7619fc5de8bbf143207948a092590d1e15344d98bcc85f7402436a424d83be38342c286bb05fa0bec12685830a5a186c2a894e509de2daca348b5c8c37153c5cd45838b062e92126c2fb05fa077c70685850d760bd433f823b2a8a160ca37824c85f70bf40ef8e0d0b0a186c5ab82fb1695186e0ef8e0d234a0bf42c288e10c3613bc60a8bd728d62f1230dc6bb0cfe4e1c35d861b182923864708c089c1b281c45a4d558cfe454a46dd1d911b516160ef8585052a33de2a4941a98ef0d0cab684508b0b0a542a486bb03be0bd433b86af140e31dc2c2823b174614b4a6b45858a920c143c5880f23ba0e2c26981230b0931de0ef8295140e402435d86710cd619fc3578be3145a307c0f2852d18ee40c461e833725ca1ba460286df084e50ba503d0092a56152418082ff0cee4d6c0c985272ac215dc94a90b30276035c0658037040e10cc05b81ac87a7152426981af08ae4de2187c4a104762d9c2158c8b19ee1a34a2441df861e1c3c0ef42298a9210ac68787f483bf0c3c2a4822903be1abc04e898d140e55c46c58db11756128421585311a920f4c3488c86973f1aec2988b9e970f128435d8b86940f0c3c80484a1140e1aec4c6822903be15246aa8b9d141a2d8434882f7170f35845be90f5170e219c2988d99824640026b0c60b09fe477c7b592489aab0c3c2508a070b5a1aec4c6822903be152411d842b16ce33dc3058f970f031e042e44cf7a90e43d46274a078452077c3578bad047626e435d830f131a152434494af192e12842158d610fea207c42f9169140e36d48de8daf184b1a8c33c85bf8b7e4d1a503d447061d1dee1da8458861f08a40ef830f175608ec14a82fd1b661a34840860d16550c3e187877b0b5a0a5417e822903be281c3468c470f8a30942978aad198b1aec33f823b0fae3fcc406951e984b16b4a67477b861e16b414a822903be1dec3468c47161e1aec33f91410a5e2dca3e2cc47161d1dee187829505fa08a40ef867f1ae22ebca5e87c52a110c3e11581df04520bf414a877b140e16b43468c470d760e14587830f15a1281e35d867f1ae22ebca5e87d71fe6203447d486b940e21aa5b9cd5d173a284611d84c0940f16b43468c47070a2c3c473c4c129cd21ae33f8baf297a2472114c1df0452309a1c8c68d255d08a60ef8b4f04520e44346877d8e162afa34fcb9109ee28321c8c22903be52bc64b83910d1215244738c2b0d42128443384cd02760e2c9a492911849114e9728b728723077c17e8c2a8453077c3578c2883bf0e44114852d03be1df427e84ef10d6114c2a8869f198a284a435c3910efa13bc27e81df045214b42d684530d1a1544623869f230252bc64b886b14121a242a484a110ce133409d838b2522502c50847a19412281487a8f6d140d1a7e34686bd0cfe08ec36987d7109a0cdc7f987f306620c140c186610a29114e1c8877d09fa077c114852d0d7a52bc64b84530d1215243d088670942402409d84cd142e21ac34f838b25222842410c12310413176296867f27111f0e9eb8b648efb077c11483910f861df261bc1dd24b1222e3ea876290df11547d3482791d23ffa3e1c52d29cd1e86250842a8efb114c2a481df045214b41c88d5510cd0c36296955083bf0e440ef84fd09de0c342c8ca2b0a2f4024608430d84520c341c8868d03be13f4277851709f252bc64b84292012126e3858aba8853288450e886f0d121524250886721ea133409d8a1f0716) (ReplayFast.packedGroup 6 0xa2c327424b85ee160a114cc791f4e29fa113d56105fa077c33e86bb024e02745e58b7723b213f469641df813a049c3578c2f0d060a540ef8dbf044e092c33b82f50cea0bfc1148127013a1abc6df82950a921a240c991790b2a149c2b9885d258e0f4a125c227024e1abc04e81df1b7e30bc3418295045608a66ca8f6d1a1e3542113c1270d5e02740ef8dbf185e1a0c66e8227191e1a5419c8e0d1b2a306c34e4227824e1abc04e8cdd03be36fc6178683052a1aec4c68d9518361544403885d2795077e04e81270d5e27244e681df0dda1a8463b41df824e1abc04e86bb03be306c61782950a9212842678c8f02460e720efc09d024e1abc61782950a921a244e489cd0946064c4c691790a4e0bd4338857907a6089c09194df1aa1049e35781df0cee0bd417f8301024e08a46138db11756321c11d83050f1e211412585490d2226d44d886a90c16133c26686d51a29092e09381df0452309c5d58c870cd60bf46b68db30d7250dc1b08621290622d2114c12703be0c0417f82f50cee092c2a48229049a133c2668123027204ec1c582fb08aa230c4638a0d006e13fc1d58b7c85f7092c0ef86770a920934267813b02721334114812705fe289453484ff07562fb2126c30d05f608a41258549024e077c04e824d19ee16b435d867f118a12741878b61173a2ebc5b7942b0672142c9fb86e2861f16b435d830e849b0c3417d82290496152409381df05ea19dc0c991790a4e15342b9842307a60934091878a861b0bec1148127169e0e4461542fb85f65584114824b0a9216b435d812703be19ac17a8677061a2d845ce869120122e1c506430d8a922d9c6aa92e5290d0bee0ef81272ac208a43358bc90d221aec33f8453228108a6357812703be30a433b824b0a922eb417a85ad047652dc42f8c89137226f435d830105fe19fc6aa82fb1b6a1a541868d8d0fea45a401b83af09a6048c184878504521c2466b8507251d0c360ef824b19ee281a17dc6af03be19acab092e50fe9092e17d824b052a0bf4093839f061a52f434683c316e608ec2978b9087871a342d684c10f890c361868b9116c22e74348849522950e7e17d824b052a0bf409381df05fe19d417a8677032614fc8bc85270a9a108c1cf823b061a0f0c63584bb097a11521e1c5ad0d223e5c26085ff0c1635c46b58cf925060f9c25b439f8a7e077c33b81930a4e108c17e92070ce2092c8bc92d30a9a0a542d681270cea2d845d7869f0d224a0c9e280b10c462ea423c85f2861b1aec662943718d50bee14a8127169e2f24348877c84970a5417e8127049621ac125829505fa049c0ef866b0cee064c29f88b522f2149c2a68423049a08ec87e8c6b29ee520c62f424d96c22ebc34882fa84970a5435d81270cfe2f24605824b2a2a4762125c295024e077c5e4869105fa30ac2d682ff0cea19ac33b81930a7e22d48bc85270a9a108c94186230972530a093c1df06020bfc33b86af049a049c2a4824b099e133409c813b061a46cc27e83ab10fa21fca88430d93c6277c54c803709f60eac693424b824e09340ef830d04960e7c1e1852d085731f4a688ba08787077c1268127061a092c1cf82f50cfe453c3c78305047641ac3e1439f8a920bd433b819322f2149c23d83d302464924ab0917684970c340938549049a077c33b86af1772092c1d6839f049a1abc5dc823b13be278c093854903be0c0417f86770cfe064c8bc85270ae60f4c091813b221200dc29a84331aad092e186824d0d5e2ee40ef81270a9219dc12594d9073f367c296842a849709343578bb90476277c4f181270a92077c17f86710cd619dc04e819322f2149c11384510af20f4c6ab8139027614d418f824b1c5e10aa186c24d0cfe1abc61c830d18764ddc1cf8c1d0a5a4e1a1cfc1df049a23d4093854905fe19dc0c991790a4e15cc1e9833b82765192186c24d0d5e30e45e7867f2ac2550460e852d23b1049e12681df0cee0bf414a812709fa13bc53c8c11130231c46c1897d172e1ae4a1b852b26a214d40c98527016234d2093c295049a0bf48bb867f061a126c1e194610b6e2e845dd88cf119a2e5c5b284950aa250ac7ff85af0b6220ec41c87db0fda3e2499c84c52412405c1cf8127067516dea3094371936317463e43c383be0f0c33585858a7e45ba24dc53318e243ac5cb442981624db21e1c1df052a093417e91770cfe22d4a30935122810c360ef8295049a0bf48bb82f50cfe027447b88f3187630449bb8533061a3074aa4849528ee4e0c41d88390fb61fb4418887b1f12131490485af0b620e7c80b810b067706fca66430d83be09346088533052a0bf461d88f511f219dc04e81930a7e45e4293854d061a02c4a3b8c0316f24e0a186cc110a660c044c18bd503ba3f82126c1df06020bfc338866b05ea19dc3578585049a0c341e184290a92402419d84f909fa4b5c26784cd024604ec1c5845510da186c5024455847652548ee433ba012152419d849b08aa14b429a86cb14162e143468d6121ea2dea22ac5b70b5a1a348048fff1076202c314855108a918a62a488bf1182343c5c2928716a22dea2dbc5ad2911126e2a485ad0d76355429686cb0d1a16da19dd0090b5a1aec376834308a2334c36f80950306062c2a6857b067622cc29692f103ba164c40088030fda20f48b685148677152411d8d5521fa)) (q (ReplayFast.packedGroup 6 0x20541c591bd26de354a2c1cba3247235022b0c453097202745cc8d371b0215a41cf85450ac215e60ff86f90b4d15862b48d65084e16b435d867f0af234041ca882f22fa203c3e3856123b915e62b48d65084e16b433f854525363614743917d0c4a09dc8cb8d7d065e07c41f385fc8ad3158c8bd44538972114c283c09d09f71be40ff85450b4d114e25b83ad0cfe02742a288d308a613ec6cf852f092a141a27dc4b711a6114c04e86f51f46114427d83ad0a17151424a852f0cfe141e42587b9275113ee5d18c1f098b08ec04e8545232e38ec0cc8fda88a7234c5cc8d81130a02742a286f51f46169c2ce81fd0a9a304c228819908a512e697a809c896f027424ec56d0dd6545a24dcda30fb2356a22ac9011095114e11d8c971fb60cc471e81db1f750a6611d8331066a0cdc13b82990eea3e249284429813a1bd40c98429004e45c2228cfb7016611ec89744298a8a064c8b18331066a3fb42b28569238d0f4e6d0852f1b050f0e64b809d032645c47f6802701c210c42b29122873f0e7c29785311a6d0e7e6b285371a810e461a5818b06610cee1cc8cf4861f09342b880e101564a4a186c3490c761b7a126c6eb0a8a456c36e422b86924d841974229813a049e37585450ace458a04ec09d0d5e049c0ef8da9134e089c295824b045609346a285311b0e128c0c982291146149c17f833a849b402487a945e8457092c1138127013a077c4d389ab0d5e36a417e8d6909ee14dc2978a851a8a361c0c984a9226202c4115424b844e14ac093809d03be269c4d586af1b52092c126867705ea308c64186912492048c269830d1a8a14c46c381931c1a06ac0d781fb23e90c3633b9184849b092c3448227024e02740ef8da70d5e36a433e89a7135652bc1148d870a6235141268dab094243d48b48d11120e30946d2424d824e077c04e8227049608a46c38531288e3512125c227024e02740ef89a713561abc6d482fd1ad236ac29b852f0d1a35146c38193049619dc17a9131184602c49268a848497049c0ef809d044e35a42978d8705fa08ae11588d2844f089c093809d03be369c35d86af1b52092c33b82f50ce219d46118c832002048c1268d6905f71524267424d8d221aec33e88070f2613cc25a8d1124ce36941f385f909ce093c09f83168497049c0ef809d0496369c6118c830d761524a6e424b844e049c04e81df1b4e1aec3578da90cfa0bf46b48dab09e634446118807105e217440d91bd1b4a1a8c1f38c830cfa201c3c987d705ee400425a83410b5217e41278fe7298e4482113c127013a077c6d386bb0d5e36a461193d71905077e09386af013a077c6dd822709de13f46ba9009152108a6115898c844f027409381df191a0274357812703be36ec5d88c2d1d9e43f20efc127013a077c1878677049614ac29a822709fa08a480484cd28ba0ed453642298a6a14cc33b91b512ee25cc6988a75032602c48984227849614d4296852b061e0bd433b81df024e0274113824d1a7a2ddc6bd8995132245a43488228849b0bd433b819322f6489cab085270ae60f4c091813b049a1a3492488eb237e2ffa126cc3126063242113c24b0a6a14cc187866b044e049c04e830c845308a4a88424b861e19c433b81df024e027412685492012092c27e945d10ce133496b887902760eaca88424b813a077c093824b03be0c3c1269009044e19c433e86bb0d5e1bb41a18cd30a9a30dc978424b8cfa4e24125424d813a089c187866b05ea077c33e812705fa0bec1cf824d09de357c7b6830da90634c2126c6bb049a0c342a8849507210e7e17e809d044e0c3c180867105ea19dc0ef86bb024e064c29f917b0a4e1534a5c8423073e13bc27c84fd181a1e840fb906120010e7e04e812703be0bf418782fb22f6153429f92070d1a3ffc33b853f0326149c180883910863e2440290070b260cdc0ee83331fea260c0d680d708510e46346867d0d763ffca00883b10721cd44188f890c2e184c8db43618dee0db2187c2270e1e089c093809d061e08ac8da430f844e08ac17e81df0cfa1aec093809d05f60c3c27784f91abe33ec2a88807105e212c42e881b0fd646f497493f51ae6188c7f394be861f09342a8868d0d760c3424a8826861b30349eb8c6c849b1aec12642fb9af213bc1254295900e5492126cc7927ae3062125c6bb1afd089e0ef8127013a089c12686771c1a0a542a49009049614b46bd8cc71b2e2dd453f42958d7646d414a424d844e077c093809d049a14b417d898d2012331c6cb8a7f09fa541a17dc127013a234c8da424d844e077c093809d05f62634804867d0d76093427e945d14fe2a5487a8f6d14d9093633e93870cfa242a125c6bb28ce093412584fd14750bee11381df024e027446986bb052b19f4a338807049a21742778c6d1af232eca2b8d5e849b19f49eb93891921089e093809d05fa1a24ab08295044e0bf404e812703be5584804952b06020bfc33882f50cee152433e86bb05f6201c35f824b20021e743c78c4516c631e451d8123201e0c1427e81e5252a0cdca3c835903061944329824c85f719f447091d9179508a61d794e8844f089c04e82fd0d1255842a481df024e128480486a128aa47cc2d4818304520a569728d3c845319f435d88070f3a20ec114824b188a28ec27e81e5201e4504ab38359066e194c5b1824d8d76) (q (ReplayFast.packedGroup 6 0x2c6459288eb168123ee7e280d70c7923de01d807491e7305499c8c208feb1fd475092bb1e1123ae33e940e91b7236c24181d5032215fa473c0cb019a18f245fc67d274d1fd645f87f4917b18f432248359d823d547a18f671ec23cc445e83f904d20cdc57d883515f92246761889091c70b4c12e48bd9d823d7c79e8f431e923cc403080ef012211bc15781c7117923864708a5709fa33e2470c4f709de296a46fc68d129d236e24190af01b618f2467c68d266d1aae19286ab1e5a3c541328ebe919b555ca4b893f1add231e3038944918b16ec2ea48c18a6614d469c48bf84de098c75446ab96862c6459e8b2515922804095868f0d5522f6134877e91770c747b148b79d8222d67a182691e6122ce567855115a122262a484a7006e04d42674709871a1c2466b487f8c0a2ada3f1c7e3168634ac3048dc48fc733f43f19339164a181c6ce47e38fc61f843c788431f0230ac5fb8f85159121ae7ff92f719f9209e43588272aa9193e6558cb50726330a314c6ad0c524c04327487d816a494a43ccebf268a3b7a437d44518e521b64368ca9198213b466b486daa8613cc2778ca290d734ac6c284ed1b69209e27984ef1a311f163498c948e131f14384480399d633946558cc3199e4c0480c47f59e3e4aec75a47d980ba04f23e2cccd0aa2335a3e1cc7f18ca31cc62b88bd19111e563ca885e822f045c08c86788f73033406e82068f43152c8b94797810607d4042478b83ea50523c2c6cb1e3e09b475a477d8a7e14823bccf551d823d8477183f910911dc644e860713591cb680294168e4326e444e891324de26b2385c2551fbd1c266598ccd198222f465446a7823a139a243c4870d4d1b8e59682551b5d1b5e05481ac8dab12c429146cb84d609d475446a7872613b47b7469fa7564ba234ec335065e062c36b464fa7e63052314d3f31841188605482a68c3f062c0d080e105920a9a2bcc33f21f115c689f8770885302742a2857908511316346867f23be12ec9ce442f885e3eda214c09d0a8a1bd47d185a70b3a19ac0f88429098a16d40cc845d085f44bc2178fbe898b027437a8fa30cd610a40f881fd0cca0c342b8907f098a06647db461d8c3a13cc27b8a608c3b33fc27f8a78894b469c2524455892a14bc22a44c5866245c426283348c371a8c2fa45fd89ce43fc27043d38cee45a40c983d28a33107ca39903c8a17242405944a58a8a0ed43cb84d5094a118422c81a31f7e1692228c27708a1132e0c98526845308a43448296898b009c8e344c1950614c4538449993a63e42228c4230c3d10ae06580c9069910765db823b18690f4e33b9227237e149a1cfc1f90b4d0a6e2d686188453027427d8228853315148cb4229845219ac14bd325013908a6114839f05320a6c4699461013a1bd421583d30d1a0a5c5a98ba1286214bc24a8fff142623a40fc8348852f1a3404e86f50a8a107429782971839107633f938687a70f4c20e442ba8c219fc67485fd19950a6e04e86f50a8a360c65f8b970d1a304414bc23b052d0a66114839f0532234c14d842b0a5e1f642288b4929ce2e32228c09d11a610ac35d850a88572e945a6868d29ce2aac260429b873e0a6435d867f053614bc24a87d912ba4ea441786bf0fae1fcc1c58399101e1e3c41e88fb251a10ac5f3936f180110ae04e85450e410a6e1cf82290532234c35d829b08561a34228823b11cd1146346867f23724502215cc211a8644fc590429b8d7619fc14d868d09964e1c5088abc8537027422886f51f46131461042998b5a08a41cf88d305320a6c5cd861d16950a6e2d6839f0d4a19fc04e8499053610ac11d9567161a14c4765442b8cfe30542158bf8853702741cf86f508a2026c28c823b0c920b5c14d91e10ef114661cf8c150d1a132c55d44998dea15146048d6704761a3414bcfff0bf620f4091829705ae192214cc8d3192e19fc04e8cc317ae2dac4938cb70d1a08ec35385ff197a0a64656842b8a624e2214cc6f508a2190483a809b015618d4a068298869315348d6430f858e0d32114c39f04520d24187842b0d7a14bc24c87c316a5126633f91d9123a2f3a215c42b18390c3e1c88229192e19fc04e85450d7616b424c852f092a1f6428c830f285622dc30d430f813a1bd41874519892a14bc35d867f23b225743eb93a90fe63fcc406838b11f61c845e14499813a126445f861a89331264488861a89331a447c1870b10761e1ca5a8abc861f126446d830e86930e7c1a48c11172e53446384349992e02741a488bb0c350d261cf8c9704520e4431086a5013a0d242988519047643f498994f08a331bd446f8bf9061f3e8c332830d061d0d261cf8229192e0e44310955d013a1bd4352867f0a3226bc8ec8fa306922434332830e8c4330245c7823b21fa31a228cc67f23b225743eb882f18b61fcc41e881b084e4a3489d8c6f04ee26cc28c83348c3715b4309c6a1049917f629793868b6f15a404e441d8cfe10722d8c6b90d76360a2d4c33906a516561c59290873f02742a2839f0cd624aa19dc39b067515862b689b2893707e49054453803604f4a87439f8cfe027422984b90ad20e7c2b094d90936355c6cf839b13324ce22c1c343220d126e04e8453097215a41cf8561013a15a4a6c8545093602742b485830fb22d6467a449b8cfe4a6c24d85830fb2201c42593a910ba) (ReplayFast.packedGroup 6 0x47e418e87e30e1a01a4a2889251d8629a4314464fa64a152c14e887d047a3efc9a1954d06650fee15485d50bb2025c14186750b760fec1e288d3127d05de4a78687264a05dc11381a10c9e090c12086cd0f2e0a9c04b828110d6064c8bd88d3035a15cc33892d30f1521ae4a781a1044e1a1c327824304821b343cb82a7012e4c942e985bb07f624fa3f1c32b069a07340d647978ba619d446989448d9b05dc3278b69129e090c1168687264a0a2411381a1071617441e58917139e0dec265838d11e60a9c366937b157a209c94b87c28d9b47e4337838d0716053c7ff883b10721f6c7c48f6319fa21ac99c8123035e06c419581dd0f2e2ba43c287e312022aac366890691e708b40a7828905ae3eb48f88779157a33f43f1866f22ea21ac41d8839108a048c3ed8f890f4606c499c81dd11e525165908687264a3b342e9818f0b7624fa327c1770d0e253c992814f0512089c0d082a9055647e416b85d50bb216ec1c583cb026e014c0d781b10326077418e866f16da2af467e8fff107620e442287db1f121e8c99c88f306b2193a479c31d06b22402314cae91e9105de4a781770c52090c12085d30a8a14fc33a85bb07f62c8449f48c59d862a444a289488f3f544401b818f1d991c3601b818f2a5d18a60bb85d887f719d4339818f0266069e0a3812082ef05dc1bd838b129e2da411385450a7e1b0c0a782890342069c11686491f5a47c41fd8abd0ef10fee3378fff10761f6c1fd88f312ba1f8c17b862887f719bc7ff88391f1220ec3ed83fb16de1de21fdc77919fa4ce448041a7918a05de1c58b69044e151429f814f129e0a240d083cb048604dc02982a9055647e416b870d104e193c33783fb1ffe1e7c41d88390f0e1f6c3c8895d11e60bdc1ac830503ba05dc09f8317034e2db41338ace8e1b06844a783cb04860aac16b82270a8a1a345b98abd10da1c345bac3390f852dce4a781a10796090c15491f900a614fc1c58b69044e1514361814f051245d441d88390fb63e245b68cfd267224045b7d49f15552ba676b8f231d7209b49a2490195d23324480897a96db3cc478b8ec11dc609949a248799d7e3c5443c82651e592dae31e864096d3089c18e4b678aa223a25b2c9351d8613bc49e4b5f89fa34ba5acc5a70b3a07f40f88fba96a3158c7cc4b4d9e2e3b8c1478f3c96933ba474c92cf1d292d066548ce30c122baa416c6a310592c8604a809706692bb65768d6f0a6a34da576c5330a6e352a460c8c11ae214dc6a649af813226ba570c57f26862b760ed833082e705cc1924ad7887216ec4e74ad58132464c0c881ac959f181459e46d583221b52292d0af0a49284e06f8a128f2f014c3cb4abd99fa13bc2798d130c0e2bca555d17519fa20ec41c87db1f124ce4a0b8c4d0c222b3a548d451124a5134761884714d30ce44814a1781b640d2480cca10c222402509c0cd05e5089e3439325044d282e02290e8844f1bdc34382270d8d281e5458a99150629ec531839714e1277e0e8811b0299276e48b86410c7a49fc351805f07960dec27549d3806244ca113c22713330bb44cc498d923a30a46d88c8905ee2632113c52b044d26e602f85d2935f0df401b49919b0a26446da497d961e09546b5437f85da0aaa0d3cd2504aa2bf20d0c37f0d0e45bc0d381a106de253a4aecc81267231d20d0c37f0d0e45bc0d09483034e25744be835b13331bdc32449919b8e34ac6ad83971b452636aa38d4b1b5e3634213937292fb1bdc198836d0cea0bb407e91f50bad25761bf868722de068437b8057043a257234ecb170d3a2cfa13ec61504f92576122883585da19223e1cfb309f220d2384c709071a50e419c8c890aa21f0a3c4c78906091f1680388330f8925163128944929f1a1c14b491d8d064e92168c2d104b9244e16a863c921711fc1f648db831206ac0e5812086ff247402b88db06fe09142de85d290071a548ca464f8c9e200a46dc687264a244c2de866d0ce6242c05780b506fe024c46d89110efa4b4c01b48db8b7a02bc05a927f0126176415186490d86249c21e866d0ce624fc27088db0c8924fe7e2953d006d249e95a8644923b0dfc2ec49118a7e2442489c37f0ba5244625881910efa243622485268efb14fc3be8523087206447e2490b86fe16ec2e948eba9663e3c8ca418d831a148a34ecb2315f60e5c584437f81261a1c02c932506fe15241d986c711d623ec04e92f305420a8c34e864491f719c437e951091d71a1c992809d0d0e0dfc2a486c70766016404988eb04820a8415186450d3a0c0447d951091d70dfc1d980590126175433a85bd11d6242c1528335065e0b9c0c5834c92170a7c14088bc91d70364444437f8d0e4c941bf92f311d60a8404e48eb8b724bcc343932500b2027405a824105460f2c322864906f618dc34e825b27bd20d66258c4f09de315a1fdc83d0fba3ffca1d93391b090dfe3439325013a016405a83cb0d0e4c942dd85d50546192436182a1063a08b401a82890c8a188c471869d00b20f2c1bf89db09960e341bd89a905ea0fec41a878515de2bcc5788afd15f62be4ab48aec906b51847608f311e8620d4134937b1da62b2a41acec11ec23cc47aa8f43106a09a41fc854d11d62bec56e92fd0d3e0ce456a862515ad241e8ba88cf108620142c98b290c4a2caa480cae30aa22b82475cb43167a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c43544ad78d1e4312170c0ef05c201da56ac68328552b3e232848a95573e3ca594a918ce6148c2938387089129a68ff9006941b11ec21b4a0994d228342778a0894d313f427b8b90940f151c23044a7894e13324edc4ad09cd035e2d6880f1036035c2e449bf85da0d824d8d09324f24a9405a83b90556086c01b49ad9f7e55624d3c05f135d22d60388785116923ae34a88ea8bcf179c2f08f54933b1a547fb883293230a0404e470586ea012c382473180c21cc24c6c1c52659262e23983f292bb11b41bc83d692b7162c0dd90968e7700ec39d494986c61b1a49ec4bf0741230e29d934a83cf06e40f34835832619dc19847218a6a201a06cc0d50e421a8433880d900de01ac27488d30afd1dc60c9833083cf03b40f3903f00e91c8606c86a101aa475c2bf86650b091bf6350806f00d612a42ba84ea805322740149320842b202c39a91af01af488c1168277054900a610a89ad0d1e1dc49f880d70dd21bf441a80d70dd2202c761893d042a1dc44d680d900de01b4034802911864d644d38687275a256c96a86c70a7e262c21b8f35084e26c237ec2150d4a01b418e872081af08543b889bf135a036406b806d136218f431292d51e6d085637e860d04291bf6037806d0bee4b1431189bf1362414c423883b066e1cd4351806d00de17dc31185f90dfa19d44d3832f04ee488a49fd31b0bad245e1dd927e91c717c4471400988ce0022483c151265d0c36374830c920302d499944cb8a7e132a3bdc5470ef523ee0ed8fb891e703a498a48cd8a722d4236ac53f0da9231e29d91a2918b1a0ca2948bd8d064cea43cc6e922b50036031800c90df101401f80748287055c00483f91f8e050c0098005224d21b6046903290d70bac17280e090b314c43eb48278a824a6a3f1c04f01011f0e82f86a88f3f18e48af42c9859247921a2c347068a0382384d07d0c81054e7768ebf02a63bd2366c85925011aae2a888328d3b02a49df418983120482327c3eb0c5318d499f461f8c6e191230ec0cf01a20d34a9d41a7aa2200dc099818f095a069a21ac0f9016d0fee2dd83b30ba50f16297853712b10ade29793a8847b14fc49f421183fe44a20e4c625181d0686ab585330a6e33c20bbc7c310dd02164a7817725e60904042927f078e0ecc2dc82270d0e4c940d09319111106862a4950f027254aa0cdc5bd048217520bbc94f010a152411381a102ee066c2ec88f30ba6090c12082a70b764bac38682810fc5066e113894f02ee1a1c99280850a9206841d983c7201254ac0e482a70502066a0e4c2e703360aa4120879e83370a0c3f1870c82ef5144a268ec31122231c4624085810a49fc0bb83b10a96253c9798243044e0684343932503360a9c04b88fb08ba08f49a1864521820cc20cdc94f02ee1a1c042927f07624bcc12185b9044e193a0bbc085129e06840bb927f25e6090c1e5837b0b72090434386c7033618fca534177810a16e493f894f25e6090c1e5837b04820684014802f02ee066e153828104b64c5a0bbc2ef053a40a42fc85f70ce218d430f8ecc810b05dc042854b129e089c0d08687264a54ac0cd83fb03921b3415341c9853a07249a0419b8d0e4c942a582ab0bb217541e283b10cda21f411e847b1f7e4d0c9698ad523ce54ba042c19b044e05dc192894f03421a1c3639325056e0214153828104220fee0d881ad022a4742108c7b911790216121808505120a748f8863f042208f423d8ad684230844466861d157a3dc215bc687264a0aac2ec8fdd0baa1f6433a95350362062c9a0419b8d8619240bb894f07f6090c120819b044e1514a9582e70d86174c48385bb23ae1e7a108cf391eb63cb476f8ebf1eca0adc1088615210d0fee2ec819b929e05dc36182270342066c12183cb122e19241bd82e7053a241c983419b9fba1f6429f85450a560c9414482a9055609dc8fc828105de021c1fd819b119a281c4808f2d1d7e3c54776812b04ca2b1a0cdd1f90a8a1b0c0cd81a90f722daa1fdc8270d55066e2a2819b0656277c5a4887910d62dd4436417787f6253c0d08629054e0a04343932512920aac121821b23f2025c13b8177289a089c18e87e30e1a12ac34e8193099610d43c581ac8d3b2bb44c8898d0e121a7479f8f2304d63d224a4c629128b1b0c324493fa40e244401b48f38482090c4794779812a06a2314c94f0ef20904121862902ee5134479c5d30cea16ec590879e8ef31764314c177289a253c11381a10d0e3f74479822d048609047d683cb135e245c992862915da0dec16b814f05120c7426587791322552c5a0870921c6325462b860915b118a60bb894f0d0e23cc8f88fad264a089c173828903421b0c29f8628920f1904241863c8c530c745768991029e1c24314834d0f5203740ed89da91e7253c0bb8289044e068434382a923f223cc99285d515da19d43369119026e014c0d78193065626440a7831d0e1218a2435cf131dae3ae4435934491e7089c2a2853f0a56253c0d082a905ce05dc14486871322175433a866d223204dc02985450a7e47e40a7831d16da1c244798ae8920324746be8d371aca360421393dc91e70cac1a681cd035121ae79182651d711e5e6be86251b011b3643e8645133a42820bbc17707f706842a58461129e06841138687264a0fec12082430a96053c14485d10762193c15380970502) (ReplayFast.packedGroup 6 0x2a2ca4b8687152627fc11b88810cca19a44b98a970b56172c404867b039615ac270856f064a1ee444c456f8ade120c9d0809c8adf07ec335889901c22644956456b8cd61a141f18e6d064a4ab40fd899101c107c63428a2d0d0e2a4c4ff823711021b14360856b03e215ba2b5c6c50d8215ac44c8bab03fe169a44cc6870d123984716824726ae017c124803507a226c41e7449f83de19ac3428689113228849ba8a25096a12f424f8a2f180215342b18a2311d2414a44cc1ef181e226447049ab90d653e2470c5dd0d1227cc11b86c511c20e2c56b8a7712e6295c27c89ab1779238634488e1252229da470c68912e6295c27c8a73093e29f434691df14f1226627984bf181e07bc44c88e10d1a477c5304899981e30dc25f929112e62262623c6c5232d30de0f786c5232e1a140ff8c1b864a39b2607c1ef0d0e19ac3448a75096a12f42778a85093e2a548298c010a9a158c4748a7e98031b14360859c91c31a24470849f14c919ee3428687152616ac33d92c915061af4a779512893f1b1494d401786ee127c00b4bfb8e464c8a5f3ce251c42162c2c78e8297b3115c1e84bd581d62574222912c97a7070c9964b5981e221ba0f9c6c50d8207cc2b7c56f0b4115ae36286c10ad616723e1c6910f8527562bd9110939334449cc8cfa938b1b04320907509da19943348fbb01c2120427049ab89da0b7a4c2d0750b4e19242b591e492ef1a1c344908891531a14278812b1851072e3328669039e072c272489d945a08ec549489989de13dc54348978cca19a40a484e5039e05e2331c2f7067226722eec1230d8a543a27ac66b164113b6332866925b10e7e36086410902107a16fc6c50d822d62130c2c90c8107be343889704c207bc27984ef09ee0b7c4f789f90bfe25cc4fd42df8d8a1b041cf81230d8a543c343889d15e62c9c27a955e83df098444b81230d0e1a1456388ad166a22a409589ff05be2cec3008afb03de13b433286c10cd203341f18fbb09c113b634288a9115a1b0483a86c11132192216fc685112e2b1c09589ff115222b409184f515f613b459681f905bd13d609186c50cce199433483e709ce13842f985f902921772130c89704c2180c306860f0cc613d44bb89738cca199c1f385f30cd2138424184e703b21b0431b8bd912e525de3428a97025630d227ac8970c06183430786630246199436086850cd241d4320864909ea27644ea81ef11320f8c24184e091331b143c580e101fa06c227ac6c10c82199c98c82f90c6a01f427a41ef8cca19a40a481ef12ee139227ac6670cca19a41f384e70be617e40a484f48cc7048c342894d17ea2544691812b14c60b7c36090750c8218d43c542df8d8a1b0434281b1135206040bc8149063a190416f864889eb18dc5c34261912e1b1434386c10d0a098427a84f309da2a4c1cf8da884c3225c25a81230d8a1a1c33386650d0a19a444c8c2f1392347c4e6812b1526261427384e1027e076413085f30bf2177624182d312e617743c581b08bbb03e420f42618d0a1a1c6178c8f05ee1b0433d8db704c2095434b8e4b1b920c5c2ee8662930b1a1434386c50cca1b0433483e71b6e466c6d4898509ca098464782551c8a393c0b5858b0b123c024c2c6850d0e1b144e689c90d821374a75919912ef1b14a7586c1174607547dd4899912e048c362868709de181c27b889912ee13744c28a5d1a2207e40d889a902f12616037889709ee181c34386c10d0a1a241f38b49151e27145e9856f1f7525de36286870d821a14344897707ce16745a449778d8a1a1c3608a5d1a2207e42d048998d8a1a1c360889914ba0e7c68848998cd21994270889909cd25ce03581230d8a543c070489983b201ac36286870d82107ca3990490b4e2a144d5807d1f75225e34386670cca1b0434286890cd2225c44c89771aee25cc30386111ae633ec5ea8be69133199c33286c10d0a1a2433486030c1a183c6be898513122fec68048978d0e199c33286c10d0a1a2433488971622226458b860b0bfe2bbc5898bfb87ce2f9e27385f309c20764241863701c22f663248101083d2f56343868919f60f9c6b94bd38d8a1b0410185a68bd31a5c2f4426184c20b143214bcd8d12400a5dfc23b0f012ef65de84f3177d21ee43d9392978f0a0c19a4bc3846e1e025dfc4cd14e50b2624182c8977b13cc2508a7297771a842be86e095bb075456e45218a7a14825dccbb91d5e3a8a5dccbb904d209947884bb99e1609bc7904baba0760c920f5c58d03d52ea608481b725cd129e2a484a6886b013421a4ba58d021a0c5104119822a04642914ba38d8a06aa003c475000d2e7607280768f2f188c3cb86df1b092e5e1358f171e86098c798426b84d609c41338f1e84d73c3c1358f088d9f15447c487eb27da1b3a325c6bb0a5a192a432c86524e52abe59a8ac704762aba5b1c233046a30ba5a2cb45179608cc5b14b45846e08d45a24b95939a235c11d88fe970f49740704b8584ea01e25bed2d102c6055c77a4b7988f614749584b778e361fa42804b75807201d25b9c6b919bd2dbe3d7872a96db01442e9824896d703fc0e58206859703d4870422184420b2c12d478382261e0c0a64b69a9b6072c0d54b51809e04f25a4cda51ae613bc6db4b4187ea43ca574c37d089101960318065062d098616982608f032ba4328878095d3)) (q (ReplayFast.packedGroup 6 0xb412e80cf018a006c81e824505160d3496088ad063a2e5a145c02d00360914068825d01a60d0c35b89131242278c47f88d713ce276445682330c4a3c32137d24104de006c016824505164b0446b426f8ade54b406880cf012e02541a6833504de19c44ec86b306320d7488a4365812e02542b5428b8126025c1b285cb1d1e0a2c74945cb851a0a3c74f43858eaa061a137c0d101a618f4016825d04de178c1c245a18d5e273417189d90adf034c06880cf0046031404b8095170e15ae19a845f8ce241121fed2c31d350f7e06880d30c790e1606880d30c7a0344016825d01323ab404b83851d62177c4e843af8ce22c821c2cea50c2a3ac21b2ce911d3a0a447594317939a0b8e30188ac84df3b242f08eaa83e34a248ef88130caa4ed20f3c29f058e0cd40e980e083bf18345e141cb875e10cc22f412d9bca04b474241c989ca11fc273412d87f239fa094c1ef1cda04b40e5812882d70f8c2734129825a04a40ba81c902d6053c0f786851bca384472e803b01de01d438a874317a639bc1ae831c83971a141b2831c839305ac0e4812d025207bc33286850d1219a41f78ec326f6072c27384e508fe077c0ba8de5081e3a120efc12302fa03fc4d482e3010638b400d80531cc212fc9dd81f083a3137420c416b825a04a40b581ef1cd9072609681f9025105e634891fb296504b66238129024615ac0bc84f50d0a060418e81c9025a077c0f3868926f612fc03581ef0d8a1a1c1c28de5062e06c45d191b1015e2afc0e8826f07c60f7c43583d11cb50e16342812d0d124dec2b5841e83cf1a1c34281e709de30bc563823516a9079e3438abf184608d45a741df83de1a1c1c28c470252048c2b58179030207240a781df097e13d4342831d02461b14343868903622e8c8d880a9015e079c01d8ddd1ba643941e841df8d0a04b4344937b0252048c2b58181063a0d3c0e484bf02f2053c0f786c51bca00ec0ef81b0862f13745f341df8d0e1a248d880af09ba0f7c1e88316825b072425f8129024615ac0bc8181029e07bc36286870d0a1a24096831d09ea0d3c0d88ba3188e077c2b791b1015202bc0f384dd062e0dec1e843178d0e38cc73b8e1f1bba0a8c12481bb1cb6086483982691c91079e03586870cca1b0433484e103ce38cc70f8ddd1ce241dc151824901da395c1b68e5b04320ff415790f71c920c5c73d41e7869e1a1c34483d1079200d41f7824903ce0d6c2d0456f8d0e0e161238e3e83bf2e8c36281b10d0a060418e86870d8215bc1b685cb03be0e122e5c66b053e0cba2b7c6850ade0c722d0c32b05490e161c2942d174d15be1ad822d06560a9404e41e79ba6386c0f38e30893f197c182431784d2001a0e4c129024615ac0bc806b030207bc33286850d1219a42b785a1062e072424f831d09ea31cc0a484e10a9a172c19b92fd068631d22e5c689159a1a1c63682370d0a31cc33286c106da177436f8c7520a620ec405923318e1127e3448bc4839307bc09481230ad606040bc856f0b420c5c03586670cca19ac34286890cd20c7427a85cb18260524270854d0bd6127c60a869f0c460cbc11094070392304224fc6c106da1a243438c0d157619942bd86df10d6127c2ee45eb8d121a14609833725fa0d0c60a45cb8252048c2b58179030207bc2b785a1062e172c334866509c215343428689162e1a1c6bb823702920bdc27a831d00d604fc2f58337133a0d0c6c245eb8cd2199427086850d122c5c333866b0d820db42ee832f0442501c3cb8d7d04aa394a2eec687090621ac1238e390b1e386a2e5c2f70252048c2b581790d0a060418e81ef027e1a44354883b10721e1c3c88315066e52cc4df81f18b961a1c34481f11551172e34386891e310c5e035813f0d0e199c33286c10d0a1a2433489711ade35a4605814909c20c7463582f70d22483c18b8315049e25f419b940706da120c4358bbf172116862b78129024615ac0bc806b027e06040f786870d821a1434483d50b42052418e84f50b9635bc6b48c0b18d61a4417b85dd07d6483c18a83371fe117766b5897d0b5617ac18b87111031172e713858b1d15168609481230ad613740bc456f8252048c2b581790d821b142d0858109ba15ac094814f03de389c6f28e7f007603b41fe8b7700e915ae094814f03de389c736816d1c223a1448381b70e8e1d7c16542e38d0e0144124821b048e26a47d682a68423199433484e683e308dc5c9412983de07c40af8e2703e207bc09484f709fa05840af8123042217742b582e2893f08d45a542e38d0e1a246b48b0f046e302a108c1f103de04a427b84ff09fa05840af81230d0a1a246ec832505c6084467c84190d12302c3438d69161e08dc1f38ad71ad50b8e34281f102c23764192836503de04a427b84fd02be048c3438689042235a45878c0b046e19ea094c16102be055409186850d1215bc4548c130252172c171849e8cf7374c123805f049200d410d927907a1127e362849f03610b8e1a786890d0a304c3438d77162e08dc2ee8dd91ba60d741b28ddb05c6066483b8dcf23523752171cdd705661a1c3448685182635dc58b82371ba6091c1448dcb01d2027c17187288bbb433471f45cb8d0a0c947078e1d16d637622b7c1230ad71a1460d821183fe084424fd0bb1ba107c60f7849f0d0a048c2ee868914f612fc25a8a2d03e2) (q (ReplayFast.packedGroup 6 0x8441338e290bc638d424080e105bf052456e84e484cf0bb4173803104ba0844177801d07fe121c1338685063a398c2f18e4484cf00c412e86c10c82053c012802b0cca19a424080e1029213940ed83fd03aa435c7078e451cbe385c105826702810846173803104ba1b0417682ef003a0ffc243864101061a1c9ab80250056199433482110902105407082df029213941fe90d71c5a39842e2851084230bbc00e848701061a1c34484172156084400e807f209246c2288c6870d0a1a245988b4904ce3932243c2ed08a505c60b88de302523732229c685063a3762226c76126550ffe81e840687fb0094015866b0d8219a47dd81d903aa04820f7d067091504b617783ef025a07bc1fe8e851ce639f41ff802d1bc10ff6226802303de04b41f786c50d0e1b0434482ef05ce190473983c907fa114c22e444d825a3a120f7c1ef0812102c74441ef825a07bc6f044078d0a0c946ec44038d0a0c7473643c5806a008490d41ef87de0bbc041804f00a60f142018e0903de39d2201c3ef025a0bbc041804f078a101c74043c59c1604a4744412d825a100c2008e88825b0fbc1e289a9025a0ff473c84111bb90ff602c8976825b04b41fb84111bbd0f16360864107de1b14343866b0d120bbc1fe83c9078a117415492f908fa113484a44538cd601bc24080e1089b2b742c343fd9cf2103473a43c58d8a1a1c34483c900be11741be83ce875f1c0c006834180260f5a171c2e31e2e3cc41328ec085c70b8c13682671d410b8e78482731d51074e19a81d3065d0a2e3c288b684ff2f245b0823b190509d62bf848701c1085e5dc821704ea0ff2135cab515462b9210bcbb904e209cc1338ea6834b0404016c0530105008e016801b018a034401186a5034a09fc145828905e6085c452825d048a0c7413542178516085c144801b005a0b8a145c1a504fe0a2c1a0802f003624b4989861c8683024c04b949101a2033ca969241066e0d3416b931311e2438c48c428b803600b4122834084ff41c42b78216834b008c3038217114e069430288930bba225421385b3051609fc35e867d1096205430c94a10c46149445842178046085c3069245110e0a2c0d28023042e182c13f860d0d7a1134a1b888e86bb15148cd427f8a0a026404980950a5e14b41d7827f0ef604e41ae81f9035109fe1e2827e842f0a2c2299071042d114e01188a1003600b412486a501a2031412d831d172e487c1794217a40202720d2c099012a114c10b856b034a048c01188e50a2208b4185878d0fc2162c90b927f1336181c44d458b92d6048c1c593c10532263a288c0230a22487c4a7456b842e04e414541a5842e0a2c0918023013202540fc81a5027242b4472898f240625ac2999224842f496c10b44538a7e42b210bc023042e114c4ca85dd1272184444d445388a6008a10bc28b201209fc10b88e50516008c33e81f9240615ac90f822d2acd15ae011920304fe539c17e89a48a232654229c60d1135113601188ed0c1a22321e2d23512e10ebe298852d126648d44a0428b8516445218bc54123390a2e06780c5062e0a2c103435d86ba257c296895886bb14c429a898e8683008c443860d0c0e232497988ca862f548c01183170682184430588a08683008c4a1860d11250c5ea91801b062e031481e82f8862f48dc01142e3848a4bca13fc3c512d614c44ab426f90ca4a3a011c02b0d5e09bc01189a3244e14fc229421781261de2011c26f075e033c06295290d5e008c282826f075e26f406980cf012a4454a96835d0686279c2bf8efa80471abc1d7826f0d7a14144de80d3019e008c04c8093005e006c04b809511fe2c84a97952b222a1a0c49082f5066e0d0c1af835d13ce15fc2a88833133a3d047ae8ee11e76217c8e7828d0a220d043ab82170c2e1dcc13f42958776444a137d0090d5e0ebc1378989052a0c5c226826f01a600bc2b586af04de17741f389cd05c627622b5c9b307d911364f189bd0a660264017802b003600b44b490cb0c4615ac95b89d9242a16cc4d18495084e17ac30c881f10461f743e4844d0a66026404985891dca112c261444d8a6611347bb838b0b1612fc2108f051d8e3bba2b5c969137a15ac90a89a28ad714cc1cb856a862f0ebc35789bd131214cc14a85cb242a268c24a85250d5e09bc01792151346278c4ec85b3003600b401592b70a9a188c2f589690bba0c5a2f5c427201a144a2eec09901260edc22d45cba6260a52292c6e90c810a5635783af013202542e582950a9a497a14ac6af13c609bc1d785cb090e14f414a448781a6033c04c80950a490a564de89e70d7226242998681090e0f9c14a89d8890f25a44c489bd005e006c4a883cb090d172e4f189bd13ce262434089a30aa212542e58fa112d1172e04c809324a50ebe1d792310ac21686017801b0c3915ae1f3895088bf19fc74343af81a61bd424e870884df0ebc137427584da09d41398f0684df09bc918828ba0e20272137c26f0ad6008c06780d3018a03445c38097012a0cd422f828a8ad7008c06780d3018a03445c388ad05e60c7445a43658e4a1ed44ae426f84de15ac016905b06c915ae2d0856b0adf006c04b802d012a0cd412286750ba915ae14583af8dde0ebc7fc428b8126025c49089d9115a23fc34b825505ee54b419b82a9062608b4555426faa5a15bc137924101a2) (ReplayFast.packedGroup 6 0x157a231c03f080a0612229c22120520aa2203c3f903090ebe029903c801f0ad4821400d88ce06dc0ac83f5001a003c1d7400d82b20fd40db800c87ff11ec2c343fd887e10e429e852287e71f540ba43dba08205d211fc1bb047d0f3e3e7876c878b12242208fa9070b14142ae431181da058c03a427d857609f2006c00d07ad0afe1f890f084f703c4398426d8206429a12bc4670f9e1ed41f9423f88d23eaa108c06902020382105c1b905661ef20d9c08f0572410a0c6c1cd26810616078807682eb03dc247417188ea0f6a0b7c4150059051628e8fd282831ba43cf8646825b13dc27e8d6882533c0c74c815b1de1027e2bb809e8223162401d846904cd027e29f818c80e71ba45dd40718a961162003c2ed000e01c403984071ba205c40038dd900e701cc038868505da027c19281751c0604a4711409f9cd20844039c071013e1a2417790d716a205bc70e4071800e027c342868905de0bb418e845300d201c40278b5102ce020c0a78e0f07de12040db8e6701ea163c16587630faa1db4013848f092239ac731846308ca11040a08e650aee3ea2038c2ed0d0a0c747038129090101561f28628804f119c2c783f5091d001e00382ed0259001e013820b004e027c34482ed000e01541ff81291cd1001e00381b3029e38740768007004e0a7c72a820d007a0b5c14480730e2a1c5c3b7874f0eca08fc0388123033a385c13d81b520e60d4c3ce8787060e04440c2407180e20602013c2ed004e37c4096c6850639009e09683fd028a03c40968007007a1a141768289029e0c940138310836709cc7364145825a0afa013ce6d04e6214c5ce4007825a0e140788257028a0a741e28687242e001c17382ed079e0c440a78487004e37d4437871f0faa122c231846908ce37f476291e4804f0f3c360864104ae0514343805f049208646f783850d8a1a2414e83c507a2117401382ed0622053c0789217000e0bbc173847d1bfe429c0a091e704da379c0d9871d1be5121e34386890882121c02f83d0890f11040a780f11bea110c4378df90e2a121c288c47d0871121e3d88e0108f211ac8788df6886f03949024385825a0e121e7c2ed013e05141e783fd851221221e7c6850d12053c19291d107fe0584734438584ae0afe15f8dfa86231a141928df0857f0bb414486851092053c1928e66828b095c17682891bda04b40a2425d8d0a508212bc00704170a7c33581990669072622183fd0c2a1f343df842c800f0b9c176800701da039470d90631bd5001e096820b013e1a1c34482e705da0a240038e391ce63884831829d00be095c6fd83c525c24812003c20b013e0bb4144800704ba072470f82bf1be9072614e83c50d0e1a1434482ed0512017c1e88441062237ac0e4920486231a1c02f82490432009c14e809f05da095c3438689078a0f4422086c5051206b44248def06221f3c38c807904da37fa188c76d091637f423181d5028109766f6814586222122003c20b0d0e1a241518e3300b2001c1be8bd8800f082c1518e3300b20a7c715808f05da386c18880610d8a1a1c344866905ce38dc232838500ea001401d8e05033a02d470985270e9205141e881b51c62465c1bd80070eb21cdc0c382bb0a1e39047bd8e3c800f38d43dd87d5210a1db42ed8e3d04ba3dec003438588ca1c7c3ea934d1c75082e17382ed05120e2c01f820b070a0a8c71c8405062201d438c871f0f9e0f3c1fe8e36879f0bb415183111c721f543b68e3d08f60f3c952843a879f14741e78e1286231a1418843cf836a01d438d8761059638ea1c2c28905da0b9c105803f0716027c3628461070a37ec6f68405053a095c1e280750e3e1f543b68dfd079e120c1fe8df9086e14740d643fd88862b3a1e7ce0108d6112424584431bf10e1604f82ed051204b401f8685057e38e488e87250e3201d4188c14f28410afe42482578d12053c0ae91d107fd082e01f86851c36388483184051bd64474392871900ea07260a783251c39001e71f8e411c6a38a415f826d000d05163438689003e42920a0c68705de424c84a80932431027e34282ed0392027c0998324820f2bbc2778af2813f07240a2809f01da039470e81a31be1027e012802b020e424c0e48115028a1a1c9ab8e2d007a1b1433582ef05da0a2404f81ad053e0cd204fc033003a04cc23186870d12068c1038df10b02027c733872b0faa123c1f78405079e3982083c1450d0e4d5c716803d0392044c7078025005600c4173828901ba041c0ab8e1d23ce068c72f8df104b6039404f8e450e4a0994188876904ad041e06e81c90226383c08a8e17037a1a1c9ab8e2d028a01840838033003a009401580310d8a19a4173814103b6479c73585231c2e023436286870d1206b414f80b51caa0f4421b820d1cc23994382850f070905067078e5f04b63914132820b02810726176868507fa0c940e48e6887fb0ff433586690d8a236a1fec1470cd2009401590930cca1b0417783fd21321902240c68526f907260a28071004a00ac332866905da04a41ff8897028e072484943ff8d0a0c94703426781e24402108c1291c0d0516177801d090e020c17683ff004a00ac33386650d820b9c32082110c6a038493586c10c82051433286690be2139a108c2ed08060b9c018825d0d820bb4177801d07fe19043439357004a00ac332866b0cd2)))) (q (q (ReplayFast.packedGroup 6 0x2bec59a86011675089633a86710cee17e411294fe860f215c183865b0cc24f8a3aac6871a764f5233dc755068a19ea4acc445106d250e0278082928302549d144879b2a15446d442d380a208641698486926719fc3408d7691c71194222848920ce028a169c2d30432105c4718645126647c249cc679095f12c425780369267014412485b916d90b4e49982d326b924ce10c9355082a014412485d1267d24b6235848e8407015c124410584060412492c15b1f792466258812092233ed430d48ff812e4daa47cc08d204d23d67c18f8b282d121e2438082903b20745648235046e2d5a478cf690bce3cc2476d5110b6923a67e490c691cb023c157904291c32b4456c84ef1599236e37692be914f229c0cd927691a719c433a85f4919f3e842138b5a919319fc8e448b78cfa3dca43fc87f17e2184456148b58d1e181c35448b1863a05ea43fc60710fd229e45385d2915322a43068611194922a66538ae4914f459c12185d88cb3066c32c489b91361d7a452c6a506392286037841f1249226e3a390c6857b13dc5af42b9857a0ae478e489981b24b5a44bc0d925a52256a968ff48b2306d42c84737807e1cda006c0f50019009e07a8026839714ec0e540ef81de2e12449c46b17bd151e01885468453170c114426984d247b2447c46d25c506162088184857f119c15f424d8b020932446c0e516e91e0e0b38782910f00e45ce487b82aa263243cc54510f121be23d8ae08f8b405c3e240b1813202c242fc52f27fd153e35e854e90af1a04a3e4547803a24421e9c54707a5214eab088d2872f14bc1cb48518dd20e8a40cc52f24111e5e29f91628e93182c9af46e1a6224cb22f8c05b2025164607381e884e70a344284185807a09cc0c245398a3a3efa28bc15920d1130e09d81350b7d11662a182fd876e1162125c535073613bc43d42118cfa13bc24a884d056e1fcc3a4851280e3084403886af18724c4c6e142118a72309c61d88530aa2307429f8539184e215c61d88530aa2407460e40718d5e30e429c8c2705fa30442778211066e01c4125881885fb084419b86af187214e4613824b17c240249518a2a8423084461d86a10dd21abc61c867d0a72309c80f86e1186615d43479541183a14b482c42118d921abc61c807104962f845e793f90f8501c60388c2d0d5e30e4a3a8539184e08446088071185a145c3578c3905fa0e2c1cd886f18050bf629988868423092c5f08539184e079465740718f2e1fb43ed851704962f8429c8c2703ca28ac0ee86af10be402460884c31866223442287a30b221ba4350821117e617c460e8495267248ac1c583930246300c8d88b5300e215343708337261a2b12038c513084601c2108c5910d42275437485170a72309c1258be103ca28ac8048c1110be1e5c3ed88f511f2223c17e857d0aea307499c864920ea0e2c108842085fb1a844ea86e9201213940a482fd212619222c8c517098630cc44688391f1214e4613824b17c230ec42b8bcf27f21aac2c8488f892619cc8d544c38a72309c1258be103ca28ac8048c1110be1e5c3ed85170d5e4c4c93f86a310ae02141c583e70986124c27047978a2e1abc61c883b111a30cc98987968a2f092c5f08539184e079451586af0a2e30e2446c6af18721a3c7ff4887a7a21ab22c8d17b1839092e29c85911332092a2c8c539184e1abc2c88c38910317fc8a6437f85da41ec1bf486fa54a092a432c07d0152041242bc54d10a7215c51586af1872214c29c8c270a2f13bc28b485f8a72309c299851690a7217c5f088531875217e42b8a2b18761bdc35b885f1871215e42b86f7187614e461386f3187213f442fd49f119d215e3578be10a72309c61d8c3909fa214e9fc8c9c8b2313bc27e85908a2b125491585150246513a424c6a307ce50ca411c53727cd207e33e939c90334a845f047e58dea540a3cbd175187514e629c83028e271a2466c45a38dea150c2d145398dea19043cb86230a5614e4aa092f5187219f42a6856d18761c4c97447978dea23d447c89848c2b1bdc30a46cd837606e436647858cfe1a0467d426184c219223bdc4e7022617f20abceff1de6055c75447798d221dce33e905886d70d0c1b58cd28917119c24545c9808a0e845b780a0893f08ec4058787093e17223b7c683276d1da6299868327d10d867f783608ecb20a418e475989da4c920a1c46702851d5e0db81e885331d5c0d6819305323dea3abc53f0a8a3dea3aac34500e61e7a22dc3b70bb10dae376836b06d20b2436f443f88c214f421f845a817714043f287e70f621d7c1eb80bf017607a23a4c44310ad1cde204872992b640fc188471d82be0b2c81790d88e0b11bc8e9470380b6417232bc7d70cae171a362c39b1fad1ace8508913065d1a7e3778fe88d2f2bf43068d208cf71a8478d465589de4532319c6831efd0936319824d202118ce126868d27a6363a126d4990c660932314c45d06fa10fa126c68f1b121a3c2b6899713361a2c126461d813211ec8f1415382a6187477381611d2d18760ad81551d29185e5338a6b09de29c230ac2ed06d104a65be81288be3558404245eb852642dc18245cb8cda463a2c5cfc1288115de09991b08adf3f54324456baa9e52346b744558d7a1a0422a41c788d2071c3de455f88ae493a007c0f3001d124607a910a890f032c12d44758b1a) (ReplayFast.packedGroup 6 0x14cc29a8d3294ef2a142778a7494d70eac41a44af895e14a2533c0231457194432449e78c0e36424d5c9ab13ce557c4e88fe293cf1a943a48fe3135f13bc4d78b48930b26144e8c5ff0c1a557c2778b12935726ac4b98748939b336c3038ae4939307fc30749af8c0e2c4247fc8ff135d1d263a48b26937b27e43038a8e930b17fc306955f11fe261458f49b18a6e35a24d7cb370c0e36e24d5c5ff0c1a557c29a8b0491ff17fc3068b3c8e93181c6d2409f8952027a276c74909da1d2447f8af4934f266404e45f38c6a0fac2f949a58a6614dc58046d78dea1b5a210c3bd134a108226ac3bd0842013c26a49a5809e1342432c78b01c21944432499b8d821922101c2a504060a9a34bc6970c22266a4cec007142d266e3058b36932f1adc32243a58c1a184452e8cf319f60e945f74995956e18345f741078d4a263c4e4860d020d263e308860b09e62c424c6c6f500461f924c4c4f709e628723f2c7e504c2150a4c2c68d0a5a15447f143a58a6e0e92269c5f109a50f9631a83e50bed25f65fb860b186125e6681860b1af125de54a860b14c924660c8891892e714d42998d3092e31ae481048918d721aec6de44ab895622424b5cc1716fd093e0c6824e92bf05445d445438dea150c2d34953a01229724a6c0b50a9606b24a0c55125bd24e64bc8d10926f1be40ff836c926b06c44d48180922314dc40f46d1989613dc518406f80de4bf2127c695100e1b4c3c9885d0a9a0c4c18a86d1049e04fc31189109263305c62841a18dd22f340d049038dd22f3247fc6071a3520264048815244523b668f945d1a2115ee2bd80e091bb2374476844508863b62476cf4b08963b6a46ecedd1eb2111c7a648b9a96648ec11681231171233e2a484a110ce133409d908f0ef522e68d893c7230d229e0eb84ea8cf7277c5b4451385e20842126c3432a5a1bb489e821190a219ea0d0d2c1034233ec680851317d10686960824d042202ac0d04019803223fa452c0191281228600c8938895f0064257436b80320daa3aac0190ea917c600c85f0913300644534897803223b232cc0190cb1130e00c84c284c30064130461d803218722dfc0190b7d224600c8c2486c300641b0467b803219ea444c019134d050600c814083cf00640f34881803226aa43cc01922cd09d600c827490eb00649ea44a78032129a435c0192a71216600c886a868b00641a2479f80321e7a164c019059108f600c823c8e1b006438641a78032069a3c5c0190f15215e00c89ae8af300642bc4835803222221e9c01907a502c600c80b090470064a884817803254ba408c01923251f6e00c92768f93006494247598032425237ec01923c91b9e00c91c68d6f00648f346518032424a314c0192269184e00c91588bf7006443c4567803243da2b0c0191fdd038600c80e0806f006401b451580323e1a0d0c1a10f0a06bc0c68d170a6633d442687c92ac2343424a88cf1a4d068637380ab09de06842b08c4e8423084405581af056e55846864211849a0844055c0190d420c3442886e91f4655842a5866b16420e4407080ab0c52406a108c78503421454ab0818d0ace1f5c41e8f83178231241088c4c8acf53cc32845159a2233cc5f795611a0e08460c693d7272208442a685148ac30634a6086fc8a2b26cc629424da582093224dc8170bd1093612685450935093635b854524aa14542b38561049a298c52a947b14bd093630986b7049a2fd4686812b092a17ea28ac5670a2a10a22fdc785031a06bc9f1424d89ee1d64297861317d6093428a812b0bf608ec5bd45678032159a3acc4f7031a0e945f8868f11011ade68f85450eb21adc1d28bee8eb314bc0938d068ca30adc68246138a5e14dc67745678ace184a2e3c5370736092c32886531022171a383c82327251bf69898d128dcf4e6468846b78936297228ac6e91f4602d443e8007290244ba289c1df15dd13b630685ff15ed124e277938487ff1adc52e418d8d761ae40c68d28867720d426542058cee132a0d7cd010676347a0c6d5610d7a1aec68540d98aea1392063c01926e245e414184ae80db1af47cf406b86be0632034c019016a461c17382ef0a9646c40d7894107fe21f200cc0190eb21b9a014c2f702464c12012c6f90e0d006642b944d005201b40a7806b00d2009400c8321018d01b6387806c80df15348a1402980da00a437c84ed2a3900a643a820510ae3b0c4818029126a14cc5b28ec300da01bc0358f8301b2144c42c84eb092612a449b855716ce254a289c06d005214cc0fb8f8310761fb43ed86911d8615347f188970dfa24dc24a93390a2a144c2a584431261081644c88750a8201b437c82050b4d21d642b887490b301bc03593088d97189491e465b800e4c920a9c46707ad01b6761885700da1abc4a641298d7a216206ac0b900e901b6452885700d9031e09e815280db01ac034806d02fe04a443a406d9d86240c32d80d5018e01ac03481dd00da21d4103815302461b2c46e923b0f0e1e741aa88270672254a365c06b00d221d4966815280db3b0c48181dd00d601a40be81230d6a5134348865b00da01a446e82f7260a4f34365889090af01bc034841e8daf15042ce465b80d22282307c541232d07ee0fd86d68c13017445c4601865a19e21b5c3432a5a0daa2fcc5f90c0236dc3078d228c0318243018d1e8bf3)) (q (ReplayFast.packedGroup 6 0x1b0c0e681e7035901ee00f86a503fa266418e862700b60b5c00382e700f60374428834d0cde0e9447f9325134a182c3038fff108a1e8c09b833928f22acc3068bca826f04dc7a2407b803e016c01181fd0ca201cc00f81fd00b6001c99286070c16008c328818b05ae2664313866f11fe1c240eb8fff0d8621143d1807b06660cdc09bc3570b1a327203dc2d7053e532c0d6405b83fa42d432486450c161ba409b8202803f07f4083801f0336016c82d841a80b7041c0fe819b0c8a18dc127405580b606a200fc1fd00aa041c00f8635004605243284055803e18dc31a81fd020e052401180e101520aac83d807b00be0f2200fc1fd020e1914173805503fa19043618645020e008c328822111a617dc1f0802303a6062c14f801f0d6e06b2110c645004607f432882e70442096c11181d283af181c33788ff1356154404f898513ce075a101d0a11226554c10141d7930a2c720a4c3e70292075a127c25b083501561f2825b0b82015209bc99910a219bc47f8fff10723e2441d87ed0c4e42d432486450d86188c23e88f5026e4494261401f8046007c4698330803f088482d801f10d5062656e85b482970c04256814b0311075e0eb82258cd608920ebc6a315ba074c141851509d6075c4ef833082930f9c2d3867702922b7427441fd83fa093c04e4507a7de34c42988d5e849f008c2fd4073869601ca114ca3909ee31aa0fec94f03fa008c04e86f50dae098430741fd83fa08a447f4239892a48b2114c69703fa027437a85450a0e189c11486310b3a26f42a684f7026e2e4c11c8b10845308a428c824e8d3325cc4d88d448d2f0d7404e46318bfe183458984f713f5189e4e685ff0c1a2b9a308cc8509de31ba096c12d14ed182e4e886a5135e181eaaf87488c0b152480485f58d460f9c250877b10cd084e1098c0b0a6e2ff22f9c5f318be14dc63545f38a6a14cc62d43eb813e12a436a93da83fb02742a2835d232e07f41f581068b53322c2778c748b4f1a8c1f390a28a333e0c42287a311ea53b42d444d380b600da261c4c30c1a324463c8c8325d24f64287881889872b6c45992e888371a8c93643eb87ce14621e4c3e708350e9635c86bb284e224209bd57518d9041e09b81070d4a15241d242cf904e021209bc3c9020e0b3c43f813719f90b3e08382ce874b0a1c2764137820e1a941d282870a5614fc1f58abd0c0e0634083813715f22bc42d9849515a90fae0c68c531a2613bc9eb424d85da09321e4c6a50792151414383a48793041c67e81070d4a0e9434380850dd22a347d1853f0c0a184454a8b39160a0e5c58f43a5820e13b2167c5450dea45442764287951a021209bcacb0c0e314a083c1070d124c9409b81070a920b3c34483a50d8e2654143822d07921a8c80488ce874b1524011819b09a60fec41a4287850e0e9487e43c9804601a426183c8874b40241d243c9a30e02d431f84530c350e9635288ed0c1a2bcc27e89ee850f31443068286826f041c389813686c321ac15382e7069904de09b83a52626176c305861106c222a4593869709f20f221d2c999059f02743898107820e04de35293130109041e9898107026e25e44be8977059e09c464842cf8c163164138c69105ee04ac27b9248826f041c1d28136820f1a5c09b835d020d04de09b85db059e26644549175107621143c387a306c20ce41e4861117de52cc1388352879345d441c8f89251e23d423b8339108a1e8c3c8883b0f0e2b0444f94b310064484a258353036e1a621b0cad30c223142167c6b90c16183455b8acb15de2be48ba85ad10722b547c4849515e245ec2a68999251e22a2127c68d0d7231b468485330a5e320c2b48c78826f1a5c127813707160f241f5868d0d720b3c1b091750c1a20ec5f78c5116fe1e1ca2043eb931a041a167c6110c16263c58882b70b6e2c72127c697066e1a3435c824f059e0d843068cfb17de314427b812b05ee18c2167c6110c16263c1438ac116220bdc926424f8d1a1ae433e82cf131e041c4c683610c1a33ec5f78c5119e60bdc29b824e86c32adc1438af515de2a9457c8a11286d0b3e167917510761e1c1b0860d17de3144a208b7e86c32adc1438af529a22a92167c68d0d721844305828716222ccc56082f7249248449eb88df193a0714299852f0c4e1b8209bc2470d2e04dc1678361074b263c083898d074a2aac4f743618d4a0c8c1b042cf859e13ec08342cf8d4a0c8437b836905e2021c2fa41378d2e0b3c09b86a5063a0fac083854503f224d21f5c6a5063a0d8644a88a8859f0b3c011832f066208841b0863507d617da167c0230d4619d42f98361059d0a1e565860b15a504de3528137050e22a418e8895020e1bd4198819f032e169a44acf151e9e3d1c2e28339168a2b4a2facf151d7e47dc7a742878d46008c37b832f0662415417482870b8217cc1b0c18b03ee0d8209bc0230cd608941f4813710450b3e199889504420b3c2fa41b18a6e14c45c7405780ae016c0d845fba02215b42fd491982662462555c4f709fe2bba269c01d078e2aac1fd86870046174c339866d09a529f60ed857e8fb71f6c43c85d2934b269453e85330a6a181c57f49a59586269429b86071a8d2b0e6b58607161d2ad622485869557008c2ec85d5078e21e21d8c3b10ba520462ec83b110212a56308860516512a3e21394aa94fb) (q (ReplayFast.packedGroup 6 0x13dc00b801f005232fc6b6849d0a8a360c19c87c303ba465a014c0170d22007c2508549099e00a403840178bf2007c00b804b024a055451d8a3509e628c40c4849d1482207c2978537146e28cc46685630f4206642d241558096005c2fc8125146a062400f849d098a2902092c01700961aec2fc801f024a3df451984a10a92219c14a84cd1432048c51883b3116e13e42988a3909c628da092c0170096007c51d84a10a92219c26681551431012e2fc84fd09ee13fc00b801f009604940c486d10362007c24e8c7520a620f433e881f03e231bc35193fb03ae316c0948c6883e3414c41c8f8910761cd431294a112f6211c2118509223e51c20d8c01718da2f140ef8acc824b007c2fc801709fe13f42a4812503620a544138f7d1892316440f85310ad231320d8c295189d04962fc85490d12005c27f84fd264a04920aac123071607c2092cc83189e17d488985951909012e61f8c4118861274302918d0cde0e2c1dd91df1889005e00b809d2a4617e400b8125013a1a4400f86a91076202c35d804b0ef212ec29792890ad229fa025c5f90096049400f8a7501662882092c0170d4a02742a2812502aa4a6c0424155803e195400b804b0d22027409286bb0ee61514348801f0d5220e43c8883b0f0e17e427b8569253605541db84591f5e3f4c85d841882ab06c42b8923b02aa200a092c5f90d22005c02584f7003e027435d8773024a10a400f85c7177e06c65fc85310ad23022092ca09085215a40d88b828097049432b86910bf2007c352867d0a92012c354883b107a1e1c16783170776129409188c72476288c0948a1e824b195c00b85f90852007c34886a910761e1c41e867d024a289c536923b0252048c4518a7e824b1a44354883d0cfa02cc8ef8a1f071604a44638a2281671a44354883b0f0e48ec0bc88390f220bdc0328230802f1a442fc801f049e1aa441c8f89002e02cc0928545057a288494d8989145e4a3ca0b854d0c4618944248a28857b007c2fc824f002e02cc34886a910761e1c91d82f7296620e43c8806504620af4343932502490af635d8a75097a1de2118c0470d5220ec39a86bb0cfa16b48a291df046220c4086837721a64362092c125025b28842778a24824b1a4435488450f4620ec3c386bb0d4a48ec45c86170ef212f429a8a728167007c2a4871300971a44354883b1016012c51284f90942287426683bb07164a24513404b8d221aa441d87871501005e00b86870bf2093c348801f0d5220f441d878710721e4442287a30cae4c9427e84f70cfa302c91d88b902aa0af440181291ae255846ae4017803e17e412786570d4a0c7c00b84f70d221aa441c8f8910761cd40258c0d0ad212742d691df1f2e302460a838b045a4a3c1ab854d17f202cc99284271cc9012e34886a9108a1e8c41c879110761e1c35d923b1172055440187790ad212742b8401789fa13dc348801f0d5221143d1883b0f0e1aec33e812d181625bc4b685ad23be3e5c17b923b11721de402582311062049415e8531002d195e2fc8691003e1aa441d87870cae1a242a4892b09fa13fc14a8a8117d9195e00f85f90a9245ac27e86910d5220ec3c3880b0942219c2668123071648ec9448c22849f195450d82f70d221aec2fc801f0cfa195c522824f09de29242b4849d148e294c24a9053117e20ec52688310b5a041c52546578caa1a442fc801f0d1215244958549149213e45218295231a526c52546558bf213f427b86910caa195c5eb8cb919c2548c65d46578caa17e427e84ff0d12152432b9325052a328a32bc689264a1a445ed8ce119a119562fc84f715be17e427e8689264a2b8a31acb3328822ec2318c54b287e0a1a313cfbf0b0d181e09d813510f117ee089867a8bf31a9400f83231ec517de952885710f9171e2b48506846b2a8c1358235168d138e04f911f0ac64324271427f8a6609fa2e0c01f1b16364c28a8d3e8af715f42bd459d978a31b45df8b5c8b2708b41c583568a8f14d43bc45198b660ee2063d261018d145627785c689db13b42fc44eb81ee24b2139c0e504e50f2623483c8875303d41d441eb81ea07aa0a1c0ed0285135601985468987068469043b18b760ec2248c67d126511d6299915c88a31aec8aa43eb8cfe195a0e4c46503910f9e35c8a6887cb14cc32a420b81e6082a1f0c1bb09210f260dd847487731a0ca7743a988ce2d020f5c1bb03d50e960b0873a871f14dc4cf4361aa5a21aa1abc74b08a22402127c24f09ee13cc521424f948a13fc64f41d7a23e11e40eb4229870201741e8422398da14cc6414221974e14cc5c94203a36a35a20fec53f2592251c0ee80af0b26153406341e78a8217d20ebc56307d5062e3c79440831308a427784fd146906065e484ef178904de29d8294820f0f9c0cd85b9071e106a03dc181022605fa00fc01f1206041c00f81fd13321524011911310ce13541d5883510460a0c0e98335033a0d8202dc3bb0bb1007e08381fd003e04dc95283b9075250fc43e8999004601ec02d800725c904de00f810703fa4a941dc83a910fa2664011931300f7208c2c385390311007e0fe81070046266403d889903360074019801f01be0374428834d0e19007e08381fd004601ec44c8687003e00cc00e9325031e0c0440b8335132204dc374839114cd04de4cc80230c7a1c242da842b0c8a) (ReplayFast.packedGroup 6 0x3e5c34885a8871b36cc28a8d8282f301bc27d88c1093622446d584931af101be0bc80d700de1bdc829883b0d721314387838d1f19035e06b849b18622b24603860d09f630ac28a870f182911665958b070a2a2c5206bc01f02f2116482988410dee0bb4038904f01ad116600f849b17fe126c22c84a51845116624d8bff1392126c4888c0c80df07fc4df833700dd084e091838b11dd05e600f870f02f1062e58c8b2f0a2a2c2a0bcc4fb093605e426686b920a6138c41d84ff093e2ae455f8515157505e627d849b042605e428484cf031635346338459180d062e1cd851524c630ac645818b102514265d78b8d0a2a2e6a109c49b09f6084c40f44ff954e2a7c55485371f19138e5818911162105e66188c9102f22ed2267cbbf182913365588b37177e2b221b4c36d24420da2262c1930f2e4af42a6866b22fe4bf225ec88b0ed9084e34c81df042512ee71f8e5104ca3792082c07d020912ae07588e2895319cc30384d0894b14d440f449b929e266400b44998a92175c303893e88b313bc22c44978b0e497a23ac5750aad116634890152881106625686a10d4e5152203c6a310e905e6119817887fb1acc328864486b70b0c1ad832e87f32ab42998aa887d71b0c54843e99d8e107a1dacd511b2a109c6dd4399901248ca14dc01f191a31c4643851518c5085630185ad042a126a036c49500d906be14d81ae872b19fc85f4393873612621bbc03d080d0d761da8a06833f2b740cf85b4865b188c94141d3865e074c1a6431f81be516a167c021006a0264450843a857b1ae424b429b853635dc1c983991aa10a6e1ca83991a6d0a56294950507f909fe14d900b0c3109ee338867703b6229a112c3e90449092e41684ab006d080e0bd92b883cf079c10141fd83fa3aa20adcf2d02b63bca122c27b0e62039476e4223844617842f18f5684473c9c2ef8f3284073d4c9768ebe83fb3c9c1fc8f2a83f3039c81b41ed81da07b20f3d2ef1d7a0fd475d41819612109c59141079eae3ccc2f18f68816714fc8a8404b8dea1f92014c4a300520df42934017820e005c804804b0166321c63884ef052902ce08381f903ce012c00b801f016607f480482230302167413f878083fb02cc0f3804b002e007c80482230b3a16b413f8b0c8167079c059804b002e007c35281fd2012088c0c081df11c107f680486ad10761cd440582230b5a2c342c9928883f30b3c059c04b002e02cc0f3c6bb04060a54025801f0ee6207c34785a926261842059d0090be5012e0f395230166012c00b807103ce0bdc00f8691260a048c354883b0f0e20f40fc92c90c6a007c33e8bbf08522e240948ba083cf02cc04e40d989521a8406c41258cba1322059c04b0d22007c0f386a9107621143c387a3016622e403840b3802e0d740fe80170096079c348801f0d5220ec3c3812510721e4403880b305ee05e44da822d25e636b459581a70e1636ca059c1fd002e012c0f38691003e1aa441d8787024a20e47c486a5016640244c081a7048a360ca2b8d6283fb012c1258d49002e402469a84ef0d22007c354883b0f0e04940fe424b802e40240258691003e1aa441d880b107a092c6d38d6d073614dc1f5424b8a6a005c8048691003e092c27787732aba55842d8424b8a6a005c0258691003e1aa441d8787024a210c40282bd0496271c18f947900e10af68048691003e1aa441d8787024a01c44c0869127ae0af4ab0955c83fb01c46a4853312ca353c348801f0d52210c402854f03fa170218fc1fd20c90af600f86a910862014a3c881f28c207f46d941e7802e0d7402586a5003e005c8048cbf19aa02ce27788ba80971a9405981550095075e2c384a90a4102c64d48ea88097005c05982bd0166079c00f80170d221aa442287a310761e1c45c831f03ae40240588c0d1846012c60c431f8d5220ec39a880b062f16b48ef8593246502c625484cb0162214a167c6a502a9079e0f380b3002e0af60eb809c83cf1a940f380b302ab152c0aa828683cf02cc00b801f0d2240240eb81e70d5220ec15e8cd1198e32ec025c49500950af640594192511079e9228691013e4a9c3289187045a1aa441d880b0f0e48cca598bdc829716cc31285e8816702cc083c35d002d02ce04e801720120a5435d8691029e007c354883b10721e1c059814b057a13cc0f38cf117fa041c91d8d47096a146215ec691003e1aa441e86a50cfa34bc09482451ab9052e00f8017029e0a5480480b30d221aa441d878709f213bc15e8bf912ae33b491d81231132069c180814b031e16d215ec6bb0a8d02ce34886a910761e1c35d82bd0ef2084c059923b097a35a215ec6bb0ef2084c059897283cf1aec0f34295803e1a9445d41a790a201cc350830d049e090c12086870ca21e2c07081a7015216ec48d81a9065a0a9a127d21f0ca2420c070424589aa14fc903823191320a1a101d009002d07c610191b50a5e361a0f3c5370ef1075e0fc8542836303c403a4189969614cc5a74155a186116c2de939f0c620912025c0b508e900a6251890d1185005e2fc8017005228f427f84f709fa31546388c870a82270c0f382950716324c9488c8c8053005c2fc801f0d22012c52786a9107221147c487a3005229e42778a8902aa2a6c939928f03ba15342d24155803e15b488383370f8607742d24125a8da01c2025c5f909fa))))) (q (q (q (ReplayFast.packedGroup 6 0x14840948115003a0f042ec91510e1a0d8c0c54115876214840d391b1022a25320d3c3b10486066c2a5868712921c32094c1f70a51012e11586c3009602746e081a71b8a1ae46d789d90252354c262824f1afa1a0442587eb056e36dc143889909aa56046cd42b79b8204a46a9824f1afa0e3c27f8c34849f37040948d53009613140d38dc50d7236bc4ec83091b6e19fc267884b10ba1fac127938f04ee37046a9824f034e371415b8d9b0a464d6c19b854d0f890ade0258daf0b2650948c4424f8846109c63d8d9a8253012c04e8dc1034e371435c8daf13b2055405a8db7025235f4127852d1b36072e0c984a307a6072c19a8283094d093e05a835d0b5a055427683568253012c04e81551b6e19fc0d38c350252012c6e286b91b5e14cc35f878f100e1e7467188b9192908ae0258dc1034e37145e68d7d04560274003899a8457012c6d786811f464af46a992131b35069e0258daf13b21ba461a8bcd1afa08ac6db8687295a4af46a98d9b0d7a370404e83970ed2348c54b88990266069a115c2b70722012c6d786e9179a35f42998c350d0627646e0809d0d761da44178a97101e0c143328007045605040668865049e348c1169394860b012c6e08daf0dd22f346be8533186a1a0c35d87d70fba20bc3e38fa3257a354c9a78d9b18c24ce424a85891f410ade0258daf0dd22f346be8533186a1a0c3358fa31aa64d3c6e092bd0d76366c1e384951f420adc21387c716b5012e61a812919c6012c1828dc506723252182d24b0097012c6cd85970a8a04a4671858323222edc6db823b060a1aec6e043058d0640c435f81dd0f1e4d94964404b8b2e04a467186830d7a012ca918db720621afc3eb81dd0f1e20342c1841d060a197c2e6860f269d165e0258d530a6215a46cd4595913202122c9cd530aa230d43418dc11f42194c4a045238a7e04a46e28ce306761dc40c984230cee19d464a8333186a148c19c869504ee15346e09007263a217411687350baa44ec6db43078d020c1a2c1c65b216904a64cc81288af70a0415343098a9212a4143412586124e343c685cd0fc20492094cc3508522edc64a857b1b6e4c3c04e8d530d0615a40948d9a8af702742a286f922a115de35c94288aeb00ec133451f8a3a283214cc56701260a62258c2471c7e10f6557843d16c62f945aa447d8b2e2a7221ecb3516c62eca112c02f044a092a1f5c6bf27c21dca189c579032607ea179c69506261e54419429585ee0ce482b421f803e207a06fc67f0d062fba014d405087a501401485110c8900a6343858501be00a410f85752686501404c86d50482284c21c42418486090401b40df8baa4a74a0294a90b7a00a428f821f0aea4d0c04285d9077e1df2014c029280a19cc22483eb052900a6014863f016500a6a0285d30132190421c86c30dee037c066847b0052148c4e784b10cb20bca10fc6f50c824a7423e88550ba5047e33c821f023e222203cc0ed00f115d68ab8575121115c6033809108da410a2b6c113070217c2135cd1103ca329211ac23504d62f741198b708ac7366c63f82551645155e00f868d0ee5154e95a86408a9f31cc2998c8886af19fc46489b7105e0e2c116881b06ad151e0c992bd09fb19ac19a43438a620d0a1e3c68129e90ece25083b3078e1d5227bc6832615122e24584fd09ee2c3a277c01f0d51122e4f984ef13ed11ce2328443109d0fc61f8848a86831d0c3d8847306824bfa2a1c03f00ea2d640768f008a83227450a453b85065382254c3bb0952174a294c3b10aee1482197c62905550b468fc82d1065d14860cd80370486204224ccd010a6e33d21e0c3c109311456341884d0fc21dbc278855325b5142626185511a0d080624a820089ff08dc59d44e39686180c6e244cf8cfe1c82266c4cd161e14bc58d44cd8a5a2e2a210c9f1073627ca1bfc37f13d208dc501429b88420a6a264c5490276182426844c59b5e14d46a944a7a2d220d2252cc290a66304a24fccc10a66335a249cd5b0736361222ccdb50a6a356a1bfc23b13d508d62e1823486bf0a0caa943478dd228aa18ac0db01ba18f214dca6b094d094e02b8016831702d42a591b1031606b2128c18f06690936a8a91a51815015e00f8056831704543ec405780ae152c0c5824d04a20d8c1af9279230e3e8c195821b0e0644aa128c24d03ee062c35283210c29093602b818b016a152c0d682ed137e0cac93c418b83160272096c12d09ee13f4605418b83fe150c02b4065806a4f2202bc5c300ae093424940578e1e1bdc352849f05da01bc1b4822d066e015c032818b068d01962e1868d20a6211c97e883b107211dc40587870f2248cc22c807105360bdc890944320963e5c2e78065062a094c1288049021216bc31788250e8e1c0443d897f0e0e258a02bc6a5093e0bb437b836900de170c922854503fe015c1bf80a92742159c8a1449f8b86124e123806e871b0e6c264436b8af6155a1a3cc2b182a1454603404ba46a012a014c53b0051078e29781e286871aec547423f81ea08fa0e4c3750391080629b86c480df01bc37686a504020bb4838869d06d20d1c3cf93a0840302742c1806e82f3150441040d7868654b437686a110a20844039836b0ac20c84100836c80df007c38784fb00de035c0bc818b831608dc1c68d4d1a7235642778f94871b08dc1c685ad161a) (ReplayFast.packedGroup 6 0xd7612b8ea91e5a00e41c883110e2e1c8c167ca0b1e55095e07c8ed51e560b3c792844b04ae3c9c79680ff1dfe163c056839101c6282c393872b0ec21f5424480bf0596056416cc4dd1de50b3e12b8f27020202b4722837b082a242c26b85ef0c89095e07c8ed51e5a02b479582571e4a0b3c220844515d23ca2167cf2b08ce03fc77f8f2d07220ea43e787cd0f6a1c8c86d829181f23b54136c0e30141095e07f8eff01f23b54795844b04ae0ea211fcf2b01c60fc43e787b5057d05d678f8f0902ea41b447941a78e3209b20c5c4451e52112c5748f24830b3bdc0b8cb791e5102b679580cd0192032c7978469015a163477f80ff0c52040c7548ed51e3e05c41c88f2b01c6472c1364171815a05c479380c9019603347958f2f0b1a3bfc3148ed50882111423c8f2882e3032406580cd1e563cbc2c68eff0c523b540b88f29030a032406580cd1e56163477f86291daa040c78f81170192032c0668f2b0b1a3bfc3148ed501fe3aa4234839101c607bc41b41719e56163477f81031e3e032406580cd0c523b5407f8ea9072205c41b2895882e3032c08bc28905220a3478491471e3902b67958f2f08d20e4408b8f27015a3b540b88eff01fe040c7548f1f007204647948445038e12ac16c90d0823303fc754803902063c7c08c8f2b08d20e440718185091243443e687f50e4620dc144828d0455061679580cd0882112c42a8f2482e3022c0338f2b072208fc08c8f2b08d20e440b88ea902023c7c1578f1d01861f3c3e687b50e4606144ae8f28830b3cac07180cb030a23cc7849147051202920c2c441089614441be8f2482e306ec79584690722038c06681710f9e1fe42448441088a112c7948f25070a4ac20b8c03907221c640c241199e66046478f81031dfe019c1c88f2b03161db43e787cb02e21fdc31683c882e30e443da817083173bfc0458f2b072208fa08cc08b00ce3cac234839101c6032415a84eb047e1f3c3e58eff0e321ef447c80ff038a3bdc7548ef3111a046c0a7814c815b045c7938f2f015a3cbc794837901f63bfc0dd80fd1e3e019c79584690722038c08c8f1d267a239208ccf2901fa03e479580cb023205d4150914682eb3aa43fa83771e1104661bc8f2b08d20e4496e40ad81fa3c7c79584690722038c05687150e3e1ec43ea8119091213ac1b884410a223cca056cf2b08d20e4407180ad091d04661c88f2b08d20f5a056c0fb1dfe019c795846907221f3c3e587b5015a4d4c1f040ad81fa3c7c07c8ea91e56033472282b3056a3c8c79980ad08724a741b882cf107e1b642ed86b2815b03f478f82af1e3a0ad479980f91d5202b479541179e563cbc23481a7022e3ca41c181191daa03e407e8ea91e3e0ad415780c31e663c743e785110e3202b6056845722923c943fa846282333cbc795846902321cac3ea80c282333cbc0d381171e520e0c06281751d52040407f8f1f1dfe0ad41578f331e3a14442208fd311e64c8c29e8f091dd6046410d84d282eb045c7948f2b08d2062c78f810302e9062e1c18391056a030c79987cf0a221c64220888705b220da0bac1171e5202f479584690722038c0ba87150e3e1fdc3ea83c482eb3bfc01c83910309045e7958469072205d43e787cd0e321c8c08b8f1f01fa040c0808ed51dfe3aa401c818586223cb208bc3911e56391415982b5055e3c8c7998f1d030a3b5422288f31e12086c5058f2500be09b475480ff022e062c77f4117819a03141bd8415006e0fb47e785ed022d09b61348886830b3c7479580f91d523cc40c28f0905423f620bac3911e56038c24484451daa03f40ba8f1e834f3cac797846900ee3b5407c80fb01863aa477f8f2b0722038c11080610f9e1f2c38c83e1000601d2061c3911e56038c24740779e563cbc234839101c6022c03b8ef300c6071406140779e563cbc234839101c6033406580c506ba3bfc07f826d1d523c7c01c81a707b601da0d3c1a71d51071e754803900c23c7c0458f2b08d20e4407184450956122414687cb1e3a23e40e38ef706563c8a1aecf2f0376022c79584690722038c1cb80c38f7a030c3e5850509121104222835c872f07741c880611d520e5c03e8f2d0b4a21dc0af87831dd50e5e2d2893a87233cac7968363881a3cc21aecfa91e510d667958f2706af0fdc798430588163cc215bc4131e61093e26e8f26849b10dc4798289051a3c24115d1491e3908860b18f2c83e30cac78e41a784d23c7a0c5d3231dd5057677f8ea902ae05748648eea83131f2c9a6401d803a04a6144809c803b09340c4856b0316069c094801d045607c20c4c1930a56069c094818b129a07ec0c4822105ca0a0493c42218c3a21f20c4c52b1f3104a61268129031614ac1fc818903be3f94110424d831614ac4eb41a7831614ac8d08aed00ae126c34c418b8316521400b8aec8317521404e818b034e093c29982b70ad6127c63984a5032625841268d80856f521412981a6849f521404e81a704a6153c24f856b034e062c0c98961094a36c4126c94d024643540ee923b045a1e1c8c3879d27f908ae12681df0999069e08a80171aee14cc6d4418b803e15ac576849f0046153c0c98961129a048c0ee84a524761e1c3ce835506b20cdc16b87710676461c33b866b0ce20c0421985f082532e642998bac822b152c8d08154803b41c42a5819b0762)) (q (ReplayFast.packedGroup 6 0x431c779407782721ad487a918d07763cc47968f2b000601dc20f82f9015a11e479484451daa068c77f858f150a2a1c2ff8a8a80ef01dc8c640ad94da29c42ff8a6e814b2234043c1a31da901164368ef280073cac022814f217601140018eff010e068c7754087817a3aa203bc001075d01ae0118f30808b011479280031dfe053c00083af1d523cb40ad8161023d013e07581ef014101160a78001008a0fbc20280871d51011676a80031dfe053c7228045009e01aca96404f80063bfc051844b01d607bc5054045808a3aa478f8ed5034e112c39287cf106e23cc4498289051a3c241158f32808b3b5403b8051009e3c247758f310b8a112c02280a50f560e9c25f8f2c814b1c945054077829e01da051c46b08d23ccc1648f2e8007053c00082211d52000c779815110b63baa03bc0012079010e22585c88007088475480011e5a057c03f8eea8003000476a80fd1e3e000c79780a31dfe3cac2c684690722010c1f987628087000476a80f900063cbc0518eff03763cac2c680e3019207a40a7815c8003000c79780a31dfe06ec795858d08d20e44071808b00ee12243e687cb0fa21c8c3b081eb03d202840a78001008600e41f08f091d523f5478f82db014901de795844b1e4a01dc79580cd088211149588f288147000c79780cd0192032c31481031daa3c7c0568eeb01821d4c05180bf1dee070484e40a381821c9406480cb019a18a476a80ff1d5200e403b8f2b01c644744ac80a31e4a3ca422092b0818302b477580c9019603343148ed501fe3aa41c88719111a02f60b08f2c815b03fc08180031e5e065c77b81c1051602b406480cb019a18a476a808b01fe3aa401c81031e3e3cac0018f2f08d20e4412282b3055e041479140778a0a3cac0018f2f00ee01e62c48f2c80ef030477f810301fe01e476a80031e5e047405e8077038e3c9c08c8f28823b038c795839100063cbc234855d0ff61f4424740c19e56000c7978469015a038c064858d03760304779855d0ffe1d8c0f481591e59030e2258733141501e679580031e5e11a405680e3019203ec77f858d00f2030608e81bb029a15740a787ff0ec607a203ccf2b00063cbc07d8eff0b1a03e40718ef302ae1d5c3af871900f102fe05686750ce219dc722828d02c5000e79580031e4a02fc0608ea916b21c5438d87b10e861d8415f8f2709ba3cb47798171218e3c8c77b8bd303863bac06181971dfd030e2c79096818302fc0018f251e56038c07c80ff01823b5477f8f2709ba3cb4779858f059e1c9c3b08756817f02fc07f8eff01823c9c26e8f2d02b23bca060c0031e4a03e476a80451e56112c15f87b30e460a4205fc14f015a02fc08e90fe817f000c7928f2b1d5202fc79380cd0192032c0ab86291daa112c11f40bf89ba056a001cf2b0006030405f84671e4e13747968ef302ea3aa40ad80c282eb0dec05680c500a6208a061c0ad0cea19c433b839101c6033406480cb018a391475480c31dfe18a437e8ed51e3e0a2c01c892505c2043c1468ef702c7180478e40c39d523cac2c780c300f33aa41c8888d00f23b5407e828a8007000c7964105864e3c72001c1051d52000c0b1815b02c23bfc08fc76b1dd5041605686710cee0314029810509ce0dec411410581f23b5402980ad0ce219dc1c88f2b018a047426e85fd1e4e059c775804117aa3ca41be88228007000c0568f2b1d52041477f81751de6137479380090ec20b2c0da811e82eb3cac0828eff02e21d343ea934c82e305c40564105815a0e4406680c9019618a476a888d0e2a1d0c0828ef302e3431c08fc3291ded0416056811d03ea43fa001c0ad0cea19c433b83911e56033406580c51c8a3c8c0018ed5020a3bfc07f86fd1d523c7c1598f2d02e206fc0e18ef71de613747938189111a1c543d8815312ba0dc4794851f023e11040ba418982c2065c77541719d5200e478f808b0722038c1348730820b3c8c0ee81711d5204041b38f2d02e23aa40808f1f06a20acc0dc80031daa0e4479580c90b1e04140a7815f02b23bac8648ef2820b022c0fc89291246041443941718372000c76a83911e5600e4796858f022f0c44061c71b0ec2425a001c3911e56038c07c80fd01f63aa478f8eff06a206e479680c3000605c2061c58f02c6423418840ad9e5602b408b8ed501863c940c48e4508d6119c2328f331e4e3ca426b84db08ae4a7a0c4c1171daa3cb412b8ea901f63bfc0b18f2b0b1e099c0618f25022e3b5407d8eff04ae3aa40568f2b018a3914002803b007a3bac78481891e4e050c77984df09b215b20c4c1171daa03ec77f80fd04ae3aa479680ad0722038c26e8ef3051606dc492417180c2082c0c440c39e5a095c75481171daa03ec77f81631e56163c07e8f1f015a0e442a1871b0e3e1d843ea84eb1e66030c05f81ed069e0d4479186db0855045e12b8ea91e5a02b4795826d1e4a045c0ad8373049d045e0c580c5019a02b406581711dfe1bf478f82571d520e4408b426d8316031406680ad019605c477f86fd1e3e095c754839104da045e08b843684db062c06280cd015a032c0b88eff0dfa095c7548f2d1e5639140ad81611dd6044c26f84dd09b20e042f881751e4d062e0568f2b0882062a0b8c2571d5200e479680ad07223cac2c7831102c61c5c38d87230ec2164477b835d1e4a09b4220844502e1) (q (ReplayFast.packedGroup 6 0x23ec0ed86e724e1013e06d8f2b1d5203c40308001009e3c8c0e1861f01461d640d98f1c809f0b544cb4013800a002476a806b009a02e40278f2508ae1054009404f80d6013c77b80531e5e07040028eeb0216002476a8f2d0006436439c874310f63bcc795871d010502e60298f2f1e5a3c9c0028eeb009e3bdc08580091daa000c05e80cb1e4901ae02980391e5d014e0048ed500a602d40354083a1723bfa035c0051dd63cb40048ed500a6115c79284bf00923cac2008441009e3bdc085800321b21d043d783a70b86091c00280091daa014c22b8f251dd6013c77b810b08823cac0018f2d21b2012420084bf0e821ebc1d38f090b8a3cc2029c0531e4a11ec0028eeb009e3bdc0858f2d0006436439c874f00d63bfc21d84d50a0a061c05c81bd074a3bcc8588ea880d700147758f2d009e3bdc085800321b21cf405f40538012032c76a404f80123b540278f2f03323bfc28e847b25663c947958f2d00a6110429c8401000a3bac25f804906e20e0c1d08f270f561f3c1d4405380123b547968f2b009e3cbc0cc8eff0b1e147423d92b31e4a10040028eeb097e000c50692a906e202ec793404f9e56002476a8f2d000616240cc8eff037603d40f487630faa013c792806b0ed9013e07a8589000606ec0f487630faa10043b64043800205ba01ccea91e5a3cac0028eeb00060442009c37d26523ea2004cf2b01d60014775804100063cb40048f25080212fc50580430e4a004c8e140099e5a3cac0028eeb00820024794844508ca0d8c027400981820dec7968f2b000a3bac020800300d60024797858908d2013c13384411d523ea4029841526510026060806b1e5a3cac002800100123bfc2c780391d52014c20a808100ff13740bd4009818201ac1bd8001010602640028eeb0082000c446800908823ea428f850500fe3bda060cf2d1e5603ac0028eeb00823c9c1fa8467009e11042228f2906fa038c77f84491e563c9c2338f2d07ea000c0008f2f0b12099c2478ea90f960d040608ef281c7119c0028eeb00820fd402784451e52110407580030b1e009c3e8876103d216440dd8ef70a3e3cba065c005263e000402c845706fa0f4404c91f50196157c36a824110f21752065c45715d1030e0cc8ed480d70fbc000802d00d501fe0028eeb02161c5438b874f0e46061c00081c1037e3cbc791847b0f921adc03f40c182d20eba05fc0051dd61d4c85e40bd9316241486c40ad888211141e580591da9029600181d9039e3bcc3ab8efe810f2d648208472807f00fc18840059c8a4c94002408382de3aa201cc0e50006223401c871b089a3cba03fcf1d04e63c7a035cf2b1d52103c796400d836e1d5c056875a801322340729102800b00347958f2d014a3c9402e80090b1e3bfc05e806b1de63cb400280831e5600242c783e91dfd00160418f2b014a3c940048f2d0b1e3bfc00283ef000611ac233848501463ccc7938f1f082a3cc475480ef0e2e1c8c1268086801302947928f2b0106003400480bf1de601fc23384651e4e3ca420a80991e62028c14586b5003e2cb205fc05d017b044c061407f80120014793807f037a02fa002c0051e5e073c0528f251e56020c0018001082a11fc7988ea9004603c407082ad018101fe7968f2b01060fbc0018fcb015a1c5403f81b11d5101fe7638009814a3c947968f2b01060fbc00180011dfe002420a807f1e4e3bcc23381b7015a1f2c01340ad8f621d0c1eb80131f9900267548f2b1dfe001479780a51e4a3cb404183ef000600e476a819d1dee06d4165875f0e8e0024056403981ea000c01c888d0e2e1c6c3918761014247542c884410309002675480051e5e3cb47958003033a3bdc0da82cb0ec213740048f26800b3cb4795808300020014779807f1d52032c05e8efe819700340028ef302260294792805d0187059409e40bd87de12f44ad40059e563cb404183ef0006071405e8ea901861d0c0658fcd1dfe001439440bd827e15340528f25017a020a061c3ef0185032e00180ca818703c42348589212102f620a84e8814b3cb4795808307de00040528f2f017a3bfc0618ef300fe1cdc75440c381ea11a42c480c31dee043c28b40c3833a030c76a40bd817e02947978f2d1e5602f477984690b12000c0e090c701c61d3479387ff0aba14142878fd31e5102f6000807f017a3aa2052c0fd1dfe3b1c0008083071603f477f80ff1de63cac0018ea9014a2d62065c743019503f61c58083000203f477980ff80fe074207ec1b71e563cb400182cb0eba1c8c5058ed5033a226c77b40e391d20afa05ec0030346441476a4083801a1ad4796937b0246003435a8f2d1c8e020a052c1970e2a439c77b4083803a0e740bb407785963caa006c0031e563cb403b8083001a04e452d400d9e5602f47548f2d00ee003477980830006163c77f81971dee431c7e3871b014902f603b80011285020e0008401081e3c94754805d010500367968f2b06c63cb4795800d1e4e01dc259800309ba3cbc2c48a5b0a0205943f383cf1dfd00367968f2b001a02f42c7876b1dfd00362508f2d1e560fd41ea80771de613a4273854d0d42038c7548f9b1dfe163c0068bed1a32313c19e82f705e5038e001800902863f1c77f80cba18e02fa060c86d017f065c77b40bd9e5a3cac1fa80770966000c52d850102ce1fa40048ea8815b) (ReplayFast.packedGroup 6 0x14019841b00a21abc85d903d219a03344e9843f08720dbc85d80170096003446e8b0904aa3192002c6af000a051c1904005882e0f8c7d884ad00561abc00284e5001215f418e832113a61bb442c807d068a0db2004c41707c63ec4169841b0d5e1c2437b832302e622c2002c0310cda2db2001c5d90baa0efc1d780c510f1000600180011e5d000e00680388003002c77f800500123cac0098f29088a3b54001800d1d5203c40cc8ef71e62008c2328001039e11fc07084dd055a0112002c003001a3aa400883ef000a3bac01d8f2b01e201d438f87d500262b3c7944011801a3aa40088f25060a004479280131e52020c001800500223bac7928f2d097e00340098f29002a3cbc1ba8ea90076002c77f83a10f4e1ebc3d2871f0e0a22340618ef6802b0044792800d1d5200240028eeb0006137426b817d1e5a134425f840914ad00467958f31000a3bac0068ea9007600240098f2900061194078841100ea1c7c3ea80111de6137424780791e5d0046001800d1d523cc420880051dd600ec07880750e2a1d0c38c802300120dec0058eff00024cb486381c51dee3cbc23f890b009e2292006c00900863cb479580131e52001477580031e4a01241ba8401088612fc1d087ad0fd23cc400f850280130d640058eff00123b54795800d002a03c4008401580263ca4793895d0f761c7c0058eff00123b5400680051dd6000c47b8011a1723aa2006c00d000a3bac779810900263ca4793837908da019c0058eff012200543a287bf0e46223c21680111e5e143c77b81991daa010405080e9014e1bfc78f8289041209e41618f1c80233bcc00680150e8a1c8c008802700323bda013c00b1dfe0014775809503320b2476a8f1f008203a40504019800641ba008cf2700263ca41bc846d1de6003400c83dd002a1d143df842d0b66223c4ae83ef00220014775810900ce02440008e431c8e3ccc2f2909f1e12011c37f820f004e143477b402780ce004c7948091000a3bac0848379008e1bfc0028eeb008e40b4391800b1dfe000c0cc812f1daa08bc053401580263ca47938ef3001a00644ae83ef06f211b400880051dd6042403380910006000497f90c717a63cbc77b8f23213e3c240238015085a1f04380820d03e1005600080950ace004c00a4019800a3bac08480131e520de4236800300021ecc3db87bf1f8e10b497f90c717a63cbc77b8f23012a159c00ac32b24e100467798f2700263ca40028eeb00063aa401d81fd12ba1edc3dd8fc70e3e0354996400d9de63cac22080051dd604240098f291e4e0de4033800b1dfe02440018001088a110c76a8f2523ea066477b81bd001a03dc78f829f05463cb478e8f091f96083486f400d837a001477581091e4e002c77f80131e5200343a287470ea215c40c382ad0a1e3cbc0e7862909063ccc15a82bb1e3e0a7c78e400d837a001477580032659002e001800b03763cac07a858d03d21d7c00a800b1e56163407a80091daa004479280010032110402c80b7001a024c0ee80131e520014775837b015a0f3425985490356009c779895f007602c2013c11b104620d4120853a8033002c795858d01ea004c794846f0376000c246888b03d100567958f2706ae004c79483790f6a054c7954011801a002476a800b1e5616340098f290006021c058400d80163cac2c680f500263ca423780051dd60fbc0068f2500920dd422184890f9e1eac49e8f2c801b004479383ef00163cac2c681bb000a3bac20a8f2d001a3aa2008c3ef00163cac0dd80131e52000c1bc8f2d02a61edc3b082ca801b00ec08b400b80263ca400584651e55002e7968f2f03ba002c15b8ea91e5600240358ed48017002c79980271e4606e47968f2f00263ca404880051dd600040068ea9007603b418880150e360ae43b08019014a163c795400d800a3bac797800b1e6600040138f23009a014c01f82b90032075477b810b03b23bcc0dc8f2d03ba000c79580090b1e1c7476a800d1e4a004479340539e5e019c793806305b100fe0138f231e5a06e40098f2901221ef43ad800300ed002e00580091da90056030801480173cb479781dd00160adc754806b1e55002e0138f23058206e479680131e5202440028eeb00163aa4030803b01da005681583108017002c79280271e460b047968f2f03ba00140088f2700ce3cac0dc80131e52024400190388023105426e82028017009c79182c103723cb40098f29012200147758003097e00fc75480110016005476a805300fe020e2218f2a80ff004c7948375000a3bac024800307421eb439f8130802b111c00a401180263ca40488f2d004e3c8c0dc82c1007e3aa40028eeb0022014c76a80e7088e2fec397405387de26a2008cf2d004e3c8c008804d81ea3caa008c0131e5202440dc82c1007e3aa41ba80051dd612fc024800320861cbc238873d0f561d9c3ad83a10882111c76a804d086a0a2484d90d91e3e00448f5827d1e3900fe030840901da40ac01f40279e5a001477580031e56163c01385751d51009e7968f2b00023cbc0048ed50126159c79981dd00d603d42c780531e4e004c79483791e620f643da87cf004d014e00080930ace3ccc0ed80131e5211fc02980e10dce0ab41638f1d1e3e13ac3e981c90ffa3c94317837b082a43ba035cf2d000a0fbc1fa92b900fe3c9a029c0130002)))) (q (q (ReplayFast.packedGroup 6 0x49141de83ab09420bec02d81351206208c14180ad03a606740294027915a009c49040b1863a012c46e8b09004e3192056c03710462f1a053c6c30e0502961af809c80fb14fc03e917b0ae60c4a051c537046e0e6c092409f85ce18ec321409985ee4c7419c92cb04c60bca01dc1930075018e34386e92579018653080610c4652a404c406181321bbc34286c70a56027c0d08a6500c2290c012867f031a201c42e94171461018604f806305da009404c8061146208540514063813e00940d08a6500c202645028a3100c6028e34d8a5e8143160404e409f81321a6c04f8a6501321bbc52f80b3022a29649148a55174a0d0a04fc099013e28144cc948e813f0a2425c80998032298c04c809f031a06842ab8a64813f298c00f818d010a4c4c52f868f0ee50266295828714c600940ef806180da532403089f30a6e27c40368685003a1bc47d14061813e028403089ff0916151494d821f1401018604c806113f2028421089f300320c1c03089f9013e4b0450086b90cfe212c05089f3003212d434d89fb0b560ee44f640a180c227e4a64825313fd027e35789ff013201844fc890f14021ba45e6842125224c4c4fd4099a83e01b64ff806104a627e2030d5230d5e01b4030953114010186364806d10d20182036c9ff02aa27c4245801d0d0e026450086e9262627ec3478fff10761cd495e89f50a4a188c03689fc8133243c4ff402b80562ad2043c5370719020e297910e80ff16e4343819b00820894203407d813e45ec2b981930062220203cc6af00df2bec00b8afb00fe00943438079156e01bc116818d00fa2bf400f8fd10a5619f41f5407d8d9201f403fc05715f501e655b8afb022a007c0d08afd20a620ec39a880b00f2009203ec085004901e63468bbf154a0c5c57c402580fa01e43c2818d1f822fbc628802512d501f603c8cfb0a6e14bc03f8cf280f3130c3448079194a3144992808704de09ac4a940798e2600945bf8bef1a1e33cc06f818d1a2214d435f878f126100960418ca500f2347c4eb8d1d0a561a145f786f70df62f3497a80991a0e33ec68887ef0fda125403e87dd10020094263831914b901e60418ca50dee130c68e801f20a620ec3f68bcd19f6026433580a10a9a01e48a18d10814320e47c484c3202e078c19b87711a0d026637b8bcd19f645bc29592bd2906021c683823919e5021e99280791a21020e1a78083002e347a041d41f19e61bbc2618c510672347437d8bcd25ea341c67d8d11084e1aac82893d880ff00fc683402589860bb41b792bd004a077449c8d0680fb13c41ff40798a9a45ec2844077853a192203ac6e3191101b62d9922e80cf02744cc806680d7007481840678d5e005c61440638c064d643cc814a80c312a4042405b89420a6a02cc3a314cd014e173857a80a30ec4290404f846e2c8a026c23713fd00ae01f8626803300643578a2f005628b40428253144d00ae3578a2d0cfa094c5139523009a04b47be8917026e287c514802b144501363578a2d04a6289c0268a21094243d41fd85cb026e287c00f8a23135a01c42138f78809b1abc5168253144e548c512868d0d720f9400f8a2c809315e400b40419372175201fc0410dea00fc04e4043844623c2020c03f0082010a023cb4515662a8411d8ad2808b207459b8bb5046630c2004c37f0011010e0c984fd052d010629e8041007e010c363866b22e20a142c38add0785010e28e8586808314f43638669099500fe01f80b5264d00fe0eb84310a3a026429e8115016a25340e78651230e1c0c83d403b840a0cd201cc2a7065606b2018c281067e0cca015c34300e100a63118398803300649bf402784aa000200cc019002e28b4a47801990e2144a00ac8510ca1004e05782a68023004437788290023004c0088d688027126c6b7401184a635ba006c62308a1002e341858a8013283c513823313f1001600285d50b7a19d4979800304be0b8c10b800905da0d6a004c003000a17542de92f304be0b8c357831c800b116c24d86af1612016c58b85370d0217641df85d5115a21e459f92f3009600140048b42800b17641df85d50d5e116c24d88ad10f2016c58b8b3f0cda19cc24e8004801318943498b090686408c15e8b23066e1534014819524bd00165968b090a6e1a0435d8ac70a2a27fc0a380d909ca2c8c0c0854d00d9000e00285d90baa10541df8eb72092000c43c81470226046c88d4003800a17642ea84151d6e126c35780970056024c01182a90006235c0b68b4c800b1abc16980510836002400280d101a6177431e921d242a41c40118099063a005c7af89a313c6109c4b44005800a014434388790cb20a5a004c00500a2002443c86590fb600d410d86450c82040437b91cd06c10026028921d20e2002420a800a80134f4c00486408017174c33a8b208013034c06880cf0132025436186e9215e13a43d4952c800b00144cc89d2800b1a1c00284150ba210641db8051001240f47ea856f0192033485a86c3085600a400585fb09d1002e2bf8191215d00263438005082a174420c82d308361abc0a384e913b619c40a3801700960c74169800d0bce041c24183150e121bd448c9046800b12b402880050012051c2e986750cda3adc7da816b001604cc0bd400b895a00cc01580311d8e073c13081210d86166c374814505fa08f42bf400985a6) (ReplayFast.packedGroup 6 0x9c00d8003000a19dc33886750602174c020805111320ecc86e85fc800b066c3438999004e001400d807f05a22b7400183fd08fe120ca5483250086005c0254003804e0014001802d0d0e26640cd801b005e19d42dc82d0805f175403f93548037025c00d802f01a202a2001c9990b421abc0e7952300ca15fc23f80850006107a016c005004e00b400189a9011a00e492082a708fe01fc8508644807300e401386af1332000c4d4808d0556005c18e909f0096239c021402d805a1abc002802713320c74145807b02fe0b9c0ec834d2a5a1652016c999004e1abc002854d063a05fc00b8ad9027e2b1c5758663168500160cd8005238a097ca96807e800b009c01692f3000a17542dd93b10aa61bbc042402d804e02b4920802d01b6016c01980b080b749041218999004e09040c78896805b009c4cc8017015a490403f8243045a161c0cd9523016e01dc15086c30dde0c7400080750172090402d85630a5a00b42e88461011d00b64cc801700960c7400080a3075a174c016800305163b4c56c402d863a000400b804b124e179c021806311ce00b414540b98066165205bd241004e26640e98301016322644a291a1010902b6121819b13321a1c173829d03a619dc33886750ba602a41bd84e08153074c33a867110ea0d84067834c80c72b645638aeb0e5a2d0a02dc195095d009e0318999002e548c0398851004e14947bd952d068d009e37489990eca1ac4428807300b6066c12d89b30096009c1a340a397a20954563409f807e00ac2c392ab0d4221ba032c53f022a0192044d417251e11dc19c82f70f461e3c388835306aa52cc7ef80f30376022204ac6af002e3302048c9d50dd203843cf8643058e1b7a047c017016102367d681a50bb100c627c8010801f00c4007408980624bea043c0312661020e018877e81030e6c11b80a30cbe19842e6864d010d01b619b836880b71ba404f404d809a1abc6d1404d809a126c6cb404d964a1abc61081df1b45012600f843c80731a8c1584019809a00644cc8a5080330064341804915061af4026805b00da2a2c01c852d0d7e1e8c3c788b9147d01b602680490dea01b453880b510fa10bc2c3406d9532016c5498049150614c4213949f08bd016e02d811514e1016e0248a832a462a2c2968a990d7a00643418885084e213442587f3061229ec24a808308fa4c4c0258519147d01360248429098229c454c8a1515061af400c809d2a462a4c2a085ad10be13dc1ca817914f50126024956115390126024894f007e0124364888509aa1652024c049142a00fc00c88850a7e064c26a80391f3224ac389856509fa260c140861280932a4c01f86b9003208ec024830b02462a4c00c823b14e22a641c788a314f5012601f8a7100321a0c3c786bf009214d453d87131515012634090ec807329c45498a99009200e453d4049952619fc54c8a8b14e214d435d86bf0f1e16b401b85410616084c1ca4039809a0e3a018c0490062016c02b89150d2200e42774049807200c4024801f25e60222024c039006201240368049007200c4a9188b5089e16e404089c11f0a255421282590c6e4d72024c03900b600c40468049115d0236018808b8d4a035a040c0310d1a0202044c6a90d1e113a040c4ef006101b698988b5089d012600f90528073016c11380390dee00c4044808d0122022c047803f0a7e064c8b78de90f2e19ac70c8e1508f61dc49b6804905421a7201cc83b0fda00c404680910e1e015c01c899280b7005c018c6af00da00c43ba88152a46016a018c6af010223540368031125e022ca9189cb24ea22aa040c06d011a022c04a8193010237a499240818d5e00c404a89e10102206c430806d024e279449780af018e1534947891e812b1abc4d080950fe2206c4f080818d5e01b48a28080812b1abc0468091227200dc4c3406d8d5e26ec044812911aa01b400e85350a5a259c4d080b5039501b63578089011a024404789e1271e272c08a864b134214fc032c4d5046100e689c897480631bcc0368065006215140ff86f905da00e405491ad05324992036c8d513c223f4018806d0103548c4e5406d8116023c8a2859f26cd019647e803103fe26fc018893705ae07fc37c808d0122022c04788d5115608cc14985eb0eea198417a87eb0ee226841a4851a80630224046809100621bcc4d08081110601b44c391390fde3fcc03288fd123e07dc46d88ab2882235417582e506d50196048808d0062019437989a100da261c89c87f310c627940408883123e1aac19b81f7137e0272036c6f300da00c403286f311fa1a0c4d0852d0d7a02340488f9d2311020603280310de6268447e80810e1e261a040c12b09e2460a036c90313c9019637989ba806314fc23a808d012202740c9803103f645bc7cc866b1c322b7423d827480c300dc00e405b939645144f04037a63e12848c5805b0a92402401b84c900ca04d409194c912060a1c3878713248a0c8c00b8061015a0dec0f3406180c232a46958d1718ae0a545fa40659f36020407c81ac806f4c7c0ce813b20121524481805b0e1e00dc17782e708a61f8c18d869f050e1c4c00b831b02460194171829d1ee901960368aeb16862cb4563829515b100de98f819d055604ec09a8095016600dc5e686ef00b61524143806480b71c3c02d40b3a0f20aaa02dd18d0776)) (q (ReplayFast.packedGroup 6 0x344cc8337005e006c1168017000601ec0148007123a0074002802303060ca400f801305ae00c40198f7f00dd00ce24a839280632474008804f0091008e0068019066a008c057805480530c04128402380060bfc124401f801a000c92285bf007e08644cc81d305aa186a00dc02f003225341948056801b0064195894d001a0a7c16b80170d760cac00c83371332000c00381ad035214ac2a4853f0246001400d801f00ea0804032401f8c6600d403780810129006e0068003000e0bbc00b809704ee0cdc00d80230096021c349801e80470064006829f065606a400181ad0a920c9c4cc833704ee005c003853f0a16025c177801b0046010c002830f063a067c022814900f9008e34586a3003f012c365808680370d2c3508090801b005c00180070b5a231413b802f006e00740068644803326640e68019061e0b9c1778003248a21440704019803e490400c81cd1332006c10387b901f600cc153822d04ee005c01186e900b2009c3238029000d008e4cc842a803749040e681f50036266418f878a803f000c1668053054a004c0cc910c803749040a040198dea011c01c4017804600dc00c80170b6e001200cc28900c21a0400c801f00c600f403d805b00e2017c19c86950036017400e804d0c6640c4369897100621e4407981e10aaa18b47fe80828037006c00bc061005e006401e805d0d02007c031805f06721a544a04007802e001a025c0170095021e00b84e2810b005c249407f802e116203ec017035d01ee00b83ac80f3005c69b4077802e319203ac017180901be00b8cb280db005c6a5406b802e2f8a034c01717a1019600b8c1280c7005c6734061802e360202fc0171931017600b8db080b7005c4ee4051802e356a024c0171b09010600b8c3c807b005c6e34035802e2baa00fc999002e028427d8db0803300bc00b86e90016355cab080051b6214b404e94d900e2278c0138bcd000e3604350839b092a1da418691fd00324e5c039885110c9005e00f80170006027200fd523002d006e2b48004802f00bc00d82531122007c04e8035002e00f437b803705da14fc0028041192235e434883e48083005c00f86a500da4f3a01ac01b013a007c1298dab20a620ec448867d00c2201a019c1cd0d6e0cba003c00719ba00bc4d34007806a008c01980050d7a010400c8c2f000e36a43b48048800f00cc00286bd0082006461786eb000e00dc6bb85070fbe323a020d0091aee00cc00284950d7a1ba435080ab1aa223146dd83b51f420f1c2a6881b26261b74311827e806700cc66e80410dd200d66df802f0069012601b8d76806b016c35c809d006e00d4248806a806b36a40f28a93185e402400e849103ba012402d834f006a01444a640359b7635443698b730ca6048c7d0803480b70ce46474057800221f2028cda919ba152c0c18193031e0124002805706a60b5c0288bb3016a461c23080b31112117202bc79d0f361fb47c494591055014616e8cdc809f1ae429685511282212c32987eb10550136341884a809316042a6917b090d011e2cc8302808b3d447a5850f1df10006000809e80870004114404180024af201fc001049500f6000916e807300043634035a5920012019c0010b0900860c9800480131ae43418008800b1abc0108017000900860008005011601348b7852b043d001660f80051b2a013c6cf80051b2a008c0108d41071e00dc6b2402f80024c92011c001052d00864d1842900424a94011805f00ba01a2011c001016a4c942a58823013e1172010c429006a00cc007c0210bed002e0008fa28013003c01840079f2600064cd8687000e091c34280011cda0124716400180460bc427a82e90cce000432780e10d0a1a24334832103e6169c0058009003e00bc74440098d0e001c1238685087a002471c800b081a38ea011c007133a1a1418e8687048e38b421e8235008e006c18780450672397a004c6870d0a12c2000c687000e000404b80930046485c01c8e3f1cb237fc00d828f07be234446c88cb0c4a3a32000c009000204044e24009800204040038a17042203743608708800300f40008685000e1a1c123825d002e10f2000c007058a00f43428687048e1a241908dd91c5a000421e80470012099402b8b1104e22b0201ec2c5000e1a1c3428689029e00fc1a782e905e213d410882470082002c2768de5097638fc01e843d008a015c7368b1123de13cc71386cd20e5010601f84f50cca19ac334839f05be158201fc0070d8241d434386850d12091c201831d1ff638b4623843d0c16120201cc0070d0e1a140119217172a38fa012c6810aa20092005c6af001500c640386bf10ba0222012c49507cd003e33f86bf0f1e201c42e87930d2616ac45e941724760ce440190310aee0434316862b02a2021a005c00f0016009400d8084801f094c005cbf5001e2664005400f98ae0bdc00281a11a5600940188d0d129632a419c8079013208dc2a685510ab6156447587890e5a50f468b800f03ba1c4c3a385a31a02241c01c400b9702315c0188d0d031a2fd42148cf50a62002c0374031806216da01cc08119e900c65fa8683007e000c0d080311a5632a40c9853f1f3200e401b8498807315340c6880710ba4a3c62b403192a21bdc03e402d8ca200b2017c4f3006100b631081408037022c00b4005929e000e0cd89990d0e) (q (ReplayFast.packedGroup 4 0x115403c400f8016005c000801b0d72003c3f5804d0029003e21391892ac600dc008400b8006001c33f800100fe014400680170b5a003c21392430306005c01b800b173d003e000807f0006001c0108019001a0ccc19882770cee005c0028423271d002e24a80488003002c377800d014a21f4000802b0602003a00dc52d0a6201b2002c5270009006629f8004802b003400a833b000a004c4cc806b005e00dc0328067002e000c00385ad008201a434a8339004a1b9417a93e4802b003401780a5002e000c00385ad00260104211802b0b0e0e1c1c1854d26864f141988333009619c44c880690eee1a541964013896e004c37486410c72192403986508027009c922400d806e26640068013054a0aa4173921f003600bc00b8003002a006428580af000a074c18f830f063a19d41948a7d04f6208c1bd838900fa011200cc1d3061e0ca40ed8496802b003400982a5243e0d2c00a4013801a004c1a58003248a21440164013805e08b400d801d001a006419b8017000601ec00380130096007c0c18193000a00c4019806d00a201d402686250d9d007e03d8017003a0cd417a801f000a008c31293f723d2109c7c4804d00e9008ea7d8040803f16b401d853f084606b49fb809b00a2021493e40138006003400981930a8e087405382488027) (ReplayFast.packedGroup 2 0xd5e00bc04e8013005e000c00380170b5a000400c80210cfe003419880370cee0074002842324850006000801b001e002c0018007002e266400680150022109c037800900ed00462d6867f2485003e0c1800b0002003c0368551006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36010 : (runProg 6 (evenMask 217) (s36010,get4 s36010 0) p36010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h54 h64 h78 h84 h90 h91 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z801,(R Z4767 u84 84),Z801,Z801⟩,⟨Z1829,(R Z5368 u90 90),Z1829,Z1829⟩,⟨Z2669,Z6098,Z2669,Z2669⟩⟩,⟨⟨Z189,Z4042,Z189,Z189⟩,⟨(R u93 Z1051 93),(R Z4879 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2022 71),(R Z5487 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6674 u104 104) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4321 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5141 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2264 u43 43),Z5670,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3321,(R Z7418 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z598 u108 108),(R Z4576 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1695 65),Z5256,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z5784 u117 117),Z2454,Z2454⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4789 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5396 u90 90),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2745,(R Z6330 u104 104),Z2745,Z2745⟩⟩,⟨⟨(R Z269 u14 14),(R Z4168 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1108,(R (R Z5058 u84 84) u91 91),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5590,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z436,(R Z4364 u91 91),Z436,Z436⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5168 u84 84) u117 117),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u125 125),Z5697,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,(R Z7586 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z687 78),Z4643,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1734,(R Z5288 u117 117),Z1734,Z1734⟩,⟨(R Z2503 u108 108),(R Z5834 u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R Z4812 u91 91),Z897,Z897⟩,⟨Z1924,(R Z5433 u91 91),Z1924,Z1924⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6398,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4224,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2154,Z5615,Z2154,Z2154⟩,⟨(R u126 Z3200 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z514,Z4488,Z514,Z514⟩,⟨(R u93 Z1582 93),(R (R Z5189 u84 84) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2386 126),Z5730,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,(R Z7694 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z720 7),Z4671,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R (R Z5315 u90 90) u91 91),Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z5864 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4845 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5459 u91 91),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),(R Z6538 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4276 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u56 56),(R Z5119 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5643 u117 117),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3260 u125 125),(R Z6998 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z561,Z4535,Z561,Z561⟩,⟨Z1641,(R Z5215 u91 91),Z1641,Z1641⟩,⟨(R Z2427 u43 43),Z5763,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3472,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z768,(R Z4715 u117 117),Z768,Z768⟩,⟨Z1794,(R (R Z5348 u90 90) u117 117),Z1794,Z1794⟩,⟨Z2620,(R Z6010 u104 104),Z2620,Z2620⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z4774,Z811,Z811⟩,⟨Z1833,(R Z5374 u90 90),Z1833,Z1833⟩,⟨Z2676,Z6138,Z2676,Z2676⟩⟩,⟨⟨Z194,(R (R Z4125 u84 84) u90 90),Z194,Z194⟩,⟨Z1076,(R Z4885 u117 117),Z1076,Z1076⟩,⟨Z2052,(R Z5492 u91 91),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6694 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4327 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),(R Z5146 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2297,Z5682,Z2297,Z2297⟩,⟨Z3327,(R Z7491 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z626 78),Z4584,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1706,(R Z5264 u117 117),Z1706,Z1706⟩,⟨Z2459,Z5818,Z2459,Z2459⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4794 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R Z5401 u90 90),Z1885,Z1885⟩,⟨Z2840,Z6350,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z287 78),(R Z4182 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5063 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5596,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6808 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z454,Z4441,Z454,Z454⟩,⟨(R u93 Z1485 93),(R Z5173 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2347 u125 125),(R Z5704 u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,(R Z7591 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4651,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1739,Z5293,Z1739,Z1739⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4831,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1933,(R Z5443 u91 91),Z1933,Z1933⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6418,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4232,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,Z5627,Z2161,Z2161⟩,⟨Z3211,Z6868,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z526 107),(R Z4498 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u93 Z1594 93),(R Z5197 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5734 u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3427,(R (R Z7739 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4686,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,(R (R Z5320 u90 90) u91 91),Z1759,Z1759⟩,⟨(R Z2582 u54 54),Z5903,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3980 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4851,Z976,Z976⟩,⟨(R u7 Z1986 7),(R Z5465 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4288 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R (R Z5123 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5649 u117 117),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7072 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z577,Z4548,Z577,Z577⟩,⟨(R Z1654 u94 94),(R Z5221 u91 91),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2431,Z5768,Z2431,Z2431⟩,⟨Z3501,(R (R Z7768 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z780 u14 14),(R Z4751 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1805 107),(R Z5353 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2635,Z6038,Z2635,Z2635⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4779,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,(R (R Z5378 u90 90) u117 117),Z1837,Z1837⟩,⟨Z2686,(R Z6226 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4890 u117 117),Z1088,Z1088⟩,⟨(R Z2056 u56 56),(R Z5498 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3022 57),Z6719,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4338 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,(R Z5151 u84 84),Z1358,Z1358⟩,⟨Z2313,Z5687,Z2313,Z2313⟩,⟨Z3339,(R Z7520 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z632 78),Z4626,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1720,Z5270,Z1720,Z1720⟩,⟨(R Z2475 u64 64),Z5823,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z4801 u91 91),Z873,Z873⟩,⟨Z1899,(R Z5407 u90 90),Z1899,Z1899⟩,⟨(R Z2850 u56 56),Z6366,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4188 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1135 7),(R Z5072 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5601,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u116 116),Z6817,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z462 u14 14),Z4470,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5178 u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u62 Z2356 62),Z5711,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R (R Z7595 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4658 u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1744,(R Z5299 u117 117),Z1744,Z1744⟩,⟨(R u57 Z2516 57),(R Z5848 u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z919,Z4836,Z919,Z919⟩,⟨(R Z1948 u54 54),(R Z5448 u91 91),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2939 57),(R Z6442 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4240 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5095 u84 84) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u108 108),Z5632,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3233 u64 64),(R Z6942 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z547,Z4508,Z547,Z547⟩,⟨Z1614,(R Z5202 u90 90),Z1614,Z1614⟩,⟨Z2404,Z5741,Z2404,Z2404⟩,⟨Z3443,(R Z7745 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R Z4696 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R (R Z5325 u90 90) u91 91),Z1763,Z1763⟩,⟨Z2596,Z5970,Z2596,Z2596⟩,Z3692⟩⟩,⟨⟨⟨Z141,(R Z3988 u90 90),Z141,Z141⟩,⟨Z983,Z4857,Z983,Z983⟩,⟨(R u7 Z1993 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6602,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4296 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1228 120),(R Z5130 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2255,Z5656,Z2255,Z2255⟩,⟨(R u126 Z3302 126),(R Z7192 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z584,Z4564,Z584,Z584⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨Z2435,Z5773,Z2435,Z2435⟩,⟨Z3519,(R (R Z7823 u104 104) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z788 78),(R Z4757 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1819,(R Z5358 u90 90),Z1819,Z1819⟩,⟨Z2658,(R Z6062 u28 28),Z2658,Z2658⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z4784 u90 90) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5391 u90 90),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2740 u54 54),Z6270,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4152 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4899 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),(R (R Z5504 u91 91) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3045 121),(R Z6783 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4352 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,(R Z5156 u84 84),Z1439,Z1439⟩,⟨Z2320,Z5692,Z2320,Z2320⟩,⟨Z3353,Z7543,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z680 78),Z4631,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1726,Z5275,Z1726,Z1726⟩,⟨Z2484,(R Z5828 u117 117),Z2484,Z2484⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z881,(R Z4806 u91 91),Z881,Z881⟩,⟨(R Z1920 u117 117),(R (R Z5413 u90 90) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2859 120),(R Z6382 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4213,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z5610,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z479 78),Z4484,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1560,(R (R Z5183 u84 84) u117 117),Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z5716,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R (R Z7648 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),Z4666,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,(R Z5308 u117 117),Z1751,Z1751⟩,⟨(R u121 Z2535 121),Z5856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,Z4841,Z940,Z940⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5453 u91 91),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2943 57),(R Z6486 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4252,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,(R (R Z5100 u84 84) u91 91),Z1183,Z1183⟩,⟨(R u107 Z2228 107),Z5637,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3255,(R Z6993 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z553,Z4524,Z553,Z553⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5210 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2415,(R Z5749 u117 117),Z2415,Z2415⟩,⟨Z3449,(R (R Z7754 u28 28) u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),Z4704,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5344 u90 90),Z1788,Z1788⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5990 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3707⟩⟩,⟨⟨⟨Z166,Z4028,Z166,Z166⟩,⟨Z1030,(R Z4864 u117 117),Z1030,Z1030⟩,⟨(R u71 Z2016 71),(R Z5482 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6622 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4300 u90 90) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R (R Z5134 u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,Z5665,Z2259,Z2259⟩,⟨(R u126 Z3306 126),(R Z7354 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4571,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u1 Z1672 1),Z5248,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,Z5778,Z2441,Z2441⟩,⟨Z3530,(R (R Z7838 u108 108) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z797 78),(R Z4762 u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1825,(R Z5363 u90 90),Z1825,Z1825⟩,⟨(R Z2663 u116 116),Z6078,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z802,(R Z4768 u90 90),Z802,Z802⟩,⟨Z1830,(R (R Z5369 u90 90) u117 117),Z1830,Z1830⟩,⟨Z2670,Z6110,Z2670,Z2670⟩⟩,⟨⟨(R Z190 u84 84),Z4043,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1054 93),Z4881,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2023 71),(R Z5488 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6678 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4322 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1296,(R Z5142 u84 84),Z1296,Z1296⟩,⟨(R Z2266 u43 43),Z5671,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3322,(R (R Z7449 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z599,Z4581,Z599,Z599⟩,⟨(R u65 Z1698 65),Z5258,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2455,(R Z5785 u117 117),Z2455,Z2455⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3808,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z4791 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5397 u90 90),Z1871,Z1871⟩,⟨Z2825,(R Z6334 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4171 u84 84),Z270,Z270⟩,⟨Z1114,(R Z5060 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z5591,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6804 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,Z4421,Z440,Z440⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5170 u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2344 u125 125),Z5700,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,(R Z7588 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z689 78),Z4644,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨(R Z2504 u104 104),Z5837,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z4826,Z909,Z909⟩,⟨Z1925,(R Z5436 u91 91),Z1925,Z1925⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6409 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4226,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2157,Z5616,Z2157,Z2157⟩,⟨(R u126 Z3202 126),(R Z6864 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4492,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1583 93),(R Z5192 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u126 Z2388 126),Z5731,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R (R Z7695 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),Z4675,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R (R Z5316 u90 90) u91 91),Z1756,Z1756⟩,⟨Z2560,(R Z5865 u117 117),Z2560,Z2560⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,Z4847,Z971,Z971⟩,⟨Z1977,(R (R Z5460 u91 91) u117 117),Z1977,Z1977⟩,⟨(R u57 Z2948 57),(R Z6542 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4282 u90 90),Z334,Z334⟩,⟨(R Z1206 u56 56),(R Z5120 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5645,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R Z3261 u125 125),(R (R Z6999 u28 28) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z564,(R Z4539 u117 117),Z564,Z564⟩,⟨Z1642,(R Z5216 u91 91),Z1642,Z1642⟩,⟨(R u107 Z2428 107),(R Z5764 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3475,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z776,(R Z4716 u117 117),Z776,Z776⟩,⟨(R u107 Z1796 107),(R Z5350 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2623,(R Z6014 u108 108),Z2623,Z2623⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4776,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R Z5375 u90 90),Z1834,Z1834⟩,⟨Z2680,(R Z6162 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4887,Z1077,Z1077⟩,⟨(R Z2053 u56 56),(R Z5493 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,(R Z6702 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R Z4329 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5147 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2300,(R Z5683 u117 117),Z2300,Z2300⟩,⟨Z3331,(R Z7499 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4622,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨Z2461,(R Z5819 u117 117),Z2461,Z2461⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R (R Z4795 u90 90) u117 117),Z859,Z859⟩,⟨Z1893,(R Z5402 u90 90),Z1893,Z1893⟩,⟨Z2842,Z6354,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z288 78),(R Z4183 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5065 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5597,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6811,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z456,Z4451,Z456,Z456⟩,⟨(R u93 Z1487 93),(R (R Z5174 u84 84) u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2348,Z5707,Z2348,Z2348⟩,⟨Z3380,(R (R Z7592 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4652,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1740,(R Z5294 u117 117),Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z5842,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),Z4832,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z5444 u91 91),Z1937,Z1937⟩,⟨(R u57 Z2935 57),Z6422,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4236,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z5090 u84 84) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,(R Z5628 u117 117),Z2162,Z2162⟩,⟨Z3228,(R (R Z6874 u104 104) u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u107 Z532 107),Z4505,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u93 Z1595 93),(R Z5198 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5736,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3428,(R Z7742 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),Z4687,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,(R (R Z5321 u90 90) u91 91),Z1760,Z1760⟩,⟨Z2584,Z5954,Z2584,Z2584⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3982,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4852,Z977,Z977⟩,⟨(R u7 Z1987 7),(R Z5466 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z6558 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4290 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5125 u84 84),Z1222,Z1222⟩,⟨(R u107 Z2241 107),Z5652,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3293 126),(R Z7097 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z578,Z4560,Z578,Z578⟩,⟨(R Z1655 u94 94),Z5237,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u107 Z2432 107),Z5769,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,Z7779,Z3503,Z3503⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4752 u84 84) u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u107 Z1808 107),(R Z5355 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2637,Z6042,Z2637,Z2637⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z4780 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1838,(R Z5380 u90 90),Z1838,Z1838⟩,⟨Z2731,Z6238,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),Z4892,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,(R (R Z5499 u91 91) u117 117),Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z6720,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4342 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5152 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2316,Z5688,Z2316,Z2316⟩,⟨Z3341,(R Z7522 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4627,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1723,Z5271,Z1723,Z1723⟩,⟨(R Z2477 u64 64),(R Z5824 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,(R Z4802 u91 91),Z875,Z875⟩,⟨Z1902,(R (R Z5408 u90 90) u117 117),Z1902,Z1902⟩,⟨(R u120 Z2856 120),Z6370,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z292,(R Z4189 u90 90),Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5606,Z2136,Z2136⟩,⟨(R Z3120 u108 108),Z6818,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z467 78),Z4472,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5179 u84 84) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 Z2360 62),Z5712,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z7596 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z705,(R Z4659 u117 117),Z705,Z705⟩,⟨Z1746,Z5301,Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z5849 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z4837,Z922,Z922⟩,⟨(R Z1949 u54 54),(R Z5449 u91 91),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2940 57),Z6446,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4246,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5096 u84 84) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,Z5633,Z2187,Z2187⟩,⟨(R Z3234 u64 64),Z6956,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z548,Z4510,Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5204 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2405,Z5745,Z2405,Z2405⟩,⟨Z3445,(R (R Z7750 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4701,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R (R Z5326 u90 90) u91 91),Z1764,Z1764⟩,⟨(R (R Z2607 u116 116) u118 118),Z5974,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3694⟩⟩,⟨⟨⟨Z162,Z3997,Z162,Z162⟩,⟨Z986,Z4861,Z986,Z986⟩,⟨(R u7 Z1995 7),(R Z5471 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z6610 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4297 u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5131 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,Z5657,Z2256,Z2256⟩,⟨(R u126 Z3303 126),(R Z7217 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z586,Z4566,Z586,Z586⟩,⟨(R u1 Z1663 1),Z5242,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),Z5774,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,(R (R Z7825 u104 104) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z791,(R Z4758 u84 84),Z791,Z791⟩,⟨Z1820,(R (R Z5359 u90 90) u117 117),Z1820,Z1820⟩,⟨(R Z2660 u116 116),Z6066,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4786 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5392 u90 90),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2741 u54 54),Z6294,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z247,(R Z4160 u84 84),Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4900 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2100 57),(R (R Z5505 u91 91) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z6793,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4361 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5165 u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2321,Z5693,Z2321,Z2321⟩,⟨Z3355,(R Z7558 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z682 78),Z4632,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1729,Z5276,Z1729,Z1729⟩,⟨Z2490,Z5830,Z2490,Z2490⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R Z4807 u91 91),Z882,Z882⟩,⟨(R Z1921 u117 117),(R (R Z5414 u90 90) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2860 120),(R Z6386 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4214,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2147,Z5611,Z2147,Z2147⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z484 78),Z4485,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1563,(R Z5185 u84 84),Z1563,Z1563⟩,⟨(R u126 Z2380 126),Z5725,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7649 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),Z4667,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R Z5309 u117 117),Z1752,Z1752⟩,⟨(R u121 Z2541 121),(R Z5858 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4842,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5454 u91 91),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2944 57),Z6502,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4254 u90 90) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1184,(R (R Z5101 u84 84) u91 91),Z1184,Z1184⟩,⟨(R u107 Z2232 107),Z5638,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3257,(R Z6995 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z555,Z4526,Z555,Z555⟩,⟨Z1637,(R Z5211 u91 91),Z1637,Z1637⟩,⟨Z2417,Z5752,Z2417,Z2417⟩,⟨Z3469,(R (R Z7755 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),Z4707,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u43 43),(R Z5345 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2613,Z5994,Z2613,Z2613⟩,Z3708⟩⟩,⟨⟨⟨Z180,Z4031,Z180,Z180⟩,⟨(R Z1044 u29 29),Z4866,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2018 71),(R Z5483 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,Z6626,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z362 71),(R Z4306 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),(R Z5136 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2260,Z5666,Z2260,Z2260⟩,⟨Z3317,(R Z7359 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z595 u108 108),(R Z4573 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1689 65),Z5250,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2444 107),(R Z5779 u117 117),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3531,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z798 78),(R Z4763 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1826,(R Z5365 u90 90),Z1826,Z1826⟩,⟨(R Z2664 u116 116),(R Z6082 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z803,Z4772,Z803,Z803⟩,⟨Z1831,(R Z5371 u90 90),Z1831,Z1831⟩,⟨Z2674,Z6114,Z2674,Z2674⟩⟩,⟨⟨(R Z191 u84 84),Z4044,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1060 93),Z4883,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2032,(R Z5489 u91 91),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6682 u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4323 u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5143 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,Z5680,Z2295,Z2295⟩,⟨Z3323,(R Z7474 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4582,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1703 65),Z5260,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2456,Z5788,Z2456,Z2456⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4792 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R Z5398 u90 90),Z1874,Z1874⟩,⟨Z2836,Z6338,Z2836,Z2836⟩⟩,⟨⟨(R Z271 u14 14),(R Z4172 u84 84),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5061 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z5592,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6806,Z3071,Z3071⟩⟩,⟨⟨Z443,Z4422,Z443,Z443⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5171 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z5701,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,(R Z7589 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z691 78),Z4648,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1736,Z5291,Z1736,Z1736⟩,⟨(R (R Z2505 u104 104) u108 108),Z5838,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4828,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R Z5437 u91 91),Z1928,Z1928⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6410 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4227,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2159,Z5625,Z2159,Z2159⟩,⟨(R u126 Z3205 126),(R Z6865 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z520,Z4494,Z520,Z520⟩,⟨Z1588,(R (R Z5193 u90 90) u91 91),Z1588,Z1588⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5732,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3424,(R (R Z7736 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R (R Z5317 u90 90) u91 91),Z1757,Z1757⟩,⟨Z2576,Z5868,Z2576,Z2576⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z4848,Z973,Z973⟩,⟨(R u7 Z1981 7),(R Z5462 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6546 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5121 u84 84),Z1210,Z1210⟩,⟨(R (R u107 Z2238 107) u108 108),Z5646,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3263 u125 125),(R Z7023 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z573,(R Z4540 u117 117),Z573,Z573⟩,⟨Z1649,(R (R Z5218 u91 91) u117 117),Z1649,Z1649⟩,⟨Z2429,Z5766,Z2429,Z2429⟩,⟨Z3489,(R (R Z7765 u28 28) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z777,Z4731,Z777,Z777⟩,⟨Z1797,(R Z5351 u90 90),Z1797,Z1797⟩,⟨Z2630,(R Z6022 u116 116),Z2630,Z2630⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4777,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1835,(R Z5376 u90 90),Z1835,Z1835⟩,⟨Z2681,Z6182,Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4888,Z1079,Z1079⟩,⟨(R Z2054 u56 56),(R (R Z5495 u91 91) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6710 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4330 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1352,(R Z5149 u84 84),Z1352,Z1352⟩,⟨Z2304,Z5685,Z2304,Z2304⟩,⟨Z3333,Z7500,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z629 78),Z4623,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1713,Z5267,Z1713,Z1713⟩,⟨Z2463,Z5821,Z2463,Z2463⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4797 u90 90),Z864,Z864⟩,⟨Z1894,(R (R Z5404 u90 90) u117 117),Z1894,Z1894⟩,⟨Z2843,(R Z6362 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z289,(R Z4184 u84 84),Z289,Z289⟩,⟨Z1129,(R Z5066 u84 84),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5598,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6812,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z460,Z4452,Z460,Z460⟩,⟨(R u93 Z1490 93),(R Z5176 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 Z2351 62),Z5709,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,(R (R Z7593 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4654,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1741,Z5296,Z1741,Z1741⟩,⟨(R u57 Z2512 57),(R Z5843 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4833,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1945 u54 54),(R Z5446 u91 91),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2936 57),(R Z6434 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4237 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5092 u84 84) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u108 108),Z5630,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3231,(R (R Z6876 u104 104) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z540 u91 91),Z4506,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1604 u91 91),(R Z5200 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2401,Z5737,Z2401,Z2401⟩,⟨Z3430,(R (R Z7743 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),Z4688,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R (R Z5322 u90 90) u91 91),Z1761,Z1761⟩,⟨(R Z2585 u54 54),Z5958,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z4853,Z980,Z980⟩,⟨(R u7 Z1990 7),(R Z5467 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4292 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1223 120),(R Z5127 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2253,Z5653,Z2253,Z2253⟩,⟨(R u126 Z3294 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z580,Z4561,Z580,Z580⟩,⟨(R Z1656 u94 94),Z5239,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u107 Z2433 107),(R Z5770 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3505,Z7795,Z3505,Z3505⟩⟩,⟨⟨Z783,(R (R Z4753 u84 84) u91 91),Z783,Z783⟩,⟨Z1814,(R Z5356 u90 90),Z1814,Z1814⟩,⟨Z2651,Z6046,Z2651,Z2651⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),Z4782,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1848,(R Z5381 u90 90),Z1848,Z1848⟩,⟨Z2735,Z6246,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4893,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z5501 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4347 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5153 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2318,(R Z5689 u117 117),Z2318,Z2318⟩,⟨Z3351,(R (R Z7527 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z644 93),Z4628,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1724,Z5272,Z1724,Z1724⟩,⟨(R Z2478 u64 64),Z5826,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R Z4803 u91 91),Z877,Z877⟩,⟨Z1908,(R Z5410 u90 90),Z1908,Z1908⟩,⟨(R u120 Z2857 120),Z6374,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4191 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1139 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,Z5607,Z2140,Z2140⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6829 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z473 78),Z4474,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5181 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u62 Z2362 62),(R Z5713 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R Z7621 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R Z4660 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,Z5302,Z1749,Z1749⟩,⟨(R u57 Z2524 57),Z5852,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z4838,Z926,Z926⟩,⟨(R Z1950 u54 54),(R (R Z5450 u91 91) u117 117),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2941 57),(R Z6454 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5097 u84 84) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u108 108),(R Z5634 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3235 u64 64),(R Z6961 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z550,Z4511,Z550,Z550⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5206 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z5746,Z2409,Z2409⟩,⟨Z3446,(R (R Z7752 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4702,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5341 u90 90),Z1765,Z1765⟩,⟨(R (R Z2608 u116 116) u118 118),Z5982,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3696⟩⟩,⟨⟨⟨Z163,Z4002,Z163,Z163⟩,⟨Z989,Z4862,Z989,Z989⟩,⟨(R u7 Z1996 7),(R Z5472 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6614 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4298 u90 90) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5132 u84 84),Z1235,Z1235⟩,⟨Z2257,Z5661,Z2257,Z2257⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7253 u28 28) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z589,Z4567,Z589,Z589⟩,⟨(R u1 Z1666 1),Z5245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2439 107),(R Z5775 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3527,(R (R Z7828 u108 108) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z795 78),(R Z4760 u84 84),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1823,(R Z5361 u90 90),Z1823,Z1823⟩,⟨(R Z2661 u116 116),Z6070,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4787 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5393 u90 90) u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2743 u54 54),(R Z6310 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z263,(R Z4162 u84 84),Z263,Z263⟩,⟨Z1103,Z4903,Z1103,Z1103⟩,⟨(R u57 Z2102 57),(R Z5508 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6794,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4362 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5166 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2336,(R Z5694 u117 117),Z2336,Z2336⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z683 78),(R Z4635 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1730,Z5285,Z1730,Z1730⟩,⟨(R (R Z2501 u104 104) u108 108),Z5831,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,(R (R Z4809 u91 91) u117 117),Z884,Z884⟩,⟨(R Z1922 u117 117),(R Z5417 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2877 u117 117),Z6390,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4215,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2149,Z5612,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6843 u28 28) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),Z4486,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1571,(R Z5186 u84 84),Z1571,Z1571⟩,⟨(R u126 Z2382 126),Z5726,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R (R Z7650 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),Z4668,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z5312,Z1753,Z1753⟩,⟨(R u121 Z2542 121),(R Z5859 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z4843,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5456 u91 91),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),(R Z6526 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4266 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R Z5115 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2233 107),Z5641,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3258 u125 125),(R (R Z6996 u28 28) u104 104),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z557,Z4527,Z557,Z557⟩,⟨Z1638,(R Z5212 u91 91),Z1638,Z1638⟩,⟨(R Z2423 u43 43),Z5761,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,(R Z7756 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z758,(R Z4713 u117 117),Z758,Z758⟩,⟨(R Z1791 u43 43),(R Z5346 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2616,Z5998,Z2616,Z2616⟩,Z3710⟩⟩,⟨⟨⟨Z185,(R Z4034 u117 117),Z185,Z185⟩,⟨Z1046,Z4867,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R (R Z5484 u91 91) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6634 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4307 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),(R Z5137 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2261,Z5667,Z2261,Z2261⟩,⟨Z3318,(R Z7401 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z596 u108 108),(R Z4574 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1692 65),Z5251,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2446 107),Z5781,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3534,(R (R Z7845 u104 104) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4764 u84 84) u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1827,(R Z5366 u90 90),Z1827,Z1827⟩,⟨Z2665,Z6090,Z2665,Z2665⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z809,Z4773,Z809,Z809⟩,⟨Z1832,(R Z5372 u90 90),Z1832,Z1832⟩,⟨Z2675,(R Z6130 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R Z192 u84 84),(R Z4124 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1072 u117 117),Z4884,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,(R (R Z5490 u91 91) u117 117),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6690 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,(R Z4325 u91 91),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5144 u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2296,Z5681,Z2296,Z2296⟩,⟨Z3326,Z7490,Z3326,Z3326⟩⟩,⟨⟨(R Z625 u29 29),Z4583,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1704 65),Z5261,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2458,Z5817,Z2458,Z2458⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4793 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R Z5399 u90 90) u117 117),Z1879,Z1879⟩,⟨Z2839,(R Z6342 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4176 u84 84) u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5062 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z5593,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),Z6807,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z450,Z4430,Z450,Z450⟩,⟨(R u93 Z1484 93),(R Z5172 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2346 u125 125),(R Z5703 u117 117),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,(R Z7590 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z693 78),Z4650,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1738,Z5292,Z1738,Z1738⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z5839 u117 117),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4830,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5439 u91 91) u117 117),Z1931,Z1931⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6411 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4228,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,Z5626,Z2160,Z2160⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z6867 u116 116),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4495,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1589,(R Z5195 u90 90),Z1589,Z1589⟩,⟨(R u126 Z2391 126),Z5733,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,(R (R Z7737 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4680 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R (R Z5319 u90 90) u91 91),Z1758,Z1758⟩,⟨(R Z2581 u54 54),(R Z5871 u117 117),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z4849,Z974,Z974⟩,⟨(R u7 Z1984 7),(R Z5463 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4286 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),(R Z5122 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5648 u117 117),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3291 126),(R Z7043 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z574,Z4547,Z574,Z574⟩,⟨(R Z1653 u94 94),(R Z5220 u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2430,Z5767,Z2430,Z2430⟩,⟨Z3498,(R (R Z7766 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z779 u14 14),Z4732,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1799 107),(R Z5352 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2632,Z6034,Z2632,Z2632⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z819 1),Z4778,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1836,(R Z5377 u90 90),Z1836,Z1836⟩,⟨Z2682,(R Z6194 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4132 u84 84) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4889,Z1082,Z1082⟩,⟨(R Z2055 u56 56),(R Z5497 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),Z6717,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4331 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,(R Z5150 u84 84),Z1353,Z1353⟩,⟨Z2310,Z5686,Z2310,Z2310⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4624,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1717,Z5269,Z1717,Z1717⟩,⟨Z2472,Z5822,Z2472,Z2472⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z869,(R Z4798 u90 90),Z869,Z869⟩,⟨Z1898,(R Z5406 u90 90),Z1898,Z1898⟩,⟨(R Z2848 u56 56),(R Z6363 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4187 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5600,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6816 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z461 u14 14),Z4463,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5177 u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u62 Z2354 62),Z5710,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,(R Z7594 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4655,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1743,Z5297,Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z5845,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z4834 u117 117),Z917,Z917⟩,⟨Z1946,(R Z5447 u91 91),Z1946,Z1946⟩,⟨(R u57 Z2938 57),Z6438,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4239 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5094 u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u108 108),Z5631,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3232 u64 64),(R (R Z6879 u108 108) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z546,Z4507,Z546,Z546⟩,⟨Z1606,(R Z5201 u90 90),Z1606,Z1606⟩,⟨Z2403,(R Z5739 u117 117),Z2403,Z2403⟩,⟨Z3441,(R (R Z7744 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R Z4695 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1762,Z1762⟩,⟨(R Z2586 u54 54),Z5966,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3986 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4854,Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z5468 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6594 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4295 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),(R Z5128 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2254,Z5655,Z2254,Z2254⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7158 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z583,Z4563,Z583,Z583⟩,⟨(R Z1658 u94 94),Z5240,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u107 Z2434 107),Z5772,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,(R (R Z7808 u104 104) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z785 78),(R Z4756 u84 84),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1818,(R Z5357 u90 90),Z1818,Z1818⟩,⟨Z2656,Z6050,Z2656,Z2656⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z830 1),Z4783,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5390 u90 90),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2738,(R Z6254 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4896,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),(R Z5502 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R Z6754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4351 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5155 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2319,Z5691,Z2319,Z2319⟩,⟨Z3352,(R (R Z7529 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z679 78),Z4630,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1725,(R Z5273 u117 117),Z1725,Z1725⟩,⟨(R Z2480 u64 64),Z5827,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z879,(R Z4805 u91 91),Z879,Z879⟩,⟨Z1919,(R Z5411 u90 90),Z1919,Z1919⟩,⟨(R u120 Z2858 120),Z6378,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z296,(R Z4194 u91 91),Z296,Z296⟩,⟨(R u7 Z1141 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,Z5609,Z2141,Z2141⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6837 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z477 78),Z4482,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1553,(R Z5182 u84 84),Z1553,Z1553⟩,⟨(R u62 Z2365 62),Z5715,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,(R Z7632 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z4665,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z5305,Z1750,Z1750⟩,⟨(R u57 Z2525 57),Z5855,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z938,Z4839,Z938,Z938⟩,⟨Z1957,(R Z5452 u91 91),Z1957,Z1957⟩,⟨(R u57 Z2942 57),Z6462,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R (R Z5098 u84 84) u91 91) u117 117),Z1182,Z1182⟩,⟨(R u107 Z2226 107),Z5636,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3246,(R Z6992 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z551,Z4516,Z551,Z551⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5207 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2411,(R Z5748 u117 117),Z2411,Z2411⟩,⟨Z3447,(R Z7753 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),Z4703,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u43 43),(R Z5342 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2611 u118 118),Z5986,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3706⟩⟩,⟨⟨⟨Z164,Z4021,Z164,Z164⟩,⟨Z1023,Z4863,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5481 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6618,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4299 u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5133 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z5664,Z2258,Z2258⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨(R u1 Z1668 1),Z5246,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2440 107),Z5777,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3528,(R (R Z7833 u104 104) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z796 78),(R Z4761 u84 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1824,(R Z5362 u90 90),Z1824,Z1824⟩,⟨(R Z2662 u116 116),Z6074,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4788 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5395 u90 90),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R Z2744 u54 54),Z6318,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4167 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1105,(R (R Z5057 u84 84) u90 90),Z1105,Z1105⟩,⟨(R Z2105 u43 43),Z5588,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3055 121),Z6795,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4363 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5167 u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2339,Z5696,Z2339,Z2339⟩,⟨Z3359,(R Z7578 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z685 78),Z4641,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1732,Z5287,Z1732,Z1732⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5833 u117 117),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z885,(R Z4811 u91 91),Z885,Z885⟩,⟨(R Z1923 u117 117),(R Z5431 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2913 120),(R Z6394 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4222,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z5613 u117 117),Z2151,Z2151⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z6844 u28 28) u108 108),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨Z493,Z4487,Z493,Z493⟩,⟨(R u93 Z1581 93),(R (R Z5188 u84 84) u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5728 u117 117),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3417,(R Z7688 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z719 7),Z4670,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R (R Z5314 u90 90) u91 91),Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z5862,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4844,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1975 u118 118),(R Z5457 u91 91),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2946 57),(R Z6534 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4274 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,(R Z5117 u84 84),Z1196,Z1196⟩,⟨(R u107 Z2234 107),Z5642,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3259 u125 125),(R (R Z6997 u28 28) u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z559,Z4528,Z559,Z559⟩,⟨Z1640,(R Z5214 u91 91),Z1640,Z1640⟩,⟨(R Z2426 u43 43),Z5762,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3471,(R (R Z7757 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z765,(R Z4714 u117 117),Z765,Z765⟩,⟨(R u107 Z1793 107),(R Z5347 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2619,Z6002,Z2619,Z2619⟩,Z3712⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4036 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1048 u29 29),Z4877,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u71 Z2021 71),(R Z5486 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6646 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4308 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5138 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2262,(R Z5668 u117 117),Z2262,Z2262⟩,⟨Z3319,(R Z7413 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z597 u108 108),(R Z4575 u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1694 65),Z5252,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2451,Z5782,Z2451,Z2451⟩,Z3545⟩,⟨⟨(R u78 Z800 78),(R Z4766 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1828,(R Z5367 u90 90),Z1828,Z1828⟩,⟨Z2668,(R Z6094 u116 116),Z2668,Z2668⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36010 ok36010)
