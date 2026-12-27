import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s42079 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375445) (lf 972868784883367974) (lf 155653)) (node (lf 11068532865974057410602) (lf 8412634126500250615852) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 119860593524939) (lf 137997836664840) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129454243941) (lf 76972793528332) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1216014783430770704) (lf 100066027552796) (lf 130854232637510) (lf 1216014783430770704)) (node (lf 1466515) (lf 8412580091001303466042) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 16844898336) (lf 14698586323) (lf 14698586323)) (node (lf 62129722499121) (lf 7969786154746709934100) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117659959279767) (lf 126457528238156) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094009373) (lf 7822338331533634011208) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509769) (lf 138004682096710) (lf 123709622509769) (lf 123709622509769)) (node (lf 892989) (lf 1071957876451164182) (lf 892989) (lf 892989))) (node (node (lf 14966841503) (lf 8486403079600620503068) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 119860995244116) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099727) (lf 855785093397463048) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391773) (lf 972874282441244704) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 93465468256298) (lf 1409359877)) (node (lf 4228259887) (lf 123156845821996) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 1130507969470382092) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642313) (lf 8781442889593360089100) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288604689) (lf 109962706092076) (lf 882809987549134910) (lf 3288604689)) (node (lf 101717107957927) (lf 8412670162993851039802) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 137999850209318) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 8191264177221939052564) (lf 811091) (lf 811091))) (node (node (lf 120409073885339) (lf 131955757547606) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 119860189937736) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909840411) (lf 6493884492663606050824) (lf 52232909840411) (lf 52232909840411)) (node (lf 1157561459784024256) (lf 909809595080851478) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 9150593984532266614870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517664) (lf 7969876220142187741192) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 104460584468512) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899020805) (lf 3359083) (lf 882802290967740464) (lf 4899020805)) (node (lf 16040452263) (lf 7379562420672666271798) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 1130534358286712852) (lf 6376005711) (lf 6376005711)) (node (lf 892973) (lf 76972793921548) (lf 892973) (lf 892973))) (node (node (lf 14161191059) (lf 112162668904506) (lf 8781560013969997512772) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 125356808634426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 1130511270421233712) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 747680004065984534) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 136354877866086) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744825) (lf 8486457149184428113996) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241869901) (lf 693629116385280008) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 84669374922778) (lf 3260681) (lf 3260681))) (node (node (lf 10847144912193109418018) (lf 8855464061865049227292) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453641) (lf 9150621011627589025888) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 999917870841004064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95118293082253) (lf 3424633) (lf 882809992917844030) (lf 95118293082253)) (node (lf 132504104607919) (lf 117659958689846) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 1130496975293464602) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211023) (lf 855765297221861396) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 1572928) (lf 1071978764487606342) (lf 10537312389)) (node (lf 11584834534455804051498) (lf 9150539929242110165056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 138001460543550) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583272) (lf 828759098526138390) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302559) (lf 7527109337371195686940) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 9150593979034708475980) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 747672309632122888) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 972862188887408666) (lf 3195157) (lf 3195157))) (node (node (lf 3154485291) (lf 102266124582956) (lf 3154485291) (lf 3154485291)) (node (lf 13490487432) (lf 16845283360) (lf 13490487432) (lf 13490487432)) (node (lf 61029942616103) (lf 7453160222693544607756) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 882806693175001126) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 972868785957175334) (lf 548883)) (node (lf 11879686315) (lf 112161729380396) (lf 11879686315) (lf 11879686315)) (node (lf 44535388921925) (lf 1130525561388253192) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642343) (lf 747674510937079820) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433759) (lf 112160655638556) (lf 1071967774337515594) (lf 1433759)) (node (lf 12550824099) (lf 105565599039546) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 16845176864) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 7231979442191768993812) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738724379) (lf 117661971955796) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 112163608428616) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930389) (lf 1130534361910591562) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056429) (lf 7969849206241004863510) (lf 2056429) (lf 2056429))) (node (node (lf 10625756950164884652048) (lf 7822338307344378200092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112713432342661) (lf 9150593983432754987092) (lf 112713432342661) (lf 112713432342661)) (node (lf 1008928926708973726) (lf 101164197216264) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277089) (lf 107764488110112) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 855785096081817648) (lf 4630683653)) (node (lf 7449468971) (lf 126455380754476) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871693) (lf 1130525561656688652) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976875) (lf 1071957875780075532) (lf 7449976875) (lf 7449976875))) (node (node (lf 11879456909) (lf 119858310889516) (lf 972881979022901310) (lf 11879456909)) (node (lf 101717107859607) (lf 116560715481146) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 138001058709546) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023635) (lf 8191327227616722354196) (lf 2023635) (lf 2023635))) (node (node (lf 837756402579759250) (lf 136354072559706) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864796144299262110) (lf 8855464086054305038408) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610379350171) (lf 666607513789169672) (lf 122610379350171) (lf 122610379350171)) (node (lf 3219847) (lf 999881587628425238) (lf 3219847) (lf 3219847))) (node (node (lf 15369347235) (lf 8412679153700431380508) (lf 15369347235) (lf 15369347235)) (node (lf 12027664488512367419458) (lf 9150666042126304673878) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1153045214564942040) (lf 74773770584072) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309873) (lf 107759119400992) (lf 3309873) (lf 3309873)))) (node (node (node (lf 109960827576452) (lf 3285391) (lf 999895880608301104) (lf 109960827576452)) (node (lf 4362477615) (lf 109963377180726) (lf 4362477615) (lf 4362477615)) (node (lf 7449731147) (lf 1130496975025029142) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 999876090070286348) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 125356808634426) (lf 1071964470836527172) (lf 12013756563)) (node (lf 16711622839) (lf 136351925076026) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151174) (lf 1130525564072607792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 82468069965846) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521677) (lf 2031736) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027620231119024) (lf 8043744298613848326220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321693) (lf 101164196823048) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 6494019610548032061466) (lf 3195149) (lf 3195149))) (node (node (lf 126455515504802) (lf 9150666010240467468316) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933703852101) (lf 136354475212896) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 1071978764487606304) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112710479093893) (lf 3539321) (lf 999903583229689918) (lf 112710479093893)) (node (lf 132504104607889) (lf 8486511180285328752694) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553310987325458780586000) (lf 1130511268944838682) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192058063) (lf 972858889278324756) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954848892909928580) (lf 119860189937736) (lf 111057654382666) (lf 954848892909928580)) (node (lf 105015911276699) (lf 8265123235300205346880) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348809) (lf 1130525565012131902) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956299961) (lf 7453277321781414592534) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6375612447) (lf 102265050841116) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 125358016593996) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 747672311913824264) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 855775192826560544) (lf 3162391) (lf 3162391))) (node (node (lf 102816082665643) (lf 9150449846254446313516) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 138002266234954) (lf 1663051) (lf 1663051)) (node (lf 65428391780423) (lf 6493947545257412608012) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342667) (lf 972878685722574886) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 7453277332776530870314) (lf 1335429)) (node (lf 11879686285) (lf 8412670155297269645356) (lf 11879686285) (lf 11879686285)) (node (lf 51132727140421) (lf 1130484879725854732) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121032807) (lf 828759097855049740) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187857) (lf 123155772080156) (lf 130854232637520) (lf 1187857)) (node (lf 1466517) (lf 7822338323837052616762) (lf 1466517) (lf 1466517)) (node (lf 8043744303020015894674) (lf 101166210785318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541484) (lf 7969849205141493235732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11732417495893667069982) (lf 9150539933640156676168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008925627905638600) (lf 138003205652568) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1941725) (lf 7453367393773962166294) (lf 1941725) (lf 1941725))) (node (node (lf 1335331) (lf 8855355975473992138780) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 125358553464916) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 1071957875511640072) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 118759604551712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 101166881767472) (lf 13221568645)) (node (lf 11879702699) (lf 7379535399074901999670) (lf 11879702699) (lf 11879702699)) (node (lf 990904631520952460) (lf 137998641659924) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 6644391979) (lf 7969849200743446724620) (lf 6644391979) (lf 6644391979))) (node (node (lf 1543675923) (lf 136350985551916) (lf 8191327250706466537534) (lf 1543675923)) (node (lf 105015642841239) (lf 8486484160886587736122) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573217428) (lf 1130514568553513002) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056371) (lf 693636808134836246) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952621714) (lf 131956428636256) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356260913) (lf 9150620998433449492552) (lf 35738356260913) (lf 35738356260913)) (node (lf 9224371956933029675210) (lf 666607516339306504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 101165404782618) (lf 3350935) (lf 3350935))) (node (node (lf 15369347205) (lf 8412697168098940895260) (lf 15369347205) (lf 15369347205)) (node (lf 12027736550504854511682) (lf 8855464095949909688410) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140752589668568) (lf 8191327221019652587528) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 6979895328) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109960827576452) (lf 3457393) (lf 909823888732012592) (lf 109960827576452)) (node (lf 7583703085) (lf 112162400469046) (lf 7583703085) (lf 7583703085)) (node (lf 14966972619) (lf 137998776188950) (lf 14966972619) (lf 14966972619)) (node (lf 16175177933) (lf 675621313334919188) (lf 16175177933) (lf 16175177933))) (node (node (lf 1243008891726479364) (lf 112163071557696) (lf 111057654333510) (lf 1243008891726479364)) (node (lf 1531963) (lf 8412634137495366893632) (lf 1531963) (lf 1531963)) (node (lf 135804653084887) (lf 16845832262) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 999881586956828694) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572230805) (lf 8043555121041219354652) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 117661435084876) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 909801896485847048) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 101165405372442) (lf 3326221) (lf 3326221))) (node (node (lf 3288653833) (lf 8855256905078282829868) (lf 3288653833) (lf 3288653833)) (node (lf 57729259970569) (lf 9150666049822886068324) (lf 57729259970569) (lf 57729259970569)) (node (lf 13134604257418382426180) (lf 7969660049559096819724) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195205) (lf 765703203097755686) (lf 3195205) (lf 3195205)))) (node (node (node (lf 918820095555379332) (lf 3391869) (lf 107764488208452) (lf 918820095555379332)) (node (lf 1080969475564880016) (lf 8855464076158700388406) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 101553901350691461164236816) (lf 1130525562596212762) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1080995317645164718) (lf 747678908983590932) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1252047979033059346) (lf 131954818023496) (lf 999917870841004112) (lf 1252047979033059346)) (node (lf 1126004372998078618) (lf 8855464081656258527296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526963769429) (lf 138001863278660) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200477880) (lf 792716004769005590) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 4228112407) (lf 8412580074508629049372) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692805) (lf 136353133035596) (lf 46734143692805) (lf 46734143692805)) (node (lf 105784551419033653416149022) (lf 8781415865796572561416) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 855777391849848864) (lf 3293463) (lf 3293463))) (node (node (lf 102266259734699) (lf 8043681230626878980140) (lf 102266259734699) (lf 102266259734699)) (node (lf 6107553867) (lf 1130488177992351752) (lf 6107553867) (lf 6107553867)) (node (lf 131407143526567) (lf 7969687071156861091852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 8191210143922015158310) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 101166479114282) (lf 1597603)) (node (lf 1062946280693907596) (lf 8265123224305089069100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928820162573) (lf 1130494775330652172) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584161893) (lf 7453277316283856453644) (lf 7584161893) (lf 7584161893))) (node (node (lf 5435957261) (lf 136349911810076) (lf 122058139566174) (lf 5435957261)) (node (lf 34638307680295) (lf 8486421110491804434490) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 137999849930790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753663541424) (lf 81369229738004) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 102815008792731) (lf 119861129461846) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 117661166649416) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117015867454554312) (lf 5460866824533992112136) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018049) (lf 999881586957139990) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 8043735265026314502172) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 136353669906516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332689952801) (lf 8191210127429340741640) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 909831583300042784) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1220741) (lf 3457381) (lf 7969849220534656024624) (lf 1220741)) (node (lf 11745452199) (lf 8264979114614571089974) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097415308) (lf 1130507970007253012) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941613) (lf 76971183226892) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 125356540198966) (lf 8781650082664010203198) (lf 1812127763)) (node (lf 135801968320663) (lf 8855446063959214129210) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1130534359763107882) (lf 1761367) (lf 1761367)) (node (lf 1126035161941164210) (lf 7010456384819777716246) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 33537319477275) (lf 131956697071716) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187619047702576) (lf 136352864600136) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224371956382669815962) (lf 828744803935240200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 909811792090497050) (lf 3383707) (lf 3383707))) (node (node (lf 3691307043) (lf 8412724189696705167388) (lf 3691307043) (lf 3691307043)) (node (lf 57729259987013) (lf 131956025983066) (lf 57729259987013) (lf 57729259987013)) (node (lf 827491) (lf 5534689831825006821388) (lf 827491) (lf 827491)) (node (lf 3309885) (lf 111057654333472) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9887797112474236461060) (lf 3506547) (lf 972874283515314224) (lf 9887797112474236461060)) (node (lf 7583703057) (lf 8855392018564662329398) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 137998776467478) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906480301) (lf 7010456383720266088468) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243039678521843716) (lf 123158187999296) (lf 130849266335814) (lf 1243039678521843716)) (node (lf 34638576115755) (lf 7896161332227578953792) (lf 34638576115755) (lf 34638576115755)) (node (lf 999917878962176150) (lf 138003608961118) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577650871) (lf 747680008495218710) (lf 16577650871) (lf 16577650871))) (node (node (lf 120956816408724) (lf 94568469331996) (lf 120956816408724) (lf 120956816408724)) (node (lf 5570617411) (lf 119860458373196) (lf 5570617411) (lf 5570617411)) (node (lf 15101305045) (lf 6272640657369000624136) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 84669375234074) (lf 3260687) (lf 3260687))) (node (node (lf 162734700625958) (lf 8412553061706957799468) (lf 162734700625958) (lf 162734700625958)) (node (lf 57730333745161) (lf 131956831289446) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 6493929530858903093260) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 8191147093527231856678) (lf 3211591) (lf 3211591)))) (node (node (node (lf 253969) (lf 3506557) (lf 12348686406) (lf 253969)) (node (lf 3691405347) (lf 131953610063926) (lf 3691405347) (lf 3691405347)) (node (lf 5704933395) (lf 138000118136864) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 7231916391796985692180) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 117661435084876) (lf 999917871512141912) (lf 118209782210711)) (node (lf 4094124077) (lf 126456722931776) (lf 4094124077) (lf 4094124077)) (node (lf 12691900407449987498056) (lf 138002265882694) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056411) (lf 101165136740374) (lf 2056411) (lf 2056411))) (node (node (lf 12819095707) (lf 105563585773596) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 117661971955796) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025195727) (lf 792708305905909768) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 882802288551657504) (lf 3244315) (lf 3244315))) (node (node (lf 33538393350187) (lf 109962706092076) (lf 33538393350187) (lf 33538393350187)) (node (lf 120410416455883) (lf 1130500272620437512) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857387704486) (lf 76970511826956) (lf 130857387704486) (lf 130857387704486)) (node (lf 3244369) (lf 909818389160575014) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 91266445082662) (lf 286725)) (node (lf 90673421238059478307651596) (lf 8486421102795223040044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119860459299010) (lf 1130514566271811592) (lf 119860459299010) (lf 119860459299010)) (node (lf 66527500755045) (lf 6494001588452941152268) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 102265050841116) (lf 111063023091786) (lf 1302673)) (node (lf 12550856883) (lf 8486367067296275890234) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 138002265882656) (lf 14295916739) (lf 14295916739)) (node (lf 62129454063665) (lf 792714905257377812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870386419851410) (lf 131955086458956) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11658630518499585654812) (lf 8412634141893413404744) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 136904298930391) (lf 138002265931850) (lf 136904298930391) (lf 136904298930391)) (node (lf 761917) (lf 855766397270605846) (lf 761917) (lf 761917))) (node (node (lf 999903581552459926) (lf 8855337961075482624028) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182403) (lf 8412724220483030745172) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099679) (lf 882806691161735176) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178785) (lf 999895880608120864) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 93465468338218) (lf 4630585349)) (node (lf 7449485359) (lf 8855464070661142249516) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871749) (lf 137998105100300) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121098345) (lf 101164465651724) (lf 8121098345) (lf 8121098345))) (node (node (lf 5436088337) (lf 112161729380396) (lf 104458973921342) (lf 5436088337)) (node (lf 105015777091751) (lf 8486457139288823463994) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530389) (lf 1130534359494672422) (lf 119311307530389) (lf 119311307530389)) (node (lf 13651122103079349665842) (lf 972858889278717972) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 102815008776339) (lf 136353804124246) (lf 102815008776339) (lf 102815008776339)) (node (lf 7084410014100092207262) (lf 9150593976835685220424) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12765570287955625001034) (lf 7010393326728413020168) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162371) (lf 82470352060438) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 123159664394326) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12986944727638820388896) (lf 882780300735184904) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 107756837699616) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4899086345) (lf 3391851) (lf 909823886718713904) (lf 4899086345)) (node (lf 16040583343) (lf 105565330604086) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 1130488178931875862) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 1071933684510752780) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 116560715481146) (lf 972885277557784644) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 126456320278586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 138000521019440) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 792716001010778134) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 1884262) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197744817) (lf 8855392030659290234956) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241869853) (lf 747672307484590088) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 1071941381091754010) (lf 3293449) (lf 3293449))) (node (node (lf 127005875298467) (lf 125354795368476) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745223) (lf 126458870415456) (lf 57730333745223) (lf 57730333745223)) (node (lf 15504007363) (lf 6493920523659648335884) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 118754235842592) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112710479126669) (lf 3449251) (lf 104465953243198) (lf 112710479126669)) (node (lf 106114751766673) (lf 8486484158687564480566) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 1130500273828397082) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 81368558338068) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670533) (lf 112163608428616) (lf 130849266532422) (lf 117108525670533)) (node (lf 11584834534455804051482) (lf 116561118134336) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287348821) (lf 1130514569895690302) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583256) (lf 7010555464011580047382) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846491) (lf 8043618171436002656284) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 123158993305676) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 747672310303211528) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 765703198936973344) (lf 3227925) (lf 3227925))) (node (node (lf 3959791659) (lf 8412580083304722071596) (lf 3959791659) (lf 3959791659)) (node (lf 118760746287240) (lf 138000118751274) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273252903) (lf 675616915288408076) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 101166210400294) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 999890383721447462) (lf 548899)) (node (lf 97318390292621) (lf 7896161321232462676012) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140427) (lf 137997836943368) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129454243913) (lf 8781397853597086302220) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695903) (lf 116558702215196) (lf 118759604551760) (lf 1695903)) (node (lf 12550824083) (lf 7822320309438543102010) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 138004682096672) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 855765297758978068) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738740763) (lf 119860995244116) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 7896161336625625464904) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762026697) (lf 138003608223824) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056413) (lf 8191210135125922136086) (lf 2056413) (lf 2056413))) (node (node (lf 87046201075363972919820304) (lf 8043699236229295472668) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 123159530176596) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708908190) (lf 972878683709308936) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 12348604448) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 882806693846089776) (lf 9463472261)) (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 1130534357749841932) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315480619) (lf 7231979437793722482700) (lf 7315480619) (lf 7315480619))) (node (node (lf 11879456905) (lf 123156845821996) (lf 999903577189777470) (lf 11879456905)) (node (lf 135802102669479) (lf 8265105217603160948794) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 1130507971483648042) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 972858890352525332) (lf 2023603) (lf 2023603))) (node (node (lf 981871590655615122) (lf 1785946) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864796144030826654) (lf 9150611991234194735176) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 6124985639985762959368) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 1071939182069088278) (lf 3227907) (lf 3227907))) (node (node (lf 1876131) (lf 8855401011470265925660) (lf 1876131) (lf 1876131)) (node (lf 12027736546106405347394) (lf 131955757547606) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 123709958095064) (lf 909801898499457032) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 111055641034784) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109960827576452) (lf 3309935) (lf 96764003139632) (lf 109960827576452)) (node (lf 7583703087) (lf 7822338321638029361206) (lf 7583703087) (lf 7583703087)) (node (lf 6375989319) (lf 1130500273559961622) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 1071933684510949388) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 131953878499386) (lf 111056043720774) (lf 14161240211)) (node (lf 136902151184567) (lf 109964048269376) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215151126) (lf 138000521297968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 909809593067241494) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 6862963500321660567580) (lf 33537050976269) (lf 33537050976269)) (node (lf 140750441922744) (lf 8265105227498765598796) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241820749) (lf 855758700152094728) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 7010555466210603302938) (lf 3244301) (lf 3244301))) (node (node (lf 126456052375714) (lf 131951865233436) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729796874309) (lf 8855473108646722584676) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304280644) (lf 666609715362562060) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 130849266532384) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112711552835717) (lf 3187075) (lf 104465953521726) (lf 112711552835717)) (node (lf 864788446912544912) (lf 8855446061760190873654) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901283135817486237712) (lf 137999044624410) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058031) (lf 81370840039444) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 123158724870216) (lf 8191327257303536304202) (lf 1237015)) (node (lf 105015911211163) (lf 119859653066816) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769431) (lf 138001460822078) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 792716003158392854) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2080595991) (lf 7822284264148849655836) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 126457528238156) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034767) (lf 8781397851398063046664) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 909818389160312864) (lf 3211543) (lf 3211543))) (node (node (lf 102815948431523) (lf 105564659515436) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 1130480481410842632) (lf 50032947060803) (lf 50032947060803)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 999900283486847014) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 792726999885283370) (lf 1597573)) (node (lf 15906250925) (lf 116559775957036) (lf 15906250925) (lf 15906250925)) (node (lf 59928820162629) (lf 1130485979237498892) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274569) (lf 7010555458514021908492) (lf 7047274569) (lf 7047274569))) (node (node (lf 1140957193) (lf 125354795368476) (lf 999917876880851032) (lf 1140957193)) (node (lf 1515669) (lf 8043699252721969889338) (lf 1515669) (lf 1515669)) (node (lf 1744981) (lf 138001058676774) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 855765300040679444) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10404369013426501156891) (lf 131955623329876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11732412989545260630046) (lf 116561655005256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117015867454570708) (lf 138003608305758) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140754267504860) (lf 882787995705966614) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 126458065109076) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690051153) (lf 7231979435594699227144) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408169) (lf 12348882976) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 1071957878195994672) (lf 10000375941)) (node (lf 11879702695) (lf 7527109351664846848054) (lf 11879702695) (lf 11879702695)) (node (lf 1062962225558880396) (lf 1130494775867523092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1630363545496207434) (lf 855760901994168332) (lf 1630363545496207434) (lf 1630363545496207434))) (node (node (lf 1812111379) (lf 1409068) (lf 972881980096708670) (lf 1812111379)) (node (lf 100617327796375) (lf 119859250413626) (lf 100617327796375) (lf 100617327796375)) (node (lf 972894631594852500) (lf 138000118448170) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859795) (lf 6125012669280108625942) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 35738356260897) (lf 126457259802696) (lf 35738356260897) (lf 35738356260897)) (node (lf 9224371956933029675162) (lf 666607517010395144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 855768595756744730) (lf 3449251) (lf 3449251))) (node (node (lf 1876101) (lf 8855419025868775440412) (lf 1876101) (lf 1876101)) (node (lf 1646665) (lf 125358956118106) (lf 1646665) (lf 1646665)) (node (lf 140752589652184) (lf 972852293282758664) (lf 140752589652184) (lf 140752589652184)) (node (lf 3473723) (lf 130849266253856) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155085) (lf 3482023) (lf 972874282441506864) (lf 1155085)) (node (lf 62126769446957) (lf 8265096208204882935862) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 1130514567211335702) (lf 16040714443) (lf 16040714443)) (node (lf 16175177901) (lf 675621314945531924) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981046450943836164) (lf 116561118134336) (lf 1071967769371164742) (lf 10182981046450943836164)) (node (lf 34638710399019) (lf 8486421113790339317824) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610110881943) (lf 138002266783818) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 82470351667222) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 8412490002516081475612) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 8265123241897275113548) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 74772159660040) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 7969849208440028119066) (lf 3162383) (lf 3162383))) (node (node (lf 7046832167) (lf 100067101294636) (lf 7046832167) (lf 7046832167)) (node (lf 57730333810761) (lf 131956697071716) (lf 57730333810761) (lf 57730333810761)) (node (lf 13134604257418583777348) (lf 8191020978444014092300) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3227973) (lf 828759099599880230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 918828891648401540) (lf 3416479) (lf 999906881764573252) (lf 918828891648401540)) (node (lf 1080969475564863632) (lf 125356540198966) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728595) (lf 137999044902938) (lf 1728595) (lf 1728595)) (node (lf 131957436039342) (lf 6494019607249497178132) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1252047979033116695) (lf 136352864600136) (lf 118754235842640) (lf 1252047979033116695)) (node (lf 1126004372998013082) (lf 9150611986836148224064) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426865737) (lf 1130522266879852612) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315055288) (lf 8781442895090918227990) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8265105231896812109908) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393756454942) (lf 828759097586614280) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 93463857414176) (lf 3326231) (lf 3326231))) (node (node (lf 102266125508770) (lf 8265042159511796252716) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107521091) (lf 137997836353544) (lf 6107521091) (lf 6107521091)) (node (lf 135805726941351) (lf 792710503452639244) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 855775195645329446) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 106663500726404) (lf 3473755) (lf 7453340383171314171946) (lf 106663500726404)) (node (lf 1433647) (lf 8412697176895033917484) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1130496974353940492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738633) (lf 792710505600253964) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731785) (lf 1277980) (lf 1071978769453793374) (lf 2214731785)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 1130514568285077542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663525040) (lf 81370840350740) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372719) (lf 8265123239698251857992) (lf 106115691372719) (lf 106115691372719)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 17248952545) (lf 82470351978518) (lf 17248952545) (lf 17248952545))) (node (node (lf 1859747) (lf 8265096193911231774748) (lf 1859747) (lf 1859747)) (node (lf 7822338331541218279556) (lf 8855419057754612645974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332555735073) (lf 855758702970912776) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260715) (lf 104458973855776) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 8191210149419573297200) (lf 13221666949)) (node (lf 12819226795) (lf 8486340043499488362550) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 137998641971220) (lf 1695823) (lf 1695823)) (node (lf 925805) (lf 76972793839628) (lf 925805) (lf 925805))) (node (node (lf 10134659219) (lf 131953610063926) (lf 107757508804676) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9150593969139103825978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 138001058758704) (lf 52232775721031) (lf 52232775721031)) (node (lf 991349) (lf 693636811356061718) (lf 991349) (lf 991349))) (node (node (lf 15944730714125) (lf 136354743648356) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047702560) (lf 8043735291414593568844) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810525) (lf 675614717875765256) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 84667764310042) (lf 3178761) (lf 3178761))) (node (node (lf 3691372583) (lf 8855446047466539712540) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 136354072559706) (lf 40136939708425) (lf 40136939708425)) (node (lf 843875) (lf 5682263784414951669772) (lf 843875) (lf 843875)) (node (lf 3244351) (lf 118753162035232) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9887797121270329483268) (lf 3252619) (lf 999895881279586352) (lf 9887797121270329483268)) (node (lf 91882494649641645491191824) (lf 116560447045686) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750412361) (lf 1130534358420930582) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994217999302828) (lf 693635711173345300) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10537312403) (lf 125357211287616) (lf 999917870841004102) (lf 10537312403)) (node (lf 34638576115739) (lf 8043735284817523802176) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108004270019068054) (lf 16845832296) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1117028512710705334) (lf 7010528442413815775254) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120956816408716) (lf 7527091322972686172188) (lf 120956816408716) (lf 120956816408716)) (node (lf 6644359235) (lf 8412724216084984234060) (lf 6644359235) (lf 6644359235)) (node (lf 15101305037) (lf 828753600028393480) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 972862187813601306) (lf 3293455) (lf 3293455))) (node (node (lf 162734700544008) (lf 8486340038001930223660) (lf 162734700544008) (lf 162734700544008)) (node (lf 119310502109321) (lf 136354877866086) (lf 119310502109321) (lf 119310502109321)) (node (lf 129757741859012) (lf 828744804203675660) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227975) (lf 792724800862027814) (lf 3227975) (lf 3227975)))) (node (node (node (lf 647185) (lf 3539325) (lf 118759604551750) (lf 647185)) (node (lf 1499315) (lf 136351656640566) (lf 1499315) (lf 1499315)) (node (lf 6107619411) (lf 138000520839200) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913489) (lf 792714902975676436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100066162565266) (lf 119860458373196) (lf 1071975465952804952) (lf 100066162565266)) (node (lf 4094124061) (lf 9150666030031676768320) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509781) (lf 16844980294) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056379) (lf 972878684648833046) (lf 2056379) (lf 2056379))) (node (node (lf 14966579355) (lf 7527172387765978988572) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 8265123246295321624660) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195679) (lf 7969786148149640167432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 96761721258016) (lf 3277083) (lf 3277083))) (node (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300482) (lf 138001058430984) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135255434215590) (lf 909804095509102604) (lf 135255434215590) (lf 135255434215590)) (node (lf 3260753) (lf 91266445000742) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 1071947978161913894) (lf 548869)) (node (lf 11068532865973856059404) (lf 8855355984270085161004) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119860593516738) (lf 137997836746760) (lf 119860593516738) (lf 119860593516738)) (node (lf 57731273498697) (lf 828753600296828940) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433745) (lf 105563585773596) (lf 972888582535184458) (lf 1433745)) (node (lf 12282388643) (lf 8855301948771138011194) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 16844980256) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992464) (lf 8781442893991406600212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 136353133035596) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8486421118188385828936) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 1130525565817438282) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711431637323710524) (lf 7453340372176197894166) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 53330676293661) (lf 9150485866255372320796) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 8486511196778003169364) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926708973774) (lf 101164197134344) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 96764002959392) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 972870984980430890) (lf 1409392645)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 1130514566540247052) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161865) (lf 972878683977744396) (lf 7584161865) (lf 7584161865))) (node (node (lf 5436219409) (lf 116559775957036) (lf 104460584534078) (lf 5436219409)) (node (lf 105015777091735) (lf 8855392020763685584954) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 792727000757698602) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056439) (lf 81370840432660) (lf 2056439) (lf 2056439))) (node (node (lf 120407194820755) (lf 1753174) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144299327662) (lf 123158724870216) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12765570287955625000986) (lf 630578721601978376) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3187075) (lf 1071939182068891670) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 8043744272225569259548) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 8855464093750886432854) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025212121) (lf 74772159971336) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457325) (lf 909834881834975264) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188989885118226436) (lf 3441003) (lf 96762392526896) (lf 1188989885118226436)) (node (lf 1450033) (lf 7527172402059630149686) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 137998775877654) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 8191327223218675843084) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 119859250413626) (lf 107759119499332) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9150666026733141884986) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 1130514568956166192) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147479) (lf 101165136347158) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521685) (lf 136355548954736) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197695665) (lf 9150539935839179931724) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321749) (lf 765686706262507528) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 828753601236353050) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 9150620974244193681436) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 9150666047623862812768) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 828743704692031500) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 1071975465952673824) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 104465953325118) (lf 112711552868493)) (node (lf 132504104607917) (lf 8855419040162426601526) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418129) (lf 138001058578458) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927759) (lf 909808493555613716) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295474325) (lf 116561655005256) (lf 972888576092667978) (lf 14295474325)) (node (lf 11584825526706189451290) (lf 8265105220901695832128) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48934106603593) (lf 138001460625470) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988130267224) (lf 7231916392896497319958) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214846487) (lf 8412553052910864777244) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8855464088253328293964) (lf 15235375299) (lf 15235375299)) (node (lf 8265136760400524181660) (lf 7969741112153366380552) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277077) (lf 792724797103849504) (lf 3277077) (lf 3277077))) (node (node (lf 3959808043) (lf 8486367059599694495788) (lf 3959808043) (lf 3959808043)) (node (lf 14497161352) (lf 138000521404464) (lf 14497161352) (lf 14497161352)) (node (lf 61029808365639) (lf 7969669056758351577100) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195211) (lf 909828290939273254) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1161964990027153412) (lf 3490135) (lf 1071947978162110502) (lf 1161964990027153412)) (node (lf 11611234445) (lf 8043735273822407524396) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921869) (lf 1130534357481406472) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161895) (lf 6494019602851450667020) (lf 7584161895) (lf 7584161895))) (node (node (lf 1695919) (lf 117658213859356) (lf 122058139484240) (lf 1695919)) (node (lf 1515699) (lf 8486403096093294919738) (lf 1515699) (lf 1515699)) (node (lf 14698569923) (lf 1130496976098770982) (lf 14698569923) (lf 14698569923)) (node (lf 132507192107185) (lf 7453340371076686266388) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738707987) (lf 123159530176596) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 8265096218100487585864) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930377) (lf 16845176912) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 855766399552307222) (lf 2105581) (lf 2105581))) (node (node (lf 10625756967207516225552) (lf 8265060165114212745244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111478853765) (lf 8855464092651374805076) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926440472734) (lf 999900281473581064) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227943) (lf 111063023042592) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 101166881570864) (lf 10000343173)) (node (lf 7449468967) (lf 131952938975276) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 1130485979774369812) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449894955) (lf 7453340366678639755276) (lf 7449894955) (lf 7449894955))) (node (node (lf 96766755176584) (lf 125355869110316) (lf 104460584615998) (lf 96766755176584)) (node (lf 135802102669463) (lf 117660227125306) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 1130511270018580522) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056419) (lf 999880488116797460) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952629915) (lf 125359358771296) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 860289795624386718) (lf 125357748158536) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245066907) (lf 6493920521460625080328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 747682203089240090) (lf 3252619) (lf 3252619))) (node (node (lf 1417349) (lf 117658213859356) (lf 1417349) (lf 1417349)) (node (lf 12027736550504451858498) (lf 8855446081551400173658) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1153045214564942040) (lf 972852292208951304) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 5369282592) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13422895236) (lf 3408241) (lf 1071953475719970864) (lf 13422895236)) (node (lf 62126769446959) (lf 8265060179407863906358) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 138001058545686) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 6493929535256949604372) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 1523770) (lf 972888576092618822) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 7896125303430559924288) (lf 16711688377) (lf 16711688377)) (node (lf 122610110882003) (lf 1130534360165761072) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 82468741054486) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 7084324429206577840156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922736) (lf 8412679180088710447180) (lf 140750441922736) (lf 140750441922736)) (node (lf 6241820701) (lf 882780298318970888) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 7969786158045244817434) (lf 3260685) (lf 3260685))) (node (node (lf 126456052433063) (lf 136349911810076) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535120437257) (lf 9150621013826612281444) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604257418583777378) (lf 7453151215494289850380) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 1071961177267748926) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 123157516910646) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 101553901350691461298487312) (lf 1130514567479771162) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131957436235982) (lf 6494001592850987663380) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1252030385236402194) (lf 125357748158536) (lf 972888577166475338) (lf 1252030385236402194)) (node (lf 102816351084699) (lf 8486511185782886891584) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882121) (lf 1130534361105285182) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956054201) (lf 7969786155846221561878) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4228112411) (lf 8043645193033766928412) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 9150666036628746534988) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034719) (lf 6494019600652427411464) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227927) (lf 91266444738592) (lf 3227927) (lf 3227927))) (node (node (lf 837765199746654370) (lf 7822320301741961707564) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5167996995) (lf 1130484879457419272) (lf 5167996995) (lf 5167996995)) (node (lf 65427854647335) (lf 693631313126834188) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391821) (lf 101166210678822) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 8781442906086034505770) (lf 1335443)) (node (lf 130304007577741) (lf 8265105209906579554348) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1130488178260787212) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 7231916387398939181068) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 126454307012636) (lf 118759604682840) (lf 2214731789)) (node (lf 12349489300) (lf 8265060181606887161914) (lf 12349489300) (lf 12349489300)) (node (lf 51133264076821) (lf 1130507971215212582) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507124990128) (lf 882786896194338836) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10404369013426501148690) (lf 136353669906516) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691405495) (lf 8265105225299742343240) (lf 106115691405495) (lf 106115691405495)) (node (lf 1117012018962530504) (lf 1130534363252768862) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249018097) (lf 882787997316579350) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 112160655638556) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 9150666041026793046100) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 855758700689211400) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 882809985133166624) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155205) (lf 3391845) (lf 855780690921766960) (lf 1155205)) (node (lf 12819243183) (lf 7822257256844736544822) (lf 12819243183) (lf 12819243183)) (node (lf 1062970472097464460) (lf 1130496974890811412) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1630363545496207402) (lf 8781505939988143390732) (lf 1630363545496207402) (lf 1630363545496207402))) (node (node (lf 3422724115) (lf 105565330604086) (lf 8781623061066245931070) (lf 3422724115)) (node (lf 105015642742935) (lf 8412724206189379584058) (lf 105015642742935) (lf 105015642742935)) (node (lf 990909030104334484) (lf 1130525563669954602) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1859763) (lf 6493947550754970746902) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 1835104) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 9150666034429723279432) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224371956933029609626) (lf 666607518621007880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 882790193923620890) (lf 3482023) (lf 3482023))) (node (node (lf 125355869618308) (lf 9150566931048665137180) (lf 125355869618308) (lf 125355869618308)) (node (lf 44535120453701) (lf 8855473103149164445786) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859683) (lf 999873891047030792) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 111056043720736) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42334217805837) (lf 3359091) (lf 96764003221552) (lf 42334217805837)) (node (lf 4362477585) (lf 8412670160794827784246) (lf 4362477585) (lf 4362477585)) (node (lf 16040845519) (lf 137998776270870) (lf 16040845519) (lf 16040845519)) (node (lf 15906676941) (lf 693635708623208468) (lf 15906676941) (lf 15906676941))) (node (node (lf 1243039678521843730) (lf 117660629778496) (lf 118753162035270) (lf 1243039678521843730)) (node (lf 34638710399003) (lf 9150503900445091135552) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804250415255) (lf 16845832272) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 1071939182068498454) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 8855211860285916020764) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 8412697194487219961932) (lf 5033730115) (lf 5033730115)) (node (lf 14832853197) (lf 74773770272776) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 8191210137324945391642) (lf 3211535) (lf 3211535))) (node (node (lf 7046750217) (lf 7084387488397454164012) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852041) (lf 136354743648356) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676963) (lf 666609717644263436) (lf 15906676963) (lf 15906676963)) (node (lf 3342661) (lf 7010555472807673069606) (lf 3342661) (lf 3342661)))) (node (node (node (lf 918828892453732493) (lf 3441021) (lf 107764488405060) (lf 918828892453732493)) (node (lf 1466419) (lf 8855473083357955145782) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1130534358689366042) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317645164718) (lf 765693307493105684) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10256777044239291965458) (lf 1638472) (lf 122052770775120) (lf 10256777044239291965458)) (node (lf 1126002723126591642) (lf 125357211287616) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526963769417) (lf 1130525565414785092) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708208312) (lf 101165136658454) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6375858207) (lf 8855301932278463594524) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 8855401042256591503444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913148743045081579550) (lf 7010555456314998652936) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162395) (lf 101166881308704) (lf 3162395) (lf 3162395))) (node (node (lf 102266259726498) (lf 8486403088396713525292) (lf 102266259726498) (lf 102266259726498)) (node (lf 12175256455500821782594) (lf 1130494775062216712) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 135255904018658) (lf 101164465258508) (lf 135255904018658) (lf 135255904018658)) (node (lf 3178833) (lf 7969876236634862157862) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 7969849217236121141290) (lf 1089541)) (node (lf 3288719403) (lf 119858310889516) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114947084) (lf 1130500272888872972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121032805) (lf 7969786150348663422988) (lf 8121032805) (lf 8121032805))) (node (node (lf 3288473609) (lf 102266124582956) (lf 130854232637544) (lf 3288473609)) (node (lf 65425170161703) (lf 8043735281518988918842) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974708232082422267924) (lf 137999850012710) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 1071938082557181972) (lf 974947) (lf 974947))) (node (node (lf 102814874558611) (lf 125358687682646) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 8855419050058031251528) (lf 106115691372703) (lf 106115691372703)) (node (lf 52233044189211) (lf 630578716770140168) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248952513) (lf 909809593470238742) (lf 17248952513) (lf 17248952513))) (node (node (lf 11476983971) (lf 8412670146501176623132) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 119861129461846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 882780298453483528) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 972881979022753824) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3539301) (lf 855780693203468336) (lf 1613957)) (node (lf 16040452267) (lf 8855274924974350483510) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 1130514567077117972) (lf 5436465227) (lf 5436465227)) (node (lf 893029) (lf 1071933684510670860) (lf 893029) (lf 893029))) (node (node (lf 10403094675) (lf 1490998) (lf 972885277557702724) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 123157785346106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 855780694075883568) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 7969687076654419230742) (lf 958565) (lf 958565))) (node (node (lf 33537051025429) (lf 1867876) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441187618913386528) (lf 8265096220299510841420) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321755) (lf 693629111553441800) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 972862187813208090) (lf 3211529) (lf 3211529))) (node (node (lf 6912598055) (lf 9150593952646429409308) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852103) (lf 8855464099248444571744) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023779) (lf 666609712812425228) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 6979977248) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9887797121271134814221) (lf 3375481) (lf 8781650074967428808752) (lf 9887797121271134814221)) (node (lf 106114751783085) (lf 8043744286519220420662) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 137999044313114) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 693635711844433940) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 131954281152576) (lf 118754235842630) (lf 117108525670547)) (node (lf 34638576050203) (lf 8265096213702441074752) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568621101206) (lf 138004682702958) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2039929) (lf 7453250300183650320406) (lf 2039929) (lf 2039929))) (node (node (lf 990878240020267148) (lf 100066027552796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 8486511192379956658252) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 7010510420318724866056) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 84669375315994) (lf 3326223) (lf 3326223))) (node (node (lf 162734700625928) (lf 8855274919476792344620) (lf 162734700625928) (lf 162734700625928)) (node (lf 14497161412) (lf 136355548954736) (lf 14497161412) (lf 14497161412)) (node (lf 1892455) (lf 7010438364923710062604) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 8781442903887011250214) (lf 3260743) (lf 3260743)))) (node (node (node (lf 647199) (lf 3383707) (lf 122058139484230) (lf 647199)) (node (lf 1532083) (lf 7379562422871689527354) (lf 1532083) (lf 1532083)) (node (lf 5839151123) (lf 16845832224) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913457) (lf 7453277320681902964756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117658348609682) (lf 123158993305676) (lf 1071978764487688286) (lf 117658348609682)) (node (lf 4362575917) (lf 131954281152576) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764553) (lf 138003608223814) (lf 119311441764553) (lf 119311441764553)) (node (lf 958557) (lf 999900282413105174) (lf 958557) (lf 958557))) (node (node (lf 12819095703) (lf 7822320292945868685340) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 8412697198885266473044) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025162959) (lf 8191147077034557440008) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293467) (lf 909823886718533664) (lf 3293467) (lf 3293467))) (node (node (lf 33538124898317) (lf 8043699245025388494892) (lf 33538124898317) (lf 33538124898317)) (node (lf 981897982156300482) (lf 1130507969201946632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135255904018598) (lf 76971182915596) (lf 135255904018598) (lf 135255904018598)) (node (lf 3293521) (lf 909818391173873702) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286739) (lf 3473749) (lf 8191327237512327004198) (lf 286739)) (node (lf 11068532865974057410572) (lf 9150503889449974857772) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 7047274597) (lf 7010510422517748121612) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695889) (lf 109961632350236) (lf 111063023288394) (lf 1695889)) (node (lf 12282388627) (lf 9150449853951027707962) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 138003608223776) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992432) (lf 101165002522644) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50029725442067) (lf 1671244) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 9150503904843137646664) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622493385) (lf 138002266128458) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105595) (lf 855766397941694486) (lf 2105595) (lf 2105595))) (node (node (lf 10625612834976808796176) (lf 109961632350236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840344261) (lf 8855446078252865290324) (lf 125907840344261) (lf 125907840344261)) (node (lf 8265145767599913156766) (lf 909828288926007304) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244321) (lf 1071953475719790624) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 1071950177185366058) (lf 4630618117)) (node (lf 4228243499) (lf 8855473077860397006892) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849485) (lf 137998105182220) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121032777) (lf 101164465848332) (lf 8121032777) (lf 8121032777))) (node (node (lf 9731940489) (lf 117659287601196) (lf 909831583702794302) (lf 9731940489)) (node (lf 135802505339063) (lf 9150539925943575281722) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237829) (lf 1130500274902138922) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023651) (lf 1071938082557263892) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 123159932829786) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299327646) (lf 8486529204579442917448) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12765561280206010400794) (lf 5682263782215928414216) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195139) (lf 8191327228716233981974) (lf 3195139) (lf 3195139))) (node (node (lf 1417379) (lf 8265105201110486532124) (lf 1417379) (lf 1417379)) (node (lf 56630687899719) (lf 126458199326806) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490649) (lf 972852292208869384) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522861) (lf 107757508788256) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9664798852) (lf 3457387) (lf 972874282441424944) (lf 9664798852)) (node (lf 3288719405) (lf 9150485880549023481910) (lf 3288719405) (lf 3288719405)) (node (lf 6375989323) (lf 1130494776001740822) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 972854492306014220) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 123157785346106) (lf 972885278631592004) (lf 14161207443)) (node (lf 12953526455) (lf 131953878499386) (lf 12953526455) (lf 12953526455)) (node (lf 52232641372183) (lf 138000521101360) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 855766396733489174) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 1966192) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115624272048) (lf 116561923440716) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321741) (lf 792708304429383688) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 747682207518474266) (lf 3178765) (lf 3178765))) (node (node (lf 100067236438178) (lf 126454307012636) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729259986953) (lf 131956428636256) (lf 57729259986953) (lf 57729259986953)) (node (lf 1035953273856082082) (lf 7010429357724455305228) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 122052770775072) (lf 3440961) (lf 3440961)))) (node (node (node (lf 95118293049477) (lf 3506553) (lf 972881985465417790) (lf 95118293049477)) (node (lf 132503030833297) (lf 119858981978166) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 1130507970409906202) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143398363182) (lf 81369229426708) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408773) (lf 117661166649416) (lf 999910174259544138) (lf 14295408773)) (node (lf 105015911276715) (lf 117660629778496) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882133) (lf 1130522266477199422) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956299993) (lf 792716002487304214) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 4228128799) (lf 9150422815860589019164) (lf 4228128799) (lf 4228128799)) (node (lf 1017928978064244931) (lf 9150611993433217990732) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1826911) (lf 8191102041038283653128) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 101166210138144) (lf 3326229) (lf 3326229))) (node (node (lf 10994520702001000833058) (lf 8855301941074556616748) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 118760746287240) (lf 138001460928574) (lf 118760746287240) (lf 118760746287240)) (node (lf 56631493189671) (lf 675616916899020812) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244363) (lf 101166210482214) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 828759099868315690) (lf 1204357)) (node (lf 15906218155) (lf 8265096202707324796972) (lf 15906218155) (lf 15906218155)) (node (lf 42336231399437) (lf 666609718516678668) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755017) (lf 765688909446594572) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113261375897744) (lf 119857237147676) (lf 12348883024) (lf 113261375897744)) (node (lf 12416606357) (lf 109963645616186) (lf 12416606357) (lf 12416606357)) (node (lf 14698569875) (lf 1130500274633703462) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363505) (lf 855765298430066708) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11732417495893935505438) (lf 8486457146985404858440) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9150593986187843240136) (lf 138004682096720) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2105565) (lf 8781505945485701529622) (lf 2105565) (lf 2105565))) (node (node (lf 10625756967207516209168) (lf 8412634117704157593628) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125907571875973) (lf 9150611997831264501844) (lf 125907571875973) (lf 125907571875973)) (node (lf 1004422578034032798) (lf 101164197412872) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260711) (lf 12348686368) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122437) (lf 3490145) (lf 972878686393663536) (lf 1122437)) (node (lf 7449600047) (lf 136350985551916) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097464516) (lf 1130488178797658132) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449698347) (lf 855760900383555596) (lf 7449698347) (lf 7449698347))) (node (node (lf 1204243) (lf 131952938975276) (lf 1071961172301447230) (lf 1204243)) (node (lf 105015642841255) (lf 8265123232001670463546) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217476) (lf 138000118366250) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056403) (lf 1071938082557460500) (lf 2056403) (lf 2056403))) (node (node (lf 981886983818403986) (lf 126458870415456) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581121) (lf 8855473093253559795784) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 7010429355525432049672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 792718200034033690) (lf 3318163) (lf 3318163))) (node (node (lf 1876141) (lf 8265123215508996046876) (lf 1876141) (lf 1876141)) (node (lf 12027736550504854519879) (lf 123159932829786) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 140752589668572) (lf 74773770665992) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 118753161953312) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13422952585) (lf 3441009) (lf 7969903263730184568880) (lf 13422952585)) (node (lf 4362477613) (lf 8486421108292781178934) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 1130507970141470742) (lf 7449862223) (lf 7449862223)) (node (lf 16175177957) (lf 7010438369321756573716) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 109964048269376) (lf 999910174259494982) (lf 1220629)) (node (lf 136352328261814) (lf 8265060184905422045248) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748119) (lf 138001461477438) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 972859988789952534) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 7527046286976412385308) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441873584) (lf 8855401037858544992332) (lf 140750441873584) (lf 140750441873584)) (node (lf 6241755165) (lf 74771488571400) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 792718203792261146) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981531652258) (lf 7379517379178834346028) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 126459138850916) (lf 48933166948361) (lf 48933166948361)) (node (lf 13134604255219359170628) (lf 666609716033650700) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3178821) (lf 7453250308979743342630) (lf 3178821) (lf 3178821)))) (node (node (node (lf 774704907479523460) (lf 3375485) (lf 107764488126532) (lf 774704907479523460)) (node (lf 1080961229026328720) (lf 8486529194683838267446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461298454544) (lf 137999044706330) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131957436235950) (lf 828753600833699860) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1252047977422446610) (lf 126457259802696) (lf 1071967769371410506) (lf 1252047977422446610)) (node (lf 1126004372998078634) (lf 123158187999296) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287332425) (lf 138001863196740) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754200477912) (lf 8191147084731138834454) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 6375596059) (lf 8265006121918684200988) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 131955086458956) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393756520526) (lf 765686710423339016) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3277079) (lf 1071947978161569824) (lf 3277079) (lf 3277079))) (node (node (lf 95669055742114) (lf 7896107278036934131756) (lf 95669055742114) (lf 95669055742114)) (node (lf 6107537483) (lf 1130485978969063432) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798886) (lf 693631313797922828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 1071957877524906022) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 972878685991010346) (lf 1597587)) (node (lf 15906218125) (lf 117659287601196) (lf 15906218125) (lf 15906218125)) (node (lf 51132727140365) (lf 137998104789004) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454227529) (lf 792710504929165324) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473613) (lf 131951865233436) (lf 1071975470918910040) (lf 3288473613)) (node (lf 1499191) (lf 8412634134196832010298) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1130511269750145062) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731837104) (lf 909808493555925012) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 87421711769747) (lf 1736788) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405487) (lf 9150548940839411433544) (lf 106115691405487) (lf 106115691405487)) (node (lf 1117015867454570696) (lf 138004682096744) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018081) (lf 82468741365782) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400995) (lf 7896161312436369653788) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 131955623329876) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 855758701360300040) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522857) (lf 104458302767136) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 855780691592855600) (lf 13221601413)) (node (lf 16040468655) (lf 8043618185729653817398) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 1130500273425743892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630362445313294378) (lf 909804095509413900) (lf 1630362445313294378) (lf 1630362445313294378))) (node (node (lf 5570207763) (lf 109963377180726) (lf 999903577860980798) (lf 5570207763)) (node (lf 135802505322647) (lf 8486511182484352008250) (lf 135802505322647) (lf 135802505322647)) (node (lf 990910679573102740) (lf 138000118644778) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1728691) (lf 828747003898052630) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 126459138850916) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221944865) (lf 131954818023496) (lf 35738221944865) (lf 35738221944865)) (node (lf 9224362949183415074970) (lf 6124994647185017716744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 84667093221402) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 119857237147676) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 126458467762266) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913040483) (lf 1071931485487693832) (lf 6913040483) (lf 6913040483)) (node (lf 3195197) (lf 972888576092618784) (lf 3195197) (lf 3195197)))) (node (node (node (lf 9887652997286160605188) (lf 3473779) (lf 8191327243009885143088) (lf 9887652997286160605188)) (node (lf 7583834161) (lf 8486457137089800208438) (lf 7583834161) (lf 7583834161)) (node (lf 130856783569098) (lf 1130525562327777302) (lf 130856783569098) (lf 130856783569098)) (node (lf 15906676909) (lf 6493947549655459119124) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243039678052057092) (lf 119859653066816) (lf 6979977286) (lf 1243039678052057092)) (node (lf 33539064422427) (lf 112163071557696) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108007568621101266) (lf 138003206307928) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577781943) (lf 828753600967917590) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321998758028) (lf 9150359765465805717532) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 8855419052257054507084) (lf 5033746499) (lf 5033746499)) (node (lf 14832853149) (lf 1071931485487104008) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 909811792090808346) (lf 3244303) (lf 3244303))) (node (node (lf 7046832137) (lf 8043618180232095678508) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874249) (lf 9150666050922397696102) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369789637) (lf 8781316788803793485836) (lf 15369789637) (lf 15369789637)) (node (lf 3162439) (lf 792724798580326438) (lf 3162439) (lf 3162439)))) (node (node (node (lf 918828892453707908) (lf 3473789) (lf 1071964475802632260) (lf 918828892453707908)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 137999849668640) (lf 6107603027) (lf 6107603027)) (node (lf 131407076245678) (lf 7010555462912068419604) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 118209782145171) (lf 116561923440716) (lf 130849266532432) (lf 118209782145171)) (node (lf 4362575931) (lf 8855473088855513284672) (lf 4362575931) (lf 4362575931)) (node (lf 12691792317210438565960) (lf 1130534361507938372) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140754200232120) (lf 909828289865531414) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10671579287) (lf 9150449837458353291292) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 9150548947436481200212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195735) (lf 7231916385199915925512) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 855780690384781344) (lf 3195163) (lf 3195163))) (node (node (lf 1417261) (lf 8855337969871575646252) (lf 1417261) (lf 1417261)) (node (lf 113813212455107) (lf 1130496974085505032) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846502) (lf 855760899175350284) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211601) (lf 882796793409601574) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 872488965) (lf 3162463) (lf 909820588183830570) (lf 872488965)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939107644646129676) (lf 138001058463756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047258185) (lf 792710507210866700) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957257) (lf 105564659515436) (lf 882809985938522174) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 8265096210403906191418) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400518164) (lf 1130525563401519142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 909808493958610964) (lf 974931) (lf 974931))) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 9150566955237920948296) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909905947) (lf 6124949611188743929864) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 7969903249436533407766) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013854883) (lf 8855392004271011168284) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 8855446079352376918102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 882780299124572168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 999903577189629984) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3359079) (lf 7969876242132420296752) (lf 1122313)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 1130525562193559572) (lf 5436465223) (lf 5436465223)) (node (lf 893005) (lf 8191264172823892541452) (lf 893005) (lf 893005))) (node (node (lf 12013707411) (lf 105565599039546) (lf 107759119417412) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9150611983537613340730) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 1130507971886301232) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 693636812966674454) (lf 958549) (lf 958549))) (node (node (lf 33537051025421) (lf 131956831289446) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115691389105) (lf 8412670172889455689804) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869909) (lf 828747002958528520) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 999883785980084250) (lf 3227913) (lf 3227913))) (node (node (lf 6912663591) (lf 123155772080156) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874311) (lf 125359358771296) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 130849266335776) (lf 3309887) (lf 3309887)))) (node (node (node (lf 86321394720901) (lf 3408249) (lf 1071953475720249392) (lf 86321394720901)) (node (lf 132503030849709) (lf 8855401025763917086774) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 1130494776270176282) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211047) (lf 7969687075554907602964) (lf 7584211047) (lf 7584211047))) (node (node (lf 14295408787) (lf 136352327729216) (lf 122052770775110) (lf 14295408787)) (node (lf 32439015923739) (lf 8412670166292385923136) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553951382) (lf 1130511271360757822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466164312) (lf 765694407004733462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120956816359564) (lf 7084387479601361141788) (lf 120956816359564) (lf 120956816359564)) (node (lf 14161584323) (lf 8855446073854818779212) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 7231871349203642138632) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 8191327230915257237530) (lf 3178773) (lf 3178773))) (node (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 118760746287240) (lf 137999045009434) (lf 118760746287240) (lf 118760746287240)) (node (lf 61029942616135) (lf 7231799293808627335180) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 855785095410728998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 647215) (lf 94568469331996) (lf 12348883014) (lf 647215)) (node (lf 1466531) (lf 8043645209526441345082) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 138001460477984) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 792714903646765076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117659959222418) (lf 125358016593996) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362575901) (lf 136352327729216) (lf 4362575901) (lf 4362575901)) (node (lf 136903762043093) (lf 16845176902) (lf 136903762043093) (lf 136903762043093)) (node (lf 893021) (lf 101165136936982) (lf 893021) (lf 893021))) (node (node (lf 14966579351) (lf 8265042150715703230492) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 8855419056655101018196) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025162911) (lf 792708308187611144) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326235) (lf 96762392346656) (lf 3326235) (lf 3326235))) (node (node (lf 33538393350157) (lf 8265060173910305767468) (lf 33538393350157) (lf 33538393350157)) (node (lf 113263389532354) (lf 1130511267736879112) (lf 113263389532354) (lf 113263389532354)) (node (lf 1108016365720846502) (lf 972854491231813644) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 8781559997477323096102) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p42079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db4076523b815e02e48fb8c60997732ec19391b92436486491d8c1e8f531ea4040522da45a110c602523b83f648da91cc4c719a148de38487070d2e335433f8a2c9977486c65d521f805a011a90dc23f0546470a8dcc23f032a486c11f83270e0e1bec8fd91b902c206040be8179069e0c9414b921ea46b48c4040522fa45e0202919c85b0ed9487e65d91e7243d48c63b6885b0ead487e6268bfb04460274632921f017248be3ac916301d946e611f87070df646e2916c223244e3014040867f0f531d6c12d872f8e5e1ea2915c16b02de315a914c62f18a5489e052809d180948964358768a44702048ead1d50e75488626380f4a43f33642278080a4370a8c0e3477b90921dea8fdc7070df6020c8dc51f9865e061a8e6c6fb067e0a8c192472989ae03f2193c729239a0844666803523f60c9c8fc8ca2864f08fc0ca8327038d483e0b580eca3df08fc16051d983a23332394cc2b239a48646458095046a486c65c920f23de06040be81791a2a316c63a81370172473c8ec91fd0102089465181c7052e03b43b587290eee079408751efa39a486411a86fb23dd483e8e69219046a1bec90791efa3de0ca2907cc2b191600548fb8c75026e486c65c81951946089400c809523b21be4045818102fa101468a8c5b1a12473c05c8521241d48764368776a437473410492198e121bec10c9217847648528fdd1cd0e121bec04180850652098c8fd8219242b065c0fa51fba39a1bec04180850652098c66691c90e0e029c1a791fb1819484e43587d6a42310fc0b780810ea61d5c392872d0fea1f6c23485690751483e08880810eee21b43aa51cda39a3372906c783031147f605c91fca413028490451bb8e0e1bec8dd520b8df60ca4047832f087648260c39207810248168ea8782a4071bec37c812ca4031c1c37d8325065a08d41a751ff810609aa8fec7530eaa1d5c39287290e5a1e0c3bb876d031204442b480eea3f70a8c0e88ca2a3ef05e48da51cda3f647dc16391cd23d632e438586fb0652020c0bc826b199a07ec6158293006a056403751fba3ee0a8c65191cd23d632e40428235199a07ec615803523f3011c0e88c0ca3ef47348f58cb90e161bec19291c9065e0cfc6458ccd23b202840fd8c2b052600d40378c41008e04cc0ac8c0d02f246d401080af23eb061c06891f38f0a47b64368760a39b1bec8f691f319ba0b1c8e6832ca3e747b437d8329239b021411f82351946473466651f190fa21528f6c6af0d4a06040be8d1518b647b468051ef867e33728f6c4df098e285a8f5c6fb23bd47a63978790a3cf00ac023484390e6210a8f2c2a501f5478e3c880810e5e1d6a8f0c6fb0df2475a8efc23b03e1477600780150369476e1ed804ca3b3058437d86f902c6059463a8c5b23af030c09851d590d61d4a8e9c133026a04dc6208c2b23a300cc03751cf889634028e6c1d1181a472e0178046a3931bec8e3c083010a0cb28e2c23f238706540e351c185921bc28dfc23f237b06540e448518d0e1cd639a8850a377021405591b9869e0ca28dbc70b0d5e0e2c25751b58df61be4098432785463372192c32701120c928d9c6fb048619dc8d8c08b065146be1c291ad8abe12ba0d0c4ff0de5067e0cf81a10d7146ae0318438a327464c3d744c98d920e9c26451a984f60a528cec181233a0ca23e4c6d305921bca39bc82f0e6e1f2419d51a78e2a1bba3e1d15d00351ce639c87c29057168435f84751056201424d51a5832e00d40da51a388fe13fc8cf51a188fe15848cfc0e509611eae43e87aaa33b02342c646e38d761b8a8cdc5550e2520164318804a33300e40da47b5903a20c43da51979002205643e8814a32b20548c9c87d10b946462ae815aa31f1bec17882f3051207ba8c6c26904c2023a8c5c015002e171a8c4c56300c6056a8c3c1a5047a07ba8c2c6ad226107b611d81ec8e671c1443a8733106e17328c1c23903dd46062af8655072210ba8bfc5090e2e1bba8bec86110c620aa8bdc5db0e2212ba8bcc00f002e0e6a8bbc2f105ea45d60cb9173847607ba8b8c0ab008d45be5a2861d167d45ae8b58dad077e369a8b6c7170ded45ae8b38daf0786369217ac6fb05e945a604180870b15459e1e983bd1b5145963ee916390921dba8b0c6bd22bf174c382883710c621d28aec19903361ae28adc45108094566348869b22af08dc8aac455011d454e0608490a2a3156c21a514f8e321bda8a6c6cf0de9452e21e846ca2930f6c024481f90d6207a8a3c0bb01d145162ad8438a287143437b51418cb21c4a89fc0ab009544f6234913b8fae137643587f489b3137435484d8a2731c1c38585b28b13300c2908c088b0b16240458584a26f12242459132a26b1c1419c887110e61f12899c1b30356006a898c5630e2544be2a083ef0c7e44b62918705102a44ae43e886ea25306740f651278d761b842e6912590be20d64398834a247150432691218402447e38287a510a621da88ec6af2237196488cc55b0e25445e2a0911587de149a889c53d0a494446065812aa21f1acc35485fb0bea2e7e12081c696eb2dd45c384e7173d2dd627584f116e9443635d86c70dc5442e17f830113cd25564ba82fd12a9442624184850035441e13b830705ee0b82882c53d0ad211ec29151038c8a151c20d510184a6191c10050ff837e076236fc6bb0dbd) (q (ReplayFast.packedGroup 6 0x113c8e75345811207549a08c2d23c205e435886a5036e0b140bd816101164d1499a8849269205ec64493471a254d2637c8a66a68f1e243b781610df21bec07680f3015e15a4097813303114d16385870726864c9465a8cb30b5e16645365343a64a31e29a0c09b013e321299dc1610df21bec0768187015e4cea616c179185a0a6c0ea8ceaa40b0204902818c985b05e48f08c2d267f07449624c2da3c247e4609801f02f6315c99e8179189e08ac622809b02c20224040875510da1c9c3a9886b0f061d1c04186f90df606e41f6812f0266061c02b832f03ee09aa1f6d1e1188a022c37c8017015e02f4202800d185a314c1f6814100b147e68f0817b18ae4cf40bc8c4f0456311404d816101021d4c4358783253a47e4934533d8896314299dc133025d4ce62238080a58b32fc14d8c4aa3f304cc8f08161188a47e49625335844a064c3ac878f010207042ee86650cee4cd299bc16524061be437d8131017a1c2c0af80a9015e04cc112819301da1da43b7886b10921e0c3ac878f031202040e085910df210ec332808f0b1608dc99ad1cf1a294cce37d823525654cc608792fd265f48cc3bc532d81760a523cec8250f394cae37d9215194d4ca615292c6a64f08dc33b5321a64231d2992c19726094c8e0bf84d301f94c8616e8cb8a63f101466247d390b61f4a3f0c7c10fc14c7637d820b03e14c6e1498c92a4cb499404053198eaa020298bc08108de13743a95315846e1a42989c021013604d402287618ec20342988c09b18ed4c3e05980b118be4784623530d994e0b7465f530b815209aa984c37d22654c1e0998137183f49a460f53058df64baa981c2dd021d4c060498057008a4bfe396874aa5fb02e407652fb85ba079a97cc53d08f615a429252f78df605e497ac23506514b3e9678080a5e719a438387090d214bc638586f90df608cc1358083015204b4977d1b5017a057a976c2fd049e0cf2975c23103e94ba637d92dc8f6321cc3d852e7813605940c380ed25cb48cc3c352e3858e0afa970c7ff0f821d423a7c79d104a1d3a96fc0a9042209aa934c0a9042249a2398c7310ffd4b760ce823903e94b6e11981c6a5b31b8496bc70510be21cc438479590a61e5296ac3c123ab02048ea8044a5a7003c01592d182be04ba967c8490eb14b36041921ea5971c2c38385aea59308cc8e152c58e16022404192c504d54b1e37d833f06494a36358928ca58b08440af52c38e4a323a40bc873102d4b0612b833890c3218c43052bf8eb6020295ecc6723c2313a95dd1e118c9200e4398802a573101467152b783ea32aa3d7c33f18c91ce619c87390f5d4ad638387090d2d4ac637d92b0a56705e419652b183e607c400a808923694abe3019126a3c305dc8f0529d8df21bec94e4c398df21bec00f8021184230e494ec0bd029e04ba3b0c76110da1cf2946d2a1052948de630862f18d9095612a8327251a48da8ddc083237548de122923684ab4a34122824304aa324c0e8929d17f516262c48bf0a473118c1f78d0284ab1bec1218255065a4a3415a82450d4a1abc95684df189a336491c8a16a55b1c1c38484552529095694682450e0e1bec0b0817902fa06041a78325052e27ac6688cd90896092412a8c4d18ca131c955c0b924f94a9e10e821f19194a4e22a858aa47732d4657923b244305cc910528d848a4a4c392928d05264a9a954c44b19314a9e121870b02b24a9c15191c9038e00440378c2f12b14a9e385815918ee317c619813510fd4a9637d817d054a0cb2946c2450e4a090c37d817925194a8e0539262a54302f48fb529f81064742617d29f185e304409a8c14985f050409b8c2ea53f30c462e813b182d4a4e94992890486091494ec02f25371c1c3848047010e4a5634d8672a3cb05f48f25293a52647dc0e8929517e14a661498beca52f19bc33b867908761ea294ac70b0df21bec454889d021221fc1498158a5271ac4357929302fa05e414980cca5274a2412186fb25194a46641816518a54a36946832ca4eb49d4621816318894a3e0b08c7902c6059463091e118914a261229289005e4a2437d8047010602148e4928d858e0ca2945c08723954a2639281d103a6302a943c1930bd60702942c85b0f1949e60768c48a4d71e1c396c85b0e7d1c961938cbb0df61c940be82a5065a023411d8c8d01f61be400b840525051c9665d926b188e1c940b28c768e4b32ec623832724fe088c04087530eae1c9439687830eda31dc93c86fb0df203b4077829709720c94197818d0b22161464f84c719314a0e3178c9aa42f1bec90b5281814e011a93fc443193949f6040923101e949e605780b924f149ee37c84b9098e163c64f5279a3ee317a93bc08b065949d60b2816b18b949ce64d92718bd633e2937c86d0e9149b662f85eb18d549ae0528c9ca2571a8c382912b10a947c62e686a323e220ca934c03500dd499e0b1813701020164932c75310d61d1a931c02b00dd498637d8ac2a4bf012492ec70b005600b40ae525b8892113467c52598fc21cc604087310eb9495e39692558eae0202929c08107561d5c928c85b0fb5493e10681f0a49b11442c7524b998649262f583570761491e38386fb0d621a94160834f064949161ab84c70761490e2f583aaa48300540fa523f847607d28dcc44d198532ee8dc921923d6486c65d8ca8a47b) (ReplayFast.packedGroup 6 0x4cc09b88490cca1d643c78c3f067e307a1d2cc2d07da0e9461981d114ca319c65f80b925ce04cc09b9269184129960b083a5186630b404487070df608ac0ea8a6503e24a7c05c92fd25ce1db4099813710b619943dd834d061a0b749348c1aa53f0fb46394a6598660e940e880eb0d621a941628c2d07da022c04486ad14ca318c33282650ce631d493685ff14ed29960b0809b0456022c04486f90e0e02e497e92e70ede1db4424885b0cca1d643dd834d04ca0204186867305ba04243cd866114c930ce1d280eb07da060c616816118be325405c92fd256e4b9c3b68c19026604d442d8c330f764a7c1068c8d044e4c4616e830c874b03ac1f68183185a0e9462f8c95262204d498d8c32a6230fb462f809b02c2022437d873f05ba4d7295bc3ed18be30b404d816101121bec09b81870e7e1e2416e8849191a1d340f881f7003e015a39fc0b926be043a1d2c0eb07da060c04d816101121c2c37c87070536319c05c92b7026605640ad9311030e00cc1a687870f124c7442d884919561cfc3b687590ff608940778081097216142c8933f008a0e94670533f810602240118cdf042201cc1378407084a19e4672914b19c54ade14d92b701d64d8c99f4c2d81d61bec1978c2d052e0c949a3829b26224d8c95b933fa6ce007c6109269267d4d9e1f68c670172026c04586f9008a1cec4358723001a0d442028ce306ae338295bc0890df606440c992b6a6c733941e08ce0a6231c2c1f6815b0df60a5c19280eb03a24c44962535f8df21de43bb885b10da1db43c280ef03124d3e25c85910b094d1e19786fb185a0a5c1928c95266b0c1c4664c2d865e026c1f68161185a199462f92fd0ed21dbc43588490e8e1d6499a808107da317c197809b010602241248c8f24d209ac60c81f7261b007c98653358116022435686a524fe328c998c5fb0ced19961f68665261f0754639466582c2074404d92fd0ede21243ac878f187e19940ea9325196d4c3609b80568f374c9465c466582c24bf43b788490f361e3c3ac809b0116020c0448193044a02040e085dd04d619dc0fb81e7266a199416e818119d930fe0b0808b01124cac0c98225010207048dc85dd0cee3332616c32f185a1c2c1f6815b02c24c3c97e81d10eda216c3bc80b90266022461f8111021e1484988932b1992077c0c0930ca623022496f530f87da02240e892a8987f1c2c1f6815b026603ac0b0808903a24aa461f80b926614aa696f8c62987f1c2c1f6815b02b202240e88c3f25be331261fc08b01121be437d840100da4b7c0f88293248e4c32616c70b07da056c099809b02c2022c37c8c5f01724bf43b4876f0eda21ac424885b0e761d643bc810f022230b464d8401084a326464e8c97078230c60118044985b05842908c9f0302325418483f101010fb60b080890df21ac435286fb23c205e40bd83ed185a4d7c61882c52622325464f8c7726b64aa464692b103ea07dc00a812f026630fc19a9349191e4d1c98e884918321d3402b4c3fa6b64c440c392e70f124c3c4248c330e9a4a7402b8c18986330fc9ac8c3f185a05ec8f08c3125d231e438586a50e0e1abc2d78cb309be32bc2cc84c7174530c69a0935f185a05e40b08c31000230e499dc0ed044e48d2618d341187e4d7c616817902c2022c04486f90df630c40978015002e02bc20280ed0ede21243ac87dd0102089c0e48ce30bba49146704c31807e4d8c9a7817926c64d940998c3f26be058404087591862212499d87bd03f6078c1898cbea6cb089c10e8cbea6c730fc616817b02f247840b0870b0d4a1c1c37d86af26c64d046188081044e079463f85af19ca137c6708aab8b32131c5554c31a6be30b40b086f90eae1d6442d88490eda03b40588c31268e24aa618cc17253a30c29b1c13302f21c2c383805302be4cec0fb92f126c30a4c1a5533b812630fc9af8c2d02f2058402b874b0e92216c436876d0eaa03cc04084c7044e338261fd2e926be30b40bd817902c2020c04486f90df633a46438cb50136089c9b080810ea61d5c435885b0e8e1e0c3b6933b01da0cbc19a80af000202c4664812f187e09ac099929d03ee015c614536182f633f421f8d0aa6bf0fb40bd829726be4cf464f535f87da022437d935325524d7690a8c8ca5530fb49ad92a902f232549888161044e02043a9886b0e76328402283d719394d6e00f802118324a7461953598882112c67d5357845e32e29aac4c715594d4e14b933d8112470a616d1e1267a0a5c62c8c2d03ae312a9a8c3bb07554d162ee81c8a67b47840bd8c57267a05e462783ed188e4ba46248227188a026c0b080810eb221243de934518960cd41885345a3c205ec62b933d02f2313c1f68c4725d231241138c4501360584040875b104a212c3ac88490f7a1d4c43587f5011602240ca81c90bba4d1462d867318b219e46288c55078e4d362cc846ea68b058404180890cce47e61888679065e09c2616d1e107da4b2462343ed82f605e48f081610df21ac435286fb036e0b146169345188a313c62b809b04564cf49a691f90102304c3a98755003e21ac43687470e4e4c94624819307da04bc099805703c628fa9a6d1e1268a07446255345807e4d149a6934f8136489c63d534da68a30b48f081790d621a940db82c502f60584045808903a2332463d932b266a21249a39348a697))) (q (ReplayFast.packedGroup 6 0x6040bf8401080a32146728c5506ba0b7421c873f026649a2626c08b011219cc33c86770bba06e497481610df231348e78cb71a1a089c1e0808126b21d5c235885b080e1f6c20083ab06ae341a8e7cc4d0116022433b85dd03724ba437c83c7239e4d741d5835106ae1014641535d82c21f6c42d87570102089c63c51cf811605840dc92e907da022433b85dd189a0f1c9ac86730cf21be49ae936308de16448e787db0fba216c42487570ede02041138c61196a05fc2c28c4909724d9e05c80eea39f1be41d783ab09720d5c2c291cea6c74d74626866107da06e497481611a1632cc637817f05ba315439f8133026e49a4613535d811605840dc92e907da022433b85dd189a0f1c9ac83050cc219cc33c856703064d3466a82a925914d6637c87f90ffe216c3e087db0eba0eac040835106ae089c2028cb0a67f3184637822718fb166498b4c4d8cc206e41f68c4d18ce47346324c4d8116022433b85dd02c231346758d0d02fa06041e08c5926b2344a626cc4d18fe19840dc91cd18f931361e3808b011219cc33c86770bba058437c8c4d0ace060499f8ce501724d741d587d70fba21ac42487f50ede11bc9a780eea6bb00140059366989b19840dc8c4d19d24ae68e68cd8989b0f1c04580890ce619e433b85dd02c24ae40be8c4d26b302e49ac52b981161be4672859908de1fe442d87db07560d441ab92b8989b19840dc83ed0306473462653498e5a1fe2330c1b907da058404580890cc2318c9a48cbf02fa060465d8c4b199219dc05c85dd1996330c1e3844b26b3131c0779353a2ca0eba9a4c661011602243838709269246e494a8ccca6a30b7400483f302294d260dc92e90cc2329c113816101021d6442487bd0eae216c3b683ed0cc2318c0dc8161011602249a48cc902fe312c05c935301d94d269748ca7044e0b7437c86fb15660c4c2908297198a1014923c019038d198604580890e0e1c2494a86608f770b7454446618cc2322c1f681b90cc232ec97483a518fe31e433287bb18b9473e04586f91a0a101467e835106ba491a3ddc2dd03720584040875910921ef49a983128ed3131c93e46618372022c044932b0ce632ec9a48661066a33b433e8cea8cc34cac0dc808b011219cc65d934925d20e948e78661032a06e497483ed264231d40b08089038e337414b82a9061a316c3b487baa47b216c91e466183724cf40b0866101021d6442487bd052e0c428e7c3ed037205846338ced0cc2473a9a4c1b925d2022c044932b0ce632ec1d28707069a2bf419a8ced2692110c2268cfaa6930cd41f68c67037205848e7c0810eae473c42d933d189e1db414b92fca68f496c68084451a114cfe674817f189d4cae38387090d354c7e3a98080a61b0cd416e89d4a39f333c154933c874b4d941108caa83730e940dc4c2d878211ba1d2c08b011219dc35686a50bf506e60dc817d074a307e60f822d045e325260fcca3045633b21d2d341037205f461680890df60e946518c8b19da345460f8cf7a42a32e260fc3ed18ea05848e780810eaa21b43cc87770116020c37c82dd0326079c0fb91d3021e044c00485211a1210042028d01080e0d7467b83bb2422343a1d2d341185a307c64f83a5089a33f21d2c3a5196a058404586f901021d5c42d87db0c5e34142028cfd06a20d742f59247a6a233d260fd341037205f40b086f90e0e113c986834d183e4c7c040875710b61f6c923932b18ee325464d933f191d4d0e19a8aeaa65702240e8932aa67f0cd42908aeaa63f0fb498d4c1fa61a0fb460f931b98be0744631530d889e4d041f6816101161be49869325246e0204202875724da31ac1a8835d10b631a43ed9350a61b307c9a1844f26820584040875710b61f6c60f92470eb22124411875310d61d1c04486fb2636148465881f1263a07dc9868c24a63705842b98599264a32ca983c6f9196214845db52478116022437c86fb080a00641a8835d03ea32b46469243195d307e9a086ad0d4a17fc60f52438bd64d4260fc08b0df206e40be844f02c202043ac88490f7a307c20283510eae216c3ed924718ee321464083c12485491e61681b90e0e1c2c2d786f9011605f4227816101021d6442487bd183e1004203875310d61fd437d924705ba2b0c55e8599256f33ec94fc5eb1939491e6728ce10b320f042344c1f82c2307c61f91fd8c5e338a61fc6f90df60b741878ab306260ccc290851f0a3a18b43148c9b17d230ce14e82992255307e3178c82837306e460f4c2d837205fc60fcc4703aa3162332c44d190106e633281b903aa3222532c0e509691da642d876d25f91cae37c86fb26920c1c55947258df22baa332c1b918ed0e9604481bb8df648520dccc2d074a06e40dd8665052e4b1c6494665985a0e940dc8181193e0fb462f809b02c24bf43b4886b0f0606342cc8c9c83770e9461681b901d6022c04487070e12323c92392950e4906e60c0809b07da058404586f90cca299460f87870f12216c424872b0eda1d6461981d1037606e46318cc901720204006844706a24c7a619c09b02c2000407781d10376332404084c7088233ea60fca65013605840c6818103a233242cc8cc694cb199414b8181258e33641f68c65013605849929307195247f41129359010119961f681d114ca318c632833f0cc929960b081d1013602e497e92e70ede) (q (ReplayFast.packedGroup 6 0xb5416d86972456329a16dd2e926ae0c3c19787070e121a4413842d5a5d232cc1e0934b02de4d5c040875b104a212c3ac88490f7a1d5c42d87db0ea621ac3fa8cb917c60b6c16a93ad0bba17942f486a310ae214c42393af194e19fc235863f0c6d4ebe37c81cd03920a5c00c831108060cbc20382710cf211aa9d6c6670c760d6a97ec09d0126027c6598cc7263a309a67bc10d0df633dc90a92fca757007c02d536b9396197c4e352fd821a4d2c0b78305183e02043ad882510961d5c42d87db0d4a1ab42ff851d0a3e1bec6578be3191a17ac561866705b60b5431d8cb306b70f049ce83af06b64daa67bc6fb19ed30fe68486ad0d4a1bec9d64c33821a14849a5816f1a06027c619821b01021d6442487bd25fa32c461f8ce3047e08d49b14c3f8a42340c68487070e121bec16e8c3f04664eaa61fc521187e34229d6c5ff24e62b0a97ed2e904624d8a619c5211a06027c0868d090a3a147c9a5816f03061bec0dd8cb1045202043aa87570eb221b442d88490f321db43de8c3319ea338c196829725f933d616e8cf4a7571a5c662922b8cfe2b1a67acd030e161c1c37d85af26de320a619c1830df6326c6198ce319ea0ca2619cc9b032608a45f4816f05ba079c18783130c820bf43168c3299eb0744669833f198930fe0b782290a4230fc641410d8df2043491584530802101467e840706a20d7467a83bb1a164eac21f809f0ce619dc33c85dd08d644ec9ce522b821a48ac9d5c237048233240e88c9ea75310f41ab939d87820eaa915c10d1a0a342c67e93ab19d206ec65a93a9273a48aa9d4c6fb03060ca419683c1021a34141ab843d013e4eb41d585dd0cde19e49d4821d1992336619f8cd8a75310f4040875310d61fd49d453ad852e341421e809f0fb61f7442d88490eae1dbc0408225193e4bf615a92fd03714eae0868cfd07820d5c21e809f02da06ec65a822701021d4c3ab886b10b61fd43ed83ab0bba19bc33c93a987de11aa660c44b24ae1f6c1d583bb192e0744660539b880210142038351242104360868241046e086c04685210df24d8c2008405080e0d449cd53a782de027c2209211010233bc3a983cd10d64e963fa846aa7374e6c9d1cc9d27430744663539ba4224e5e64c938d83a2330a9b1ccc523f7074464d410d83061c2c37c87070e12043433991fb08024e342024cf1877633c28fdc10d0ce647ec29081830df6338c194918d2655043608691fb0a42114c67c939726c547ee0c1870b0df21c1c38493a523f54e361ae93a3011d47ee8fd8227273614840b7810d0372340c05c809f088202043a987550eae21ac436885b0fea1ddc3cc87db021e4e846818441010e33e41e09345271a079a986c1fb26194e6e08681830e161be4383870923f6089c9cd93a588a61004202808f0ce60d749d1d39908714e6e290816f1a06027c22080810ea61d5c435885b0fea1f6c9cd93a18ce619dc33c85dd19f24e7e220809f078211bc2b483aea7371484681809f02de1104040875710b61f6c3aa886d0f321ddc0c1808719f20f049a281e7271a043c057800927270ea425c80fca68b0644005819307564d1464d538d82661c2c38481f7271a01bc03a8037085d4e3638587090df610d4612805515354d560998087026a04dc61e91d1184947ee29091fb272a4e3465751fb8df64854658410d821204348fd93932736090c9aa8ce8a737315c0c186fb26aa33a41968329052e0cbc9738c86a7274e4c37c939f08a61004202840706a24e6c10d824319ca4844670539b8e124e6c9cfd3930a4247ec086810903061bec0dc8ce304860cb41948297065e4b9c64151fba3f64d546748243273b4a9466c53558df60b749aa8cb4a3f71bec9c9939d19c2090c0c18329254a14849cb8453011e19cc13491faa73b14849c986f9272e114c2008405080e0d449ce821b04864844672539d8e1214849cb939b8df2114c200870b080a0d7421c81830e0e19cc047939981521a6a9cbcce304864a9466953938df60b749c99355195d4e5637d823d03ea006437c845308094e4e16e938ca72308f4659538d8a42060c38586f90e121bec9c5845308021014203801906a20d7421c938d242232cc9c7c23d03e9484604f83c124214e3637d821b0442023c0fa80a9194d4e2e37d8cb126ab08f490a473f9a2a131c62d43ed8df64d520c1d34107da1cfc0c18c6aa71300140225387a39a32a29c2c6f90df60b74559535f991633b48e982dd03ee045400381e6a6071be449546618eba02020dccc570a42314a0c1c1830cc205fc0c0873f03724ba40b08c8118a24c0c05c935ea60731446578ce101724c0a9c1cd01088633ea9c0c43d1a1d4df69ab937c8cc304cc39f8661190204dc9348c2283074e0433081b907da060c8e6873f19a14e060dc92e90e7e32bc0be8ce126ff0b7437d88cca6fb32ac1148ceca6f7131c5ce5379852e0c4a9bbc4ab0a314dd62038400a6db31e409a8c348e7f1cfc9b65373878201129b8c40708d14dbe2cc8abca6db06e404486ad0d4a06542fa81c8a6d7131489553698bba07341358297065e0c329b1c6af0ace1a9426f86f90df62acc5568521098e314a9aed23718e94d6637c8521136d4d5e1139356a39f0a5c0e34c4d889a10fc687473f8cc206e497483ed02c2022c38586f90e1231342258445087e342c6598c6f1a06) (ReplayFast.packedGroup 6 0x4e540fa8c1f046202043ab885b0fb633dc9cb83a907620eec2f58c96a3f31be40c184510b161644202835d06a210042038caf195a4adc1dd87d710d61fd42348cb297cb2f9492d8be5045e05b408380810ea61d5c3ac886b10b621243fa87db0f7a490c9748cb1195e4ba437c8357256e47e46598ca70cfe0f04237934f07514ade0c186f90b1e12e41d483c1196547e6119835725d208bc37c808719660f049d483a90bba12e42c28591039a11bc14b91f8a4872f940839243264a4e5c117816d254b4d8c040875710b61f6c0c186f906ae493c0dd808d0b1e12e41d483c11939493e040875710b61f6c2f593a92741490e117816d01021d5c42d87db1962323465791d98bd64ea46594be5820e2f9465c92e919461e6c8ec4cb78782343a619c08d249d2f960c186f908aa162c2c88c3325d209043398caf248619e45f28cb70fae0f1c43587f508de32ca619c4550eb630cc92bcc8d03a2329a921cced19f2485e21e8cfa99db111421f8d02998308841158c8e98671c1c384823d25292f9637c818308aa163c25c938b06ae0ec41d485dd07824e4433b475b88aa0fae35686a5061f08dc99842d58172043614d927c820f043416a810719822f94674875b07d60c3a5f2cbe502da0b7468a8c331992342c66cc7070e121bec33f8697158d30ce6198d1519fa113411480810eae216c3ed878d19b21d6442487bd0466342c676939d0bba4de40e64ced84661be41a88405010e0b6a66ccd15045233f42268183193e064c2f581c1075e0a5c14d84b90202315a660c2d5196a4ba464f9325061d30ce67e83c11a15041e16a810717cb026c643435b84624c72083c10d05aa3454682810719d2485c1ad475b993e4ae465d43eb83061bec11a8cd90651041e08682d51a2a041c974835a820f043416a8d15020e0d6e3178cb4820f0b5464f810d1a2a11240b6822f0102041c187c1d11991041e3aa886d0e4e1d4c435874705aa1bec118931d03e207d461481f70322007c9d5805707d6041c00642d5a6820b540868c33061e4dfc42b8229269605bc04087530eae21ac42d87f50fb60d6c65d8ce10a3e33921adc10d269605bc16a8c33061e4dfc42b822901021d5c42d87db0ea621ac3fa835b17c21c2c38386fb26de147e37c83c10eb614761e086f917c90d6e0b782290a3a147c08482df05ae0d6c5f0cce5239a33521adc23301021d4c435878303064a94040875310d61fd43ab885b0fb608cc37c83c106b61d6e32f846f08d615a420383a906a2100a1adc3c101021d4c43587830eae216c3ed875b104a212c1ad93ad075e0cbc2b4818b17c12f969ce83af06a215a49b8840286b702043ab885b0fb61d4c43587f50df24e749cf83510cf21014189c08704e10c3e16a8c33021a0d6c1878313013a027c6728235198d0c4e0868c3305aa0d6c18788570df20234202835d06a2086c9a5816f01021d5c42d87db062608d49cb8cc10bd64b0a189c10d10ae338464a924319bd0c3e37c808d080a0d741a88401080e086c35286ad0bfe4d2c0b786fb05ba0c3c040809f19f6343c94f8ac2861f086c35286ad0bfe05bc37d875910921ef418783131586197c9d381bf19390c3e3ac88490f7a1a9435685ff061e328a1add34105aa0434676885704521a9435685ff269605bc040875710b61e3492b9397256e4d2c0b78857045202043ab885b0fb61d4c43587f50a3a147c37d936b0bd64e7c56181d10c760b7c16b8be506b54dae64a92c3a586324a92bc10d269605bc16a8ced10ae08a4040875710b61e343a9886b0fea1a9435685ff0e161c1c37d939b26d62b0c32f925726df32042d7936ea6d705bc11480810a3a147c08482df05ae4dac5f153af99c20ca4668c33f19a14e6e95b8cfaa6d71d4c435878303064dac952d2a50b3232025f1c1830df632545f18328a6d71d6c412884b0eae216c3c687db0452060c37d81930bd64eb40e08be7052e0cb295bc22903061bec64e8ce5032617ac196829703814a9637d8ce106520cbc0c58c8099db043435286ad0bfe0b540b786fb05ba089c6768ac3254a027c95b52a5a69602043a9875910d621243fa87bd254a0c4a97ec35d015210e2952c6fb0d4a1ab42ff8ac326964bf42f592a519394bf60df8c98a54b197c92bc5eb07824d3463b4ced99da48ee04f8d0e99db328c11386a50d5a17fc9a580810eb221243de830f8df62b0c0df831285ab060c35286fb0d5e0b5418792e9195e32ac11f832d06520a5c15a832f1892137c63c80b9098e4b9c0848aac861f0b541878ced047608c4908cc9503a232fa676c1bb061d2f8e19f8c9290af0c9c676430f85aa04349a5816f19723234655822d061e4bf492b8856861f043465c8c8d045a32bc61986f9011a1004202840706a20c3a42bc76d03061bec1968297247631249528ca885ab30cc37c82d5011a086c2008405080e0d445f192e910ad2f8e61986f905aa023420280190df62f8c118921103e548ae04e809f198d484608686a50df230cc35685ff080a0d742008cf70e161c1c38486fb08721a5c036936b02122b0c32f8ac699ef47646514be398661be416a808d080a0d4420084070436215e657830fa42232ca16acc33021a4bf467b92e9195e4ba49ab851d0a3e148437c8cb305aa021c9cd42d5a5d232cc9a5816f26ae02043ac88490f7a32e438387090df6)))) (q (q (ReplayFast.packedGroup 6 0x334442b844325d212e437d823319a60cb414b82b5258632bc6288229255533460c187070e121bec120867319c20ca4668869a99ab042c08381830e92334c9cb86f90b16163c38586b10d4a1c1c37d823506520cb42d9833f09a60b02669c10b061e338265bc0b902d62f86040923101dd0fee383870904864a52085c749061e2f8408583fb0eba32ec672475d8e0e1c2467b43fb82162f849d1410b97c21be408381830e92162c2c8858f09720c3c21f83c107f64ba45f18857197632ac65f82290cfe11bc3ff87c10eba02040858cd897c7090466a43fb878210fc5f086f9020e060c3a4858b0b22163c25c830f17c6215c6268cd30216020465b83fa99a71a9435685ff23b12f8e1e08cd5048648425f0c30f17c6334c5f052c3820a1bec0b1927518fe4a9615a832c99a72f8c11981830df2041c3a4858b19e24ba42c8858f09720c3c37d843f0782335442b8cd319c632c4196822919060a5c15a81632556314a669c749020e1be40c1858f0972162c2c883c1087e334a930c5010b6547f60548cee99ab10fc33986770cf217748fe4be38e920c3c08383eb10ae11345f1926119aa1f6c42d87570102058c6424cd5889a1be40c1858f097233541a88357253e49cc92183aea53f1be42025261845a327266ac44d0df2060c2c784b9253e0ec25f1c30f0e920fac42b844d0df2041c0c1858b0b22163c25c83c119aa0fec5f185eb254a08a4040816318ed2f8e3a481070df2060c2c784b90b16164418783eb10ae0f0466a83fb089a1a9435685ff17c64982952c6f90df649cc2f58405191a006497551fd875e44ec23743fb889a1be43a9875710d6216c3fa87db08d20ea41d7840706a20fec9394cd587820c3c3a483eb10ae113437c81070306162c2c8858f0972334e1ab83a90fae21ac3fa83ef08d12f8e0858081043608b45f14749861e041c22a874919c2334c6618cbb03a23262669c183011a1bec18793af0e930c3c08384550e9233946698cc71976074464e4cd38306023437d830f0e923394194833f19a91d26187810708aa215c228874919a64a9465d91fca54b041c22a8cd3061e215c3a484510c5e4d8a65bc75710b61f6c3a9886b0fea0f0437c835727520ea42f584b9191e161433f8cb699a70c3c083874908a202340c186fb254a338c194833f19a54a960838455061e33ce31788568e93041c22a830f0e9233cc9748cbb195533ce08384550e920c3c42b845108761ab435285ff24ae33cc08591d9a4c217ac66c8c8e99e74a94626c223045a323a3a4c30f0e924ba49c38caa8e930c3c083845510ae114421d86ad0d4a17fc3a492c3189a33cc1ad8c8d045a47649479258989b1c2c3848053081a10d462652c3a4e64982626c6fb15351d261878107087602340c186fb021231343a48cf306b632ac194833f195133ce9928c1a989b041c228932519611d2600f8357081a01643a5874910b621b43ed87f718990c3e9a0830e99df08cc0474c279a0618bc6874be5984e0d6c659430f820e060c37c830f08a2162c5f28cef19e633c467d87070e12110c67b8d0099e7041c2288c9927060fac9c64cef97ca1be40838183061e11442c587070e12113421f8d0f19de0904678929499df11441f593a299db0f141dd8cf297cb1be40838183061e11442c585910b1e12e4202835d06a210042038be5044e05b404087530eae21ac42d87f50fb633b46778cfb25730f342344cf18df210141ae84010e1208cc04780a9228933b66268cf107510c3e1878ced19f20fc4187525ba4d60632187cbe5061e496c956c62f19f1496e1878be5044e05b4040875310d61fd40838c2d1a024ab492d8cf8a55b1be40c1858b0b220904956823319f619cc33c846f07ae33fa92dc10717ca089c0b68c9907de340492d92b783a20754665525b846e496a16ac16d05a9496e040875310d61fd492d81d51a19496e37c8183185a162c2c8914b0cf219cc6804c2d88aa3402187cbe5044e05b4040875710b61f6c3aa886d05ba041c2b381830df20c3c3178be9185a163c25c924323f20ea2921c3c11a0547e63cc87770012002c1ac810f03ce150c1808629225930b65f2822702da02043aa886d0f320c3c3178c2d0cba1d5c42d87db05ba023468183c1268a079c0fb91f919b233128fcc087011a05b4040875910921ef43ab885b0fb61d54436877723f24da49ce51f98012043c9aa8c82996f16442374c2d861e19745f282dd0c5e30fa187c1070e0e1c241878c2d196e342422a8cf784824a5265bcbe5044e05b4040875710b61f6c3aa886d0eee041c0c186f926a233dc04682410b1e12e465b83a8985b0c3c9b18be5044e05b4040875710b61f6c3aa886d0eee1d4c43587f5020e4d448fc93a2861f2f94113816d01021d4c43587f5020e060c37c830f046633dc68484550ce6162c33c8d030b2230b267bcbe5044e05b4040875710b61f6c3aa886d0eee1d4c43587f5020e4d448fc8cf6861f041c35686a52486342422a830ea4872f94113816d01021d5c42d87db0eaa21b43bb875310d61fd4083935123f233dc11b8d0ea3f30fbc6264cf783061be464b858f09720ec42ee86771a1d325e22a8d0e989b1be41e083a9269e11a25f2c16d020e2f9464b8cf7272a31349c14cf7995e10fc6594c978df2060c228858f097210141ae835100320c1437d91f925d2) (q (ReplayFast.packedGroup 6 0xb6408686f90df6060c0988015011a07242ee81f526ae0f0404f843b020e4e6c04087530eae21ac42d873b0fb64e241d5410d8df6023437c8183026200540fa80af23c21ac435282c5021a114422b874982e2316c629862d8c5e312222bd357013e10ec22b857501021d5c42d876d250617ac62d8629853603b222bc6a50d5a17fc04f843b2722326c16dc2db18a504368f086b10d4a0b1435685ff0df6023437c8183026200540fa9357015e005c1e0809f0876041c9cd84570806101c2c9810d01021d4c43587f508d611a42cc86290cbe322a314c6f9176d164e35286ad0bfe345464f8c570bd60b6a086d3570782027c04087530eae21ac42d87f50fb611a428f856918b604346514575997217ac646451d991a312416dc29b14ed0b6604f843b010e02340838bdf18ea08bc28e92e918c248dc316862908a24e6c63880810ea61d5c3ac886b10b621243fa87db0f7a208c28f82db0ae615d416982d90b26131626284c1225514760838c750df21ab435285ff18be17ac992923708a22edc0838c7518be17ac117809f08764e6c22b8c7101021d4c3ab886b10b61fd43ed851c87e7041c0c1870b0df21bec11b934107e6319c6729203026202f461d8107257a319c61c843b08a611546718ce919c20d5c9d943f3846e041c0c1870b0df21bec3a493750e922f8c1f982370ce6041c0c18cef231a31ac13392f087e708dc3a4867307e6041c0c186b10d4a463439282c523c24c3c62f4be3846e19cc9a0843f07820fac5f1810727364ba433c9341030633bc8c6826725e231c499f8c5c8e930fcc08386f90d4a1abc22a92a90e9231bc9bf91e1182a3152954c10708aa4e6c21d9341046e060c37c86fb275a31ac11391e10262020462880af0eae216c3b680ed27720a6c64c4749820e115422983f30df21a94357874918da34148f08c53182b137c9bd47498e924ba40838455273610ec9a0823703061be437d8c1523c204c400a80af039217749d493910fba089c4248cb518921dbc9b74c158e924ba40838455273610ec0439341046e09146308227272a4e442038409081a17746348c150cde00dc039826525511d2608384552736114c21d934103061be437d8749193631b4682822b274d1d260838455273610ec11b81830df21bec9cf91e1026200540fa8749044e4e861158c8c8e930d5c1e09341272202043ab885b0fb61d241d4539f820e11549cd843b2682317c115939117cb178c63943f3a68208dc08381830e161be437d83f318ce33949018131017a30ec08392bd18ce30e421d845308aa338c67493b519c10fce9a08237020e060c38586f90df60fcc5f2937598de4cc69018131017a30ee9db808e97cb4d041f9810703061c2c37c86fb17ca30ec6359203026233bc05e93b698774d041f983ea97cb08dc9a083f30ce619e433b85dd17ca089c08386f9087e0f041f58be3273602049d087530eae21ac42d87f50fb64e7c23593751a090fce08384552736114c21d8be5044e08dc0c186f90df602043ab885b0eda0fcc9dc933118de4dfc8f08131187631529dcc10703061be437d8c6b23c204c46288015015e03b414b92daa663041c0c186f90df64e846368d0523c204c46298c3b815e4dba1f9cbe5044e041c22a939b087602043aa886d0e4e114c11b83f3275632749988d0287e7041c0c186f90df631ac64c8cf90262064c1f980af017a00340108c3aa757041c22a939b08a610ec0c186f90df64e846368d0519364e9e8f0813118a602bc678c29b0ed12f9611b810703061c2c37c86fb17ca4eac9748cb318c233c49018131017a4e9c67793b78152057a9d3c10718c2478462486f90df6060c09880bd186a00842298455274e32d49d693b587e64ece1e084c7276301141d493afa4261cea920c10703061be437d8c67248232aa9d5c3eb17ca08dc083845308aa4eac9d693a7273608ac9984be58126027c5f25331887608dc08380810eae216c3ed93a118de4dfc99891e1248a31529d6c10703061be437d8c6b248232ba9d5c10703061be437d8c5f248232329d3c10703061be437d8c6d196249069208130a7430fbc9ca539b82e205d462b91e118e14e561e09391010217743a9866f10d619e49d25391a4b24ea29c6d21d0fb149fe0e8927ea7170cd453f47258e561c928dcd1b919994e1e25c858ea5074a0c65152a78cfe4a9a9c1ccc9098e312a953c6f91771313660f8c4d064d4a5e9538225191d484694b81e3156533c621d86f9087e10f4908858b19e233e29bfc4551a154de68c6867297c70f040c186f90b1e162c25c859117c54dae2b3936aa6e34b940c64ab38df21bec559536f898e03ba9b6c16d02de33a29b5c70b0e0e16642d786f9175d32a63178ca8a6d316645d753558a9e44aa9a2c13726b14cc62f18d0ca63b1f64961c86d0fc94aae118808e99ab0f0466a5211888233f2083c107260547663178caa9a2700dc0384cf7991a0d6c60c4cd98bc6345a66ac3a9075e0d441ab929f24e63422669c5eb176d30863ec87db10da216c3f2875707ea0204206822518420d6c6554cd1a7120ea23a4c7490bc6327c2638c468e93344c2638c58861f03f4085c16d011a1bec00a80af017607d408a811105ba4db2083d341020e042c67d410782161d241878cd519a2041c65d8cd2820f0c3c3a481070df2060c2c7810b19aa) (ReplayFast.packedGroup 6 0x147e6208d0f00424b521f6c1331992312c9c18c37194e331c1f680210782078c9808a1700da307222bc10703061be46318c4318ea027422680810ea61d5c435885b0fea1f6c22b929f06a20d7463483bb075212e4263858f18e111e6083818323c2318c63a809d089a02043a9875710d6216c3fa87db08ae4a7c00b835106ba31a41dd939288af041c63a844d18c60274383870908a231bc34b8c710a3e4a9a14ec4530eb9043612f939704be0a6414e86f903061ac435286fb0d5e0b648f08131058a005c202810d08a2315464e8d0b09be0a6c1f9c4c714c10a76083818308a64a7c00b91b526350a661f98cf905320a74974825f0e4e0fcc97484570c5e32ba22bc1d71a2d0a7612f82d923c2147412f83f3053a47ec661429d8532307c12f82d9053a115c224938088af4ac40fb86f90df6060c09880af240604cc91591e101021d4c3ab886b10b61d1c3b6845703a24d6c02b820d1831115e6258629191d0a7622b829c87e70a6412f847925d21da48f0922b0e4e1d243b486f90df6060c09880bd26ae4d1c1f98c3d004202043a9886b0e76490c02243f3a6ae02043a9886b0f061cec37c86fb030604c405e920302660fcc3178c8b0e570cd40c3462d8c5a316a393ccc5194e18bc666447984be0b648f0851d04be0a6460f82d90df21bec0c18131015e005435291e124564d1c357872708f2163c2c584db0a0223d41e092431a1e493c64e44798532307c12f82d923c248ac37c86fb030604c400a80af0e4e4d1c040875710b61db423c829904be307c16c91e10df21bec0c18131015e48ac9a381d1258a312c9c1927c8e4f1bec04681f522550a6612f82990eba097c2c98c8f03ae32822c9c25f256d14760b88167188911e6623927b01dd0b66083931a8533097c08381830df21bec046843b08aa4d049cd829923c204c400a80af03ea0e9416c8cc318a202043ab885b0eda074407691cf19310b6612f86fb011a1be40c18299026200540fa83a5017a041c22a939b05b207242ee8478874b4d941d28ca688f32f8c68681d7198d0fce9a08c35196600849b942d984be4e8c9b183570876097c660810708aa4e6c9a086fb011a1be40c18299026200540fa91e1015e02f460a80810eae216c3ed86b10d4a0b141e08be327560ea42ee872b24224e0a14cc10708aa4e6c9a0843b011a318c6368c6f18e231ac1109391078202042ee87530cde21ac33c87f5269a317212fc10703061be437d83f304be319c95e8857026230e400b8299045218bc671840519c210ec228934119ca33a41e0817323a90a6612f9241046232aa12fc3f303061c2c37c870905b2097c9748233185a1da4200840525fa33ba12fc2d9020e060c37c86fb0532097c2028c6b002e04c212fc29907e6307c16c81830df21ac435286fb0a3a47840988c2d058a02bc118825f0b1e12e414e84790c5e326c6298193053603c43b788490f1e49c40e04479a3c232c4624817108ad0a7665181d51a2d097e11886f90df6060c09880af23c2041c9cd829d08ae32bc64d8c5303260a6c51f80ed03c61dbc4e9884904be1e3c53c865f0381115e37c86fb030604c405791e1089218bc6468c49053603b43b788490eb2020404d8c78853b041c9cd86f90df6060c09880af23c2345461d934b0ede21243ac923b01010a661f98c1f05b2041c0c186f90df6115c2c784b90b26100420284070032005c1a8835d236a31a463a8c5f24da008c1dd844d07621f5c3ec87df10d621b441287cf0e4e1e441bb837525d6041c31e85b917be31840c99287001a075414e829908f247c22c9c2d90df2060c22b858f0b160fcc35286af0a3a478461684db046214049a0859311ea0f04921862f1965164e0c191e118b632e46518c8b05364cda28ed3250ed1115e1f98c1f05b2041c0c186f92736115c202801706a20d748da8c6918ea49b41dd844d07561f6c42d87572682020222bc6a507e61ab42ff8c1f05b2060c35886af268e164c91891e1185a0b1426f823108ae1cfc31792731a0a1474629473f8df21bec0c18131015e4784083939b18b61cfc651829b247649f22c9c3f3268e041c9cd8c1f05b2060c37c86b10d4a1bec04f8c9723c204c461682c5015e08c422b859301021d5c42d87db0eda335461d84c72451325e04f9347020e31d462f8c6d0bd64e42616c70b0df21bec9984769820e4d7216cc3f3020e0b6464b939b185a4ba49ab8cfb2462478437c86fb030604c400a80af192e10ec96d82972682342c3b48c54a46f31249738c78a463041c6374c2d85b2325c6168cfa992f023408381830df21bec64b845118de340c098862f002a07d46594c2d8d4a0fcc35685ff05b2041c3578d0f18de327468585eb23c2315426f851d898e2e9a22bc6a50d5a17fc2ba851c85b310ec1f9810703061be437d809f05b230b49cd923125d24d5c22b91e1026200540578c5101024b6c3ab8297247948c608382d9185a4e6c1f98c1f246130b60468c2d08a24ab49d65231813e10ec0c186f90df6115c8f08131015e3264628829b245d44ae21d8c1501021d5c42d876d187618bc64d862918a530ee62d86291945305621d8c8d18920a6c040923124f1115e0838c6a85b302341f981830df21bec16c91e10262005405e81f526ae04340e485dd08ae11443a48be38782027c21d9391187a00848ea445787e6))) (q (ReplayFast.packedGroup 6 0x4dfc05c829b014648ba083c6b10d4a0b146558cb1191a312414d8c490df21a94357875b195e137c65a84c70a422972027c10d020e4d74027851d0e9333cc671451d85ba30fc38586f90e0e13742c5858f09a616ca26ec62f053a3452027c10d020e137421d808702161be435686a50df614742b385ff0e92338c5f48c9b19f20c3c68482dd0bd6020455887550eae21b442d91f90fb6013c1d54749820e043426e810b19e610ec04382dd184e1d243178c8b014602043aa886d0eee1e649af81128e930b74317843b010e328c6458193014602043aa886d0eee1e640f381f707de474c08780010166499c6208c2b00664a0228ec51d19c633d4682451d8a3a164e3178d148a3b14849c28cf289bb01e460183fb8c5e3032083c237021601e41fd8bf118de317405580a3020e023a1fdc3fb07d511e6055808e87f704340858455020e0b64187829d190e028c9bf430f9a06028c64142d999ca028c63f429d8a424e1212fc07917e6028c60241e18d5a1a9465785ff0aea4c1a086c10d18f232c465c84490216078404080a31965078665c844900f22fdc055875710b61f6c65783570aea32cc1d583b3076a32b4028c03100a1043603c8bf7015608dc0478cb1196610f403c8bf70216115408680810132306c0c1c02b250104366588caf06ae318465a8521087a01e45fb875510da1f941fa8409081a32b460d80312501042e0858227044a3252085d3a11955041e22a843b010e08dc04087530eaa1d5c3ac886b10da216c42487f50eee1e343de81070216060c14b810d18ce31b46378c5d18e21c942cc83ef08da19e4138410d887602043aa886d0f321ddc3a9886b0fea1154043823704e209ac33c81f7021a0b746728c7f19d2338467583bf2699060e21d80810eae216c3c6818318be31ac0c98be50381060e21d80810eae216c3c6875510da1e643bb8455010e08dc13581f7021a0b7464a8ce119d6064c2f181c0821b079c0038193022a326c2908c9e821711540438079021a0a5c085818317e1042e043807902162ff40c1c047001e03ea085c08700f203ec007810b008e1622086c32f08aa10ec04381832622317c6378c71021a31aa0c1c4550876021c64a8ce519d23384086c23700f2064c0e085dd0bc619bc33c8c89269a302c027c3b3009d041e3ac884910461d544368777087632ac6588c61196632d463c85210b3215c425c830e80f301e408381830df608fc19682a3251a01e42c9810780f2060c37c86fb020e0b640988017080a02342288329065a0cbc14b810c820f01e40c186f90df60b640988015247e0b648f0807903c2041c19341e581a221243b24107820e4a3c317929083c301e40c1825f0df6090c194832d065e0a5c086845507f5043637c86fb030604c4057920302664784083810d25ce05cc643410d988a05a462b410780f2041c9a081e1021a0a7465d410d80f2041c9a081e103061bec11f832d056a0a5c194832f25d21be40f29203026204346168133015e114c91b8229064d07960c18079268214740f0c10703061be437d825f05b204c400b8405011a10ec2298c4d08f1041e9a0807909ba060c37d823f065a0ad4151832925d21c1c3a4834f0df21bec0838183026202bc901813300f24a84196829706520cbc3858707185a48dc0af822903ca078419388c5113a115403682650b5e23044659239118d041e37d807903060ca4083876918c208740f28c6326f231bc62e8c430e161a9438386fb0d5e115463884df0b5e2aac635474980f213740c186fb047e0cb415183290e0e1d241a7810d8df21bec0c18131015e0054901813300f208fc19682b5185a021c21d920b01020434622474980f213742c9c1830a3b1bec11f832d0546041c63244dd80f21ac435284dd0a3a4784915851fa5ee4ccc19f82c08a3b026c0838c5c89bb01e40c186f90d621a9437d84dd04360ca4196832f052e14748f0920302620b040998015015e0cfc0fa9297246d147637d80790306086c194810718be087c3d78c6289bb01e40c186f90df60b640988015247e137412f80790a3a0c9c93f87268a3b137421d807904be0fea26ec25f00f20b6423c823b04861c9c19392570c5e47ea23cc6f90df6060c09880af240604cc8f0807906520cb4197829701021d4c3ab886b10b61e0c3b6818701da311216cc2d904bf01e408381830d621a9437d823506520cb419f92bb058101e608381830df21bec12f807918ce32fc95e91e1026248ac00a8017015e11e4671840508063384046843b08a6114420381f526fa215c67481730e9111e60838079257a319c37c86fb030604c4057801504be48ac2c98c9525d232ac1d2862f10ae090414c83ed02e633a422bc4550eb90fb6086808085331114670410d8eae216c3b691cf01d901e612f810703061be414c810d25d20e9414e83ed00f201f49cd84510b1e4a7c200851d09720d441ae840723c2134c6318c6b18ea33b41d48c6f0fae137439f43ed8df2041c0c186a50e0e1c2437d86af07da34046618c6b013a47840988017080a100c21d8451080e020467d869719fa137c3a9867f254e21ac5d587f50ad211b21f6c6f903061a9437d86af08f2115c90181312456005c05780bd080a100c21d8451080e137c1f6851f0e9302043a9875710d6216c3fa876d0e7e31549b78d0a8e7f0f04314c67f08d5) (q (ReplayFast.packedGroup 6 0x1154383834d0e120784044929483c31c2c37c86b10d4a1c1c2c5858f0b66140c26982c5059d06ee63f8ce90a421c1c38586f919ca16bc9b4410b8216013c66086b10d4a1c1c1a685750376326c6628c83066a02843328d0502fe0b143a48c52837715d4044804f021607840bf81bb0d621a941628707069a3304393859318f218bc64545938e4a05b419a80a107e218b4040875910921ef42c9862f191a1d2614d8a428b2705b46518cb905364c420f0c04f0e9207843ef8cc88b131be437d8a7f0a42164a2bac707009e0d340858cc100f21c2c37c858918063314641833501421e3c3328d050aea320c3858c2502b61e62332cc8302da1be437d934b01022bac5448753021221ac3c1818b0b32340a2c4c707009e0d3408587cf0ede07842c4866500f2060c5f9466599820cd43328ca30e0e1c2434b879b1939199638586f90e0e19942ba816d01421124040875710b61f6c19a80790df21da42c784b9249230023b4c0790df602340f881f72459199603c870b0df21c1c60685758056029c2ba86fb18651626660816d0e161be40ad81bb011a162c2c785910972162463b8c8b0cca305c04b80810eae216c3ed9249190116260b6833501421da460c81370b111da60b68589026e30ac22480810eae308c42d83570bd61f6c1d845898df21da20f0c707009e0d340f0818300f21be45f9858926850786383834d0e16056c0dd8085113a1c2c0ad81e1190e4d6490f8c2e913b0cd43ef87991851078603c8bf303c230223b7ccc1191e31ec8dc8ccd0fbe33243b7816d0df2307404a80810eae216c3ed81bb011a163c25c924a8fbf1be4290892a8f9f1c1c027834d02161c2439386970f5e0b7461386fb0c5e322c19a8a850d06345a3d7ccb918f232cc19a879b8cfe2bf23ccc13712f11e463178bf68217042c11e81ba8217042c04580890ce6013c995410b809e042c3c7ccb105ba3314383834d19060cd437d8a888edf01e40c18bf88ed3062c4b6878907e24b3a3b2c75901011d26383804f069a04340c181b98e161c2437d821902b606e416e87490eca1484643930d18511d9637c86fb14fe275c19a81fb182d1d2637c86fb18f6307466481370a42258a0dcc6f9194e306c63c8cb5026e0cd4290896c821b01e437c86fb17ee2fe45f9858905ba4e2a085c1b9191a0b740278c8f021a1c2c37c87070df60d340858c77014e00ac19a8a7f0a421d2464f4049876601220dcc04f021a330438586f90e0e0d3408580a7005606e43a4c4550aeb162c2c785b30a0201220dcc0a702da0b6c16e81930e521d5443687770f32079c0fb92630aea04cc089810f017206e2394c729198e321468580a126711ca621e8081014a028c63d45758056029c38586a50e121abc931807302b2497c21780bb07b61ca216dc7070e1616bc37c8ca718f232d465983350a421664574410b8e0e013c1a6870b0df21ac43528709086a056c16d84550b16163c2d984d3058a042a16dc70904321c2c37c87070df616bc2ba82dd05b614844b18a93155e29fc4eb8055030a305a2bac7070e1616bc6538c1b18f232d4659840d066a1664567410d998205b403c8bf5180a2fdc5fc80a5087a02043ac88490f7a0b740b680790e161be43838bf3021a0cd422a858b0b1e4c442d9829b09a62fba027c04f00f213745f8451d8106472a26ec02f22e10d6e03c870b0b1230245f9938517ee0d6c0ad81e1a68a2faa085c70b0e121bec21a815b09ba0b74085851d0536327463b81e11831147637d8c4518aa078460944dd996631e46468c1b1892103409b829b12b50b6e37d8c29190e342c0f0c137081a2582086c7070e1616bc03c86f90df616246048c0517e61664557410b8df21bec51b83ef1465013e027808b07d6042c67188570c5e4c94655410b8d4a013c04583eb0d5a17fc358810b19363424939810d058a0b6a086cd030e161c1c0bf8c830b5e34142cc8bc28217013c04583eb0d4a1ac408682c503c2014c1ad84dd021614743178cf6821718bc08543f380f20fcc5fb44dd8d4a1ab42ff86fb1946316c68093210536336451d41e18d4a1ab42ff870b0e1210d40ad81e109ba327460c8c77081a04dc4ca44dd8e121c2c21a87690eca1d220f0c6fb1946316c6878c2b0f360a6c20682dd14650436027808b07d6022437d817f0aea137408681e11969043608681f48ed31c243858435053631546098c51081a17ac5b547498df21d2453147658bd633ec611840d14a11d261f78a4e821b02ac08645758d4a1ab42ff80790df22fd46068c010b12334a1fdc4c71691013e992804e821b00440234107a4ca016a027c04f020e4d740b68ce319e632aa083c10718ce1d6c9cd41078eb64db2027c10d020e1d2435281070d5a17fc086935d0d62013c16286fb05ba0fec64d8c531a1249cc14d8a3a87f70434083935d0d621a9402782c505ba0fec28e862f1945147614d862c87f71a9435685ff0df628ec3178ca319b234021f9c07907f5042e35686a5195e17fc2ba8a76820f1ac4352804f058a041c6338c5f18860a6c35286af0eb631ac26f83f318e1041e02781070d621a94162810b0df21abc1f5875b0876137c28e8ce3192a33846748c4f19ca0d5c263852114ba06fc1d882d9184114763ad83eb05ba10ec55981b90a3a02e464d8cf91a0a0c3c678451d887614840dc8c9f190e) (ReplayFast.packedGroup 6 0x216e02b88598e961d8c068433b8e0a1f2c19d485786c20d7c35c4855806a085c216807290a705bc3f1484b84860caa424c7150ded0b0e16180fc908f1f7c3d742c38db20af215dc2bb0d560b0a39fc0a50e7d21062229390907f027c95c483988824d3216ac22b05a920de2239244906302cc989482f8df645da14cc165053120960b280ee904710fc9ce481d87aa459a2e7c6bd0b9d174635e85d09027118c881449d8d7e127224fc6bf093d126e35f849a8dc31aec37046e58d761b9224cc6bf093120468858954901b0bf488045d38d7a174a2e5c6bd0b95173635e85cc9017218c405480990c620da3d2c8730f491fb643987ec8f4321cc3d0478190e61e023ffc85b10211d8e42d87628fc721ac98f400d90d600323e6c86b0fc51f2e3e687ca8f4f1f343d347978f9a1e5a3f9c831105d1fc6418881c8fd320c440647e5906220223efc8310fe51f6e42988468faf214c3f847d590a620e23c7c87d0f1d1f4643e88408f9f21f441f47c18f821ffa3dfc7c10fa90c0e41283028f7b209442547bb9092208a3dcc84910251e2642487888e4721b439147b790da1f42382c87b0e091ebe43c87048f4b21c4382479b90de1c123ccc8770e091e4643a87048d472164351478f90aa1a8a181c7b906051c8e3db8302801b1c8c006478d8172483a205c16308151dde2b091a283431b440d042f18df60bc2299c6f90a6514d637c85348a6f1be429b45318df214c2179c6fb05e50bbe37d82ee8a731be429c408187d202023bac16d27351dbe36791a68edb00bc89f476980f230323acc07918111d5e03c8c068eab01e4602475380f2300a3a4c07918011ca603c8bfe8e4f01e45fc472580f22fda318c07917e918b603c8bf28b1301e45f7457580f22fb228fc07917d5131603c8bf088af01e45fe443780f2302a205c0b3026a043a1f9c8530f490fc638d869a874b1c7c88c43278a0a0b6e36886ee85b3162c2c684870a6d078641287be8103013c35886a50102478428f4081a64a013c04092c703c2013c11a86fb065a022c1f541e199520c9a040c1e1010202ac358921f05290a763e087e883c30c3c040c297264a0202085c86b0ee90206027932924ea137403c8bf517ee0894317810b1819013e027808105b20c3a040c04f00f20fc4027807905b6078414e92e9074a1c1c1a6804f05b2478403c8bf9244e2fbc5f98171066a0fcc5f680b1081605ec604844701021d4c3ab886b10b61e0c3b6818d01da03bc14b85690e49102e03c91e117de1be49018133030e1e1c3c4885b10921db43ac80ef010212e421d84470b1e30221f9c07917ee2fe4384929d17d608640fd89ea853b013c03c829d07e30b645fe429d809e01e414e82db85b2300a14ec04f23c21ac435282c50e0e07841a6829d05b30fc416d870b008e4a0404182d887e302f496691b4853b1c941f88cc123c201e45fa8bf9244e2fbc14d817101021d5c42d876d25320a6605880ec83c3013c14e81e101560a64027435b802e0e820f0c1e1009e01e4601835b181a01e4974879086b701e45f9816704664ba437c86fb06b6177433b81c901160054098430f80f22fea0f0c04f03c20a7603c829d17f90b6e016870b0df21bec96942d982be480a0f0c04f03c20a7605582998e161be437d804723ce003c01692d083c3478403c8bf518062fcc5f7822b02ce0a6c0858c0d0c5e4c945fb410b80f21bec11b8c0504be10f4040875710b61e3408581c10322064c0fa8bf6821701e460585e31801013e0858c6d009e4ba49ae8c6b06ae11141208c6718c2089c6378c73077e31740b380a301021d4c3ab886b10b61fd43ed83ab0bba19bc33b867908aa4d34638410d89620e82085c10d19c6013c9748cab021633cc14c8c7f02c632fc05092e9074a338404087591092208c3aa886d0fca0d5c6558be70e0e1c2c37c86fb19ca1d7422a85af19d214842cc83f5155e15c4315863108160b5c16f84c4821b1c1c085834d009e4ba437d810d198a320c65883350f7506e60ca81b4821b013c0858707069a043497481b905b20b740f0829d008e1c2c37c87070106021c2c7858b0b66140402642d98e0e1c2434b87af194d0a7616d829d05ba332464383350b11078638586f90e121bec016802b24ba00c4617843712c60fbc4b041b9809e09040858707069a04340b692e9074a1d74043845503720b6c01587290eaa1d5c436885b0eee1f6c9a891bd0bba01242ba83ab19fa33ec640852126d50436974810d08ae0fca085c1e1009e042c26e92e907e5042e085804f046601e422a86730cee19e42ee830f17fa338c63f829919ca0b646708ceb01560d5c1df83ab0fae21ac3fa846f08d616742048ce70cca337a187c04f0466042c22a86770bba19cc33c92e90df205b43168cb11a060c3c67c8d07044e10fc1df80810ea61d5c435885b0fea1f6c237934f075d199601891488c5b013c97482330216115433b85dd02da13741ad4575888a485a1adc07917ee097c6028c011816089c21e835703770efc929410b821606ec671410b8216078603c84dd1805042e26e835a809f042c0278c6318be074c639410b8216013c67185750c5a333c42b8707069a1bec8ec9215011202340f0462d99c633a42908ce910ae31fc65f870b0df21c1c384869719ca16bc2cc867f175915d666785750375164e017804a8aeb))))) (q (q (q (ReplayFast.packedGroup 6 0x7d414182f0a53b155c0af529986a60edc1d4528780564a1a8edc03123b54a5e7c281d11ed94a5611f92a48f3b021c04286768efb1094296c35d07f9043e2968130800f067c0e3400385ba07ec001810f0002001c0f340038efa1dec3ce874d25f6000c02b41158a4204520f3c21d03cd4a460b580b901e94a3e244928d86ca1ae234cc22503811a5634a870d0d3130062aa83f9180121be0b580b9026a21ba943c0a700954a0e229836507fd4a063ed881aa4ff03f4162527b90be20d42e552798df61c4a93ac47f24e71b6435c5271805a0132936c4830739499e1b785d2a4cb15742d752638e22056c0ac803300e5497e2de85da9907176c01e8c82908f1b6426b48138a8e211c409525d8cbe16ec31952578cb201b410c524f86fa0e3c00d435b801e0d6a925c64b24930bf41278206a48b00dc03b5243a0ee36441dd9080a4833f347f2862f1fdd48f60df8feca4771b3c91652399dc23f4c14d9028a46f033c24d519f8a0a467a6efd2371bc610246ef5237881a103c7895235844a1f8a918c6cf0de148b638c86f0a45709bc1a752298d6e0a52913ccdf0b41485e182834aa42b1f9424c46a38fca1a8a908c64f0e25483e2b18434a41b1874893520b8a0e12ba901c5b90c2a47ee3639126a3f31c4410c51f18daa136a8f3c55909f631923dec4490ccf199c3de92bea3c319348eccc2f0f21474e35d91d2a3ab16e42e651d3a5ae46e631186e0a2ab16e430c85cca0370fbc2914fcf88ee126a76ec1e307de406c76e829b1f9d18de1f786368f671f6c3d9485190a21e62730c7990faa172a621c1e3188618d2344c7990e6a1a226f5cdeb22aa398409d8df68f5b1ec43d64deb9bd63cca8d1c4870a6d467e36886f29bdf050409a8deea2ef1cd43cc4c5198a21e428b3cc81093130f635d8c3c9bd739640a08deaa2ab04d409b8dc6a29304ec6ff513f847206740e4512b846646f20d2c03700e5068e0d181a50d71442e35c81a505e9440e88284eb0ad2205c41485a0a20317ac1d750e787fe1014867c55519453e960eb8fec9a2f102420a8e2c9a2b02a410580729a1f08c40f74d0b846208240f84d098c3618545974d078c12183c3018b289a0b1b542e185f69a071854680c5d3224a1b8262bc48718ad33f62ae84fb08fe467a67dc5b90ba133e601e89d699ef10342048dc899eb1aec88682fd25ad33ce17e8253226933c63438ced8e6a2192674c01f19cf103402c474f8a420fd20f3c1fb00ae1d3c0f34ce582d602e40874ce3846a09aa670c2350655337e3f987ae90e300a44384cd9847e071a66ac0b1027605ac087932f01dd334e01e801a999b170c664c6d70d71331e22685df075533160bb80c30205330e0b2923501e5330610a8273815201ca136c273010a09b265dc31505060bba65cc56300da057a65ac235065920ae38184e3105532ce2db85cc996311d4271849a995f1c643894cad8ab21c4a655c559185532a62ac84ae994f1c543784ca3890e14ca650c0bd0251327e3528712993b12bc64dc6b30bb5326624091ae992f08ec1954c95890212ba647c4550ce921164048844991b1c5438943a38c9e1a6a1ccc39900260e8a645c7990e6a1a2a643c037084a320e1ae839a99031f943d74c7f8e2e1c4a63dc553090212c263cc481096931de1c884b498eb1b6426f4c738db20afa638c38b18df11fc2594c6d871612da635c71b0b6531a63cc87db0c6d319e35985db007a0d7c1cd4c6588fe12c2631c7d10f3d318638d871298bf1c7c1a54c5d8aae315a62dc8290b3d315e090853298ab0e2c8bd4c538fca219c3714c51900a126a627c23b0651313638e87129897118c322841c9893038c25a4c478b8231162df801a98871f443cd4c41890214c2614c53f185130fe430910c987b4b5c36f4c3b8fae206a61cc27d05dd30de0cb81ee986b21844224c33a5f22064617c8610dc530b62dc863698571c7c3894c2988ee149a613c4490fc530962aa85369847061c3c2805698431004202835d2289307e93787d8983b088c1178e129837131c41b916501e930660128095182e1d1e14c92250e8d305e0a08056861b088419a830c982b088419a92bf03c20c32609c097081e009c02d4c0d812e302e2078027020d30262ae815e980f008c1dd83ab275e0112602cdfb082a3e92601c02b00e130062c084870a612ffe29691108b63021c04286728b5716c438785aa97fb05dc07d4bfb890e15442bb853097f306d413f829497ef0264013841500b52fd6094812d019614c25f9c1810b192fc65f884410896432a5f8d0e7087e433a5f7c51b0b1d2fb62e386b897d715843894be98ab610ba5f3c85707352f961a2871297c711043f14bdf803e0f3420a8045175b4bfc02c4b4982fe03ea567c00f008d0c8e0be8235067e0a941914ab3846e09aa558c22924a92aae32887129527157c3894a7f86560a0c17a4a638632023a4b1c18112c5297627e847f235d28ee2ce8468946f0d4c1d44a33807a0e6a3c2d26f0f09275e42b839e92c7090c8aa49618ec61d2a43bc87701a1256e20a805892ab157c25848cb8b3a0622462c28d0d71230604280830651227610b871290fb0b1c196487b80320e7243cd15d036921de912875e90eb1f8c90648738fc64e92438c49701a521be077932f022121b61a983aa90d7090c19447e98fd21a8a431c43f020d) (q (ReplayFast.packedGroup 6 0x50aea15883aa8a709ac34a54518f9e2172957c5b70d864aba98ad3150d354c9e993869aa89f1ad4417544d8dae0b02a25c487108d459e35f9166a893460c9d55447860a0bbaa22c6d509ad510e01a8076a88318fca1dc6bf28761e42946c363251950fe38a8690a87b17e434a9389259150de31e9436a86b02340439434a87720248a4543985060c5417854378c8218fc500543584d65092a19c4530bfd081688f8204931350cca1a89890a8e266aa1ac5490a9e2cf2a19c54b0a8a15344c65431806a01c2a17c9a10a9e2d12a16c185067550ae3f2849ea8530d942e35427860a0ce2a12c4530d2d3206640849ea8471b542fa54218df60a0c666541f87ba00c41f2541d88a619da53fc12b14fd269e27389a6a83716e431e8732a8330d8c065801a9c43390c71086831c954ff6042808727f9505e0c2892ca82b022c1955195a32a149a624c55f072631223dac7b505c9504e04580faa7031b149c05411802a005c0fa808d0809503e0bc832898b7205c62d540d88ce1894342540b8912006a616c63d185950260828c28a80f0d9420254058fca20eaa01c453047a4ff2a00c025020d4ffe1b2835d0bb54ff60fa8019080930d63618c3524b94fee1c3925ea7f30da42ed53f7857e4fd60bb80c30255465e882919719614fce27391d8a7e31fcc2d153ef8c2a1a1a9f6c4530ce54fae3d2885f0dc94fa62de93e78d9e17d2585c4eb09ea2c2a9f2c01b051645ae24586b8903b45ac40e53e388ee30a48cb8498a7c3122c07b8c74a7bf02944394827902a209a9eec71b0b5d45f62d1917d0dc94f6e32f8b92a7b30e2421c53d7870e0f829eac39508714f4e3218704a7a321142e653cf8c762f429e6c36f1a054f2e11e8694a4cf185c93353c9830a2bea58bc4ef09e2138c58b53c789de138c47353c589d624229e1c29b1fdd4f0611e8672a70313ac8ec40038442000a95bc09f270149ee301927a99a3027c66841e7812e079a94bd2b7252d48f6308923ca64b026c0c44c1b82e6306a39fc4430e7d210604f8840a29318f48a4530d878e4c32990d321264904560b78114a4cf18f49335101889a4402684c6031a11256e04c895a982f009460b53bf8ca21a6a5efc09917bd20e60518838a417156490553b98aae4ee29b7c43d26dd4bee0bd92faa77b05ec9a7533f804a4cfa978c56325e14b5e38e92d699f718f467d529582fa4a5292ec63b24b9212e0c0884a996315146584c578aae315a5fec0c317f9450e38b9142a7771be437d812f002e04b4045840502f2013a087c17b021d2ffe0bd8bfea25308e489453b9824214d29dbc455047a023a9dac4630b3d4ece28385a8a75b447c10153ab85060af29d4c4fd095d32ce303864b19654e9e11981cc8f27076c65988350f254e960ca81ca8b97190c2e54c35986a1b8a676c68b19da1b929d1c27d05e10eb61a983aca74311549cfc1810b151a660c98698a73b26b417d8aaca033421c84e862f203145261b98cfa9e7b18ec31f863d16c937c66f891491e794e6e2ac84b0a72f4e4c9cac53f0a9623ea9c9c90b0a86222a305c6170c1618845e65391878242fa9c5c65f16654e2636b85bd0be94c46479860911dd45ae988916aa63f0bd4104882e903b4c446d7881d1b654c4698f9310a70b18943118b2aa707180430b86151661341e5958d07164d043e065810ea7030f542ce846e9807029c601537f805a451a9bec19703694dee2408532a6f31ae442b93758b8a006a9b9c71d0d2d4dbe1aa840907e94db617a832ca30706748c152fb88a24bea9b5c55d0e364c72947c27b251d19be0be832a8cdb19b4046866ea6d308cc0e4536584424c5e0528683262d4d8e01b806ea6bf19242e5527b8d8616dc93d86e0a6bb158c0af535b8abe12d29acc53f08ee12629a8c33f0d35337e66f85a2a69f14bc0954c23812a308a9a6c33f065521be290886ea697124435c4df1828204d46f853478caa44c29a2c6a90d6e0b129a1c17326dd42fe85f83cd07a2435a85fd0bb07ae42fa9a0c55508694cfe0a0809500b14ce636c82c492c3009404a8960a66f146428b855f08fe12d2998c3cb1b494c361df930ca65f21943724731877e34d2236c73108d94ca60f19106a64b4c9485e83d9217d4c961e783d121b94c861dd83c7078a431a98fc3c507820f1c879531d8ca61c4a98dc165031902060408752a62714fc7e75311a6220f541eb90dca62343541ec90d6a61f217c401849ea61b0ee46cf53078b7218f42e653018d661a9c26d52ff8b6e172a862c3bb218917f638e92788bf317f435385f8a5fb157c6324f2d82ca3cb24b0c14112c13cde97e8f37027637e297ec141026a37b263bc47f0abe31da661c29b0456330a97dc52f0b154bc632c806d08714bae98e83f494cb15845324d3d86ae0fd2694c5530e25347668d8d291a3204dc6934d1b9a36347409d8d3c9a37050409a8d1a92c301644b080d2a5cf193c2ed52d784ca0d3a96acc1f00b10b2e36982cb24594b4e1e083bf1b694b4632b8712a59f1b44962c2cd24594af623a8498980f0d4c60352bb8f6e0dd2870d2bb21be178487052bb8bc617ac87e507da0fa17ac84d52b98aae04840ac4d479a86074c6a352b783aa075c7b252b1841209aa956c5570e2534b67418d2d03aa39b2954c1af04dd4a9e2de85fa99a31d043ee83c119a10c360b3830ca54b) (ReplayFast.packedGroup 6 0x241c181894729ba52b4a0685690d7e0fbc470892511660bf419388130e1a4fe2a6ec1b329b9503648384770d7e44bc61fc8e105fa22ca50cc1b329ba0a2450c92e6962f11442004a19823a4c22181c3031255188612886868607286431090ab162e30fc93f871d29560c0ca738a21164a2e2c5e3825109e61b94676885f10ca200c3ca9359079a0772a04c4890d710c0e855865524fe1c74a0494ab065e04cc168951308ce189c27a853d0d761b94676885f10ca219c125825104b21e9439a87f3060650342cf844f0ada4afaa89c71d128d50262b1827d16262cdc27886230dca217c4018817281130fe50c8621162e42ac61f8b63164a2e2c1f7836b09e64d649f187e5020a219ca1c950fa21a29b261fd4ad21562cec50c8621162e30fc48b94ed120d30fea56827d0df62c4c4fc8b0909e2543459b871d0c9e1c4c4178151020a0a545bd82c7103230fc524550d88c6188c1288cec962f42ac5e48b3917322c5c29e94ed27aa2dc2a85c3e9085d541e08293a28c434f543105409a6b20da4217882f07d25022a71c369085d18868558621171618844ff8a191792288457782fd29c55416082882e8c4342ac48b892b2156286413e81b3105e18843278105167652b4a8284ef2a1a2b5c50482fd29ba4fe4a2e4621940a1afc13e882f020a2ceca858b5917762bac5908a1d1772117c3109506aa17281435f95052a1a2b5c5b88b6f14121884233950784a60bf464555058d7e5444a878b08a9b70b248d454d384fa20ba50cca1927ab4f54a7e838129b609f417a811d22652c6e40a85249433241ca8290ab04fa20bc082950b29a62e2c20389ff21562ceca898b1b14322ba41b594e505fa541aa89cb2506d653aca72c4e51235534e20390ab2a1609f4417810516765394a898b1308be534aa85c27d036620bc08e950b2265534ea8a94d316f154562748908aa2718fca8290ab080e2cec13e882f020a5394a8686bf2a1e544656582fd13f1542e244950aaa1f1e6c40a8b7aaa1b0dac27794eaa9cb42ac5c094e51641542e37d86d129ba1ae2a72c40729ca42aca828b3b06d613bca83950995d60bf450e550784fa1bec8b3847308ea06cca6e86b90da22e72a82d0ab0e320b34a81c6f10dee1b442885501903220149ac54ffa49e176aa7ed3d50caa53742ed54fba5f22d445bd8b78a4bb2d1c5c08b93172e0fbc92e4c9785ea325c17854f98a962d7aa7bc65f178553d60ca85faa9e71c341a754f188a20ffaa27c5bd28450a26327882f289e0a24145924ea9df1a7c8ec5459832e343a9f9c6c527e52ceea2c8b3aa9db11dc1f784ef06d6117c24c841b0fae201a19ec253067927ee31f864113f5444e23b9112985330a41f78b70a9d70fbc9f14b7b88ee445a59ec01100320e6a59dcb3d0a8e14f459d4b3d967a15045bd54e98d3e459a664c5bd1991538ea2c8b25175e538c279945ca9cf189c59254e58c7e19044fe49ff8c7e19044ff4b0f8c222c3aa71cb6306d62c92a70c4f109e623aa587c627161d4f562b1865500d24f52a6fcb8b09ea2c4aa6ec5c10b7e530a5d0c24f06712dde1518ba0962f19045174b1588a21632585cb15162e2c2c5bb53e38a7e4f8aa6dc197298553668798fc30b3243e25d0d18316e752ec1774b1596e62c545d04b7396e62e242768b0c962b139c2798b1497432c8c2728ba096ef2ddc2748b10a9af1b1c3618a76a9ab50e418a811901fa0aea855d4cf072e0e0c2b080e5035642aaa69d2f90ad2316aa68c6bb23b1533e2b080e5096a533624194cb890a44caa64c70d0bb5531ea5d82f0a98b13ac27a88e6a98752ec00d94c1823a45caa5fc8eb09da246aa5ec0870b0d42ae0ac811d00353e7ea5e90ab0b3a3e7aa5ec5970b2a3e6a7cecf9d2152166485854bb85120a2c00d54b9a3da4c62a09c4012826137aa5bc569225d52d61298338a30f0bbc8c386b8a9671e6c40a9116a9630e441ae83fea95f1bec14485c10d7152b631f8641141152ae320863b145944162b48c5b2209281631f86410c762812a54c63f0c82281aa53c64f1919513ea2785daa94b11fc27f84aea31f02240c0918ea7f719549fd527f8caa51823e3c6d305060bbc17891830232047493f47a38f461f1c19c830505de057c0ef80530405528e12987a3040e014c0af54a1a5460f82a4fc6fb00360a249bc544999760c54a24549d86ba100a405c80b1031526e3299278a9171beca45549984661a4aa4bc6d70b8a1ae2a4ad18305dd524e2af8069072610e28b9c2f522e60bc2a47d48f0a7a151c5ac54918ca2157c2fe548f96c615045d7548d8c3613d4a4385cc92db25b429e896ea9170a0c93a548986d212d2a43d1250dbd5216327925ea9071b0c5b554818daa1ae2a3fc4530d2926e64dc85470a92263a4dccb5b0a9e26e2a3ed47d16c6153c4df547d8a8e15244ca547b977e151c5b454798aa61204a3bc03d007212d2a3ac64f287d51ce5c08541168d51c6a38853d0a86266aa38cb7b0a922662a37c32b05dd340631e8d00a8d714fca3552158ba6485441d546d8aba04ac17a54638a9a518a8d5c563235551ae1b993e2a8d314fc2a58b54a8cf50d420054658c920dcc8b354638a7e15144d754618df644c2a2fc03d073d517623b9166a8b70bf43d754598a7e152c2a28b52a83b4c54a0e545788a61a4253fc12b14fe0bcaa2ac1df1859))) (q (ReplayFast.packedGroup 6 0x31fc29a8a0d0d9e28745db86871771283612c855d0df653f451182590df6157463f8535141a2bac56d847517392b6e12c86fb0aba53f450e86bd05fa34148b387e506de126c06782590e2e1574377850d29462c72506c2590aba1bec63f94fd0d7a55243e38305063e0c848c48b7f141a33cc56d518984b204848c4808f07f215e49dc55498a6a2e02aa3c36f160d55161b7860524291a1e300865f0d0d550e2b084b0aa834714a9fd183187154f6278890ea7a31bec0908487051245cc17a86d90345096612c93d0a7031aec9c0425984fa0962a09cb17282554ee38e918d069d52ce2a094b2aa731b54a9bc6b926eb170c9ba55358ca20e142175497a92e006a12cc259126954ce3638b7aaa630dfc25a552f8c2a282a632c47f18ca12d427e9529807a0e74a91c0190369548636a9378a65f1f043c551fb8c3a282a681c63d29c52dee2dc863d2419282e99785cc8b0713ac2788a0a8513048462b8583192d09665bd825901ca0a5441781050242548c14482c723f6286468155098c7217f45114d038ac21bec31e892508fe319427e84b506d200f493d81b5003245741ce86c10daa54846818bd8a3f718f48fd8a66a9cb18f4a8d51fb8b7218748fd428981ca0a5441781052a46539450c85610512096437d82cf124a11fca944a1989d62862a72d52301ca20bc09085610c7a28745759509049e1874a72552d89d62462a95c4fd18c954a625a86d92a4f00f443c4b7baa46245ca9384f10c7a18745bd5527922e1c0427895258c3a5462a4ac27d29825252a15c4890b8652028a4c37328564522a91c289129153562448ccca92b32ec18a82c72306525436c94d4aa431c74a8a551f8c962032a8bd2e108d1539e35e9134901b1854a73880ca8372054889532f8faa4cba343c64b0d7a506c343951710995466a8c86e4a9c71874a8d53e38ad2538c9f1551d89ce246aa8dc6df2a33217ca8bc83523a954563289460a2ab1af440c87f110121ebc17e91551455544e1678294a80b50148a44c3b9876106aa7dc27d01ca0b3414a47bb859253ea2b8c7650f7615c2a4ac283292a4eaaa83c2c922990a261448934a9830054a6055058d7a33caa7bcbaf0a7e2e2aa72d4e50f454be6a7b8bc69027151429e8b8085130a24967881298bb13fc632481398ba204a93fc28b22e53176144827d059a534c14a8105019e039449292f910322014658891698b7158ca7e481398b624aa144c259051224f219ec36f168d0a264098259067a50dc4708c5d05121ddc29e8947122e4eb493f55018e2a470636991c085131af448388b305122492a7dc0e50529317662e892aa75b1b4428291a690271af412c833d286e317447093ad0eee2cec3bb86bd125622cc4838813122d4eb612c833d286e3174a4788b305fa541408293ad27450cf619e93d184b224f219ec5630df653f419e8946a75b0c146794c8b8a0a1bd2343c5b90d0e07e49e894fa8e0b0fa412982fd0d7a1c143d3820700a61e643ea8cfb06d210c219ecc5d0ac6096437d94fd14465404470892b0eee22cc13e853d0d7a0bf412987a50f361f1440a833d122e322c889810505ea056c0ef80532759322e35e85990c32322a511c63b0c8218f4511550184b224f4a69810518ba22cc35e95012a0a14f449555058f36205449592f91249540617e88e0a9fb194464654fb8b7218d2a73d4e723a931760908c5d0da2121c13e910b8df6442c8b94c5d98ba1adc7e74c5d8aae048462e8537231e2c52a73c7a710794eb617e8253275914d62ab812104fa325c8c785350852056aa51c9f129461864a72c80923a953761b7945ca98706fc80154b79012528a2f7c5bb0d96197c0df85eea96b11442c3545588a64a342025281a50218ca9f1d50122251f6e1f7837326b24f8c40381050fb6515417a54a790ae0e72144c47b0511503637d917305ea0054a06545b8d3613741f0540d803212440d153f986e648529eac36925cd49fe48394ed11e949761208006a30f1bec8c348e5aa2a239289bd4e511d542ae043858c9f9f04844174d058c82516a12cc25918b70484a694c3388ce33b25bdc6bf0a8a4faa50cc6c518650c0e1278705226a1e9c18283030401204e12988129037122489947238c46095c676468988aa161a2b6c0c701fd15ae182830383be30e2144c2fd296d096649a93d50606286449590ab16760a2448b8a0504fa06cc85584f10d120cbc4a382591412094431186e510be219440b87950e6a1a1c32e865f105e2dac0d5810503b2530ca7d81b71a090966278847707de118c40d856b0ada118c27886bb02660b44311950d19da1b94125825910be4c6439187a48d13281413e86bb16f6241c27883ef08c64414a6e84f1186a1aec62d88b30d12197449294231285316e13e86fb15f22b9c36a91370d712dee5028b6f145a2bf417e879b102a54145bd4c2985fa1e92144c28912551a2612982fd0d110a26144893490270bf43cd9135102a0c14a838b7a85130a24409927f0e322522409c8131291206e29e8c5b0a45204e144830321561c6419387190a7a1bec13e82cd0de20a548a786cf105e033c270810502a2529ca7d8819103620143ed8fcf24b90a261818289070e53f2144c53d060642aca56881315fe28bc5cc82fd0d7e1e6c38288150f9630a408293a305120c14a5a8bdc902742ac48b83031432) (q (ReplayFast.packedGroup 6 0x32646174d0588ee14fc3824b9d8daa17da584cb091229139648b88f509ca2492584c8f309ca248a3f2cb0904fa080c27082591f9e2e742d58b990ace1f9464b81050a0628bc35e8bbb0a7e11dc29287f11a0a2bfa7e7c27d04b216ac3f28c970242163c046832b1a0730dc61c4c6989b62d2426b4c6387ca507c0234bab8d8a2eaa62bc6c714f130be2ae8385235e120c404870d085e456c2d54bb9810a020c1954b9b8b7218ca101c20304b2157437d8cfd04fa0394417811902422e6ca7d871f2a121c4ca4a815f2a8200d40da819705de2ee432d806324ca25244b1861d0bf2535ca8d4bb9a9222ee2302c60517ad2e6e13e820301ca20bc090811904b233f45cd871b2a2a2ee62ae815f006a15740af807316fe4f725dbc6a90bf52e6e5cd8a232a492e6e511827d0406039441781210232041414a825919fa157458487bb176e2e6c2b3858f0b4e021c22a939b096e057c35486b3090600f40398b77070a17fc6174b9b84b2080c5cd85ab04fa039458487bb04b2288c2ae850702be00d403981b9010a021c33985f90a6b28bc57f82fd0a692e6e12c85ab04fa09641018b090f760394417812117762edc3868295144604142ae86fb0a0e524c0dc81b5032e066c17782a70d7217ec23984a1085e0fa45cd8bb90a4d2ede12c855d0b662edc13e820301ca20bc090825919fa2c2408c858f08aa159c37d855d0e26196c3dd8a23020a141c0af8069085a06e425a85f9185f09642ae8bbb173611cc2928bb9a2aa2bfa5dbd26504b12e6e3818535945e2f7457f93830a692c2612c8b090e2e09f45bdc0e52a252c2613e80e5105e048408c94c104b233f42ae86fb0e26196c584939b096e16a424183930b1e006c046819728dd2c2613e80e5052a096428482ce9033535c36f420384fa080a3edc47708ea2e6a101c2591032080ca4a8fcf16f62c2438f9515176e1f6c5758a50976f2bac5334b7b9f9e20641018b09292a096438f855d15d6299c29f847714f218f462b92150d8a29249308a609613525452d8aeb8d8e340a40cc27d16f6080c40c82590e3654545758fcf177218f435e82fd176e318c29f945d0f220da41b78c2f0d8a2c246168b5098c70bf45ac8bb78c7a152ca1d4aeb84b21c6ca8a8c63176e2baa631c63d04b2140c5738ad708ea152c30e93f890332dec101825915c620645c08a130e365454a3982fd0e3654542dc863d0d7a34143f88b4707de31a40ef82f5020a53bc2934c2d8a020f725bdca2304063f3c5bd4bb9943a1f6c5044bb78fb62b5a5bdcbb7185a14fc5bd8bb8985b45246318a2d2292318c35e82591a0a0bf43f88791177230bc362882f281a2eac2808c2c98c7185412c8cfb143a11dc90a8c570d8a27e450b85010dca217c40b8c62a2932dec57e4cfb85fa547c12981df288e539a62bc6152a352ede5cb8b7b8b7254ba40cc2590a0620165bc86c516f5080e13e8202893b0dccaa34203893a080c5ce880504b2140c5db4805893a2e745cc45038aee315a16dc7170a060b6a101c49d173a080c5cc8fcf177611dc29f82590e3e157493285b30ace13342688501221604142928819100a4d641b78b3898c720bc616c4770a7e041429285670b55080e12c8bb517324f445dd847704052ed638d9514973b096438b8503101315742d9449d893a20245ce8bb5176f2eec3ed8b70976b2e7412c849d101215740908159019e2ed42a58b70976b45245b84b9d893a20245cc4a0d8a1a31aa404c82f024228344048b790fb62d42404c82f020a096423d88090fb6241a58dc717238120265a391171032202467d836906da2c4c28683dc941b2d645ce8b8106e611d49ca94050931127624e89488fcb04648c7470596361e6a343c2590af71c6c2ae9278840728bc57f82fd0c7a1af412c855d17ba094c1018bbb0a7e34143f287f10936033c0ac81050e09080e12c855d02420bc417a81df047646242bd93b902b60fa40298c2d18c6080a24ec259093a2834a6981190d0d2c76166834a8d0f157437d94fd176d1276343849d15b714fc48b47a3a4de017229ad4b723a9127612c855d0df61a1c38194fd144609642ae86fb18fe14d4a7e8b9d143a2e045758bb908ea094caa58b2106de499c41d88090fca127406787a28f8f1b3caa44535824214d4178831f06424622343c2590f8e2b6c2ae95050df653f428d8a23176a11dca5186cf163a48544fc868716652ed612c8b97176a1b3c91b4b1d966e55145ec4adb8df609642ae94fd14461f1c58e8adb29b9552e2ae9504a9bb1574a82940d95fa28b459b82fd29b92b6e58e847704b2485456d86cf0aba5034a8289f8a81b1a1ca828b3295b72c7428d82590aba5034082954908ee48544fc8477242a552456d521586de185c90a4adb88ee1af45658adb1a09552638b850d0ddd2c7637d82590aba53f45cb8b1d0d9e2ed6509868717252c7628d82590aba503408286bd14262b8c5bc8d0508f62b6e3f887058e0a149a3e3c6fb04b21574a7e8a230f8e2834a5186cf2a0a2e0456d8b9b176a2c7423a9544aa0b1c5c28685b2a947096491bd40d02322ede38b82cd06960d3c18b826f24ca2dfe043858e95b72e7423a861923aa20ec16682950fca48da506c12105e20c5c18c91888f8f1bec12c855d29fa288c50687c7060a0c7c190918915d62874a828bb8941b1bec12c855d29fa) (ReplayFast.packedGroup 6 0x4a8401d804f15170d7400d48c789e22a2a43ecb99288e2f220a9c0b101dd018e32780630e3a054c463887d18c2499489c85150afe15f48c6953b069a4dcc16382430659231e327856101ca1c4c35784b503660e440d7939900e521f60a98063250e06ac0d780350e3a193c43e871303e61c9428c875709e6078c643830e9187231c27888c2990f1c7432787130526321c2ba8729092e230a43ec71d0ac601cc0428083010e02a4a9d887d0699054e031871d0c9e09f42fe815502a60a549a893a29feb3fd46d081d1207d2fc62238bf0a88f2ce45b894471775321e643871d0c9e1c4c1879351009d552e00c80150df204c48fb808b2a8f4a7c027554586c60ff2aa0c2c1057a05f407e5525a5a6206e4f7881a97430bf45d0552185260c3aa88c46f29ef03448f687f696ff020c5bf54b1918201ca9e3c23f03912c5658a853680c7018c9e385572266524606d89eca91f090c33b54539b66416408dc1d12011018e0d7948f00c6158c01a93c70236193ca7385db0d4e1ab4217940728aa0234a294cb7898e32daa47c035035e046ca42952500e551be0bf80cca84b04c40ac53e38d764faa9e3c11b0c9e16fc2ed530b84f60b0a969c27b24e50b0e16182baa1633f04858833520ad3b761dc8da694f7155c247811f14f62b26a78853694f7155c299811f003528bea1284008237046c37d864f18c20b660d78258833318444fa411b8c9e046c38d81af2615046e01b811b145e046c943803705b206646438a7b0736158c5648b0b0eae0da489994e71dba11cc247881d2a22204c9698b129dbb036c14a8cc9059d2b262de864f0daa44cca7380db09161ae438394910d3529ee643811b033207dc16c864f006e4a1c00b838106be2074a1e81a50cd2020c05488c10d36013c38781f11616163490a813102b20a4c9e38aca83e31b5426d952109ae09ec5a4411b833207dc16c85bd0c9e00dc27085190ac20e441c184ab094206940428083010e02a446086950d361c1c0f894b102b2046c00d94e7023e030c35c8cc90d8217cc9f18a7b15922dc476e8bbaa7c71aec371885f03ee52b4a4787a515130be417e8a88945f0e0c0d5930e943b44cca739540833306640d7928727c5066616c85bd0c9e00dc1b4805309c214642b08391070612ac25081af034a020c04380a90d361c1ca5881590236006ca73811f0d721b0451786e310be1fb45108a09143a0fbca37411b802a06640989521023653daa97c6d729a61ae216cc64f05b207dca97871b26171a6c98a930aaa83036c14a552f85b207dca978519250e2074a068b32aa230be417e8a7c966707dc589951116662c9459c85450c821b0c3088c3caa5f0e440d295258152547e3ce8694aa37008402255158c9a081aa84c611166553163e88634a97f5314a5f54f789024852545c4f51515204e40994f6a9f70b04a77c0c70d714b4e320916685b300dc943864f035e0b64054807304d610941c8823301023184a7750dfa1be4b4c87a54ef8a324f8e40e88a093e70efc1eb8d8493e31334268915c93df1b648b542d98c9e1a5434d870f05b2321c1ae84530efa039489989ed823e056216cc64f035e1a6c38d870f0e0e1a5401b92870f3a01cc1c883812266539c06d82d9052a0b3c06d93e10a2e13cc0ac881d020a047c4f989ef13da4f8c4f854ed81b6006a16cc2d908aa05ec08f858aa9cf09fc140801aa9bf27845108a2f13d652b417b947323b31aeca6b91d8a9a70a14a6944cf89aa133c35c44f389e64fe2a6eca21143a15a450b411b8b0a120408d54d3850e006a7ecc6770d2935f681e8d9b03a23fca6b3cd7d1fb2075c6b34d7d83a607546be54c184820722a5bd1b3009d528e81290b305ba3d8208dc5850aae14dc08d858d08aa1a5216cc45505b2022433b546f8a8e51baa48c04f25ee0562a39c5450a8e2d1aa37c63f083d511e31f94ec9233246446f543b9b1e40c40e88fec822f045c0ab54278db2122c14386b8a61f1584884801b01ba12c2630c55d18c12c3e371930f161d50369fc94e129bd4ce69d0858b0b0a05fc99c53f996722e642778bc8a78f419c81783351f2123969e388e4a7a324ac9dcc56912494e5636d86b8a4cf00ec933839aa41f01b4907526784f6215a7e7c0f918e931fe2ae8c7e817f02fc06086b89ae73f3c7e981d51ae548de9888b2f0c222cd290ac5570a61480e37091898d8a1b0c5d34fcf83a6075c6ad4a63862e298a67dc1bf03b52ed62ae8c2a96ef4e54a39491991a6139c46a490b9216139c48c480d806a01ca29ac2030a6a09642ae84e10fcb1c7c2d9453584b22ed43f2880d0a6a096410184e114460a0c2ae8cfd01ca0a549cd84b70d521acc2418369072618745bb927b1a0217ec3628ba68a6b096410184e1101a30bc51187e50506157407287bb052a4e6c25b86a90d66120c1c98b770bf614d2406c7e51446080c8c488b3101a13847e78283128e238467d91d58a7e24aa406cb9715c6094c17e861523aa203441e81df0f96509c61c51898fca480c10143f787ee45427e7c12127463f3c18f9188a407138412c89490e2e1f223f2c259176a1f928e0c43507ef30841fb915a89e7229427988a0a31f245c27988f48fcb1f9451188bd2406251a8aac5b9224d24268aa918f09e624228c7c8e722ab139c2768b12a293229427388a69f9f09648c785aa985f)))) (q (q (ReplayFast.packedGroup 6 0x241402a88b0ab8756fc0a0871f0ab216cc25585750e261c7c2ac85b309f61384ae1425d84ba04a4adec00f2b79570e31c81470292249436294d09a4f396c72e83c11a4d15e61e088f485c709dc171425d82f61c7c32b86590af20e7400b825c8af305ec38f800f04bb04ac2bc825d015a298c1a655c182fe0402adfc71f0ab200c42d98507009956f600b839ca6e305949b880ec8f7f1efc3a84f9f8e2e16ca465c0a311953e767cf8f9c833b067411c81c6ab7702ec96680faab73470cadbc02f2b6b0214023557baaf60734063808901f556ce36786d1039a0224080446d818611b2ad8c1b92b5f09ec16380390529105e20b8206ab5b23540c2888cab57238449a8185113528ee1de8a3a8b3f0d74a78444f889e110c2cf55a9817603faad3c17d0201569621e846aab4715249134c8b8da2322aad0c5c30bf5567e07291a8ab3b1acc299853706ca53c2acdc6f90aae3232accc45107f9565e0728c7a914b22ac27888a4ab2b452445847bb84f61eeaac9c55f0871564688484aeab1f122c26d558d858e46a2ac5c2fb0f4956262dc87d50b99561e13295858e3a0d328cdc6f923354fae35d854f05fe4faaac1d15b09ad560601e8a8aaaff531c061801aaafb17ac2f0907e8c530294314557b833e072aabcc173097a054a94cc44b253155de21f84bf253155d62228357075155ce059816302214c962cb816926494ef606193bcaae30d4c1db849706e91d1e3a3933e9f073e0c7bd84c71d854dee2a9937aaadf0e2c32b925e8997151c3d2447d816211f4265506da0da17ac83153b58a8e4ed2ab6c277053d49ae04d818724d60112ab5c38b25cd55a62a68c3caacf131c9d8556584ee0c1c14f55638c9e55861c5925e984310043288c20847b08f40d192a499a310fc66851038a7a440a5f8c56717e105762ab815caa0b156ca824b9b8c7a2e6aa9ac55f2a6951c638f9264a8c7518ca38555f8e2a4efaaa5c63d0ba5305e04a8c16992b154c64a4c158df6552a219c167182910c62198711086155760b2815298630f3461853b199a20f048b18825001200049d8555b805e1f0aaacc6bd0f490976131825d011d555e2a08790aaab00ec8bc80e8aaa700b40255551906a174aaa7c03b073555361408294a9c306142a485a0a64f4c9c34854df99760c54104834ca96f021c33953218112022c3394edda642368476e8db2a8cf03dc26d545d81ee0b0286dd0f921b60f1c6d85447a9a627ba153c2a70d7150d61208692a8131aa435580cca7f3029c03953998b7e0e0c2ed5381812e000a9b9c53f28b94d8635a86a7057d4bbe2f986b8a3831b5c2fd4063835e018a6b6c5472701321e200804e943b006c08e94c683e312241b341ed8db250220adc1b31439018e0f8815b09c207b4a42803d00c606ac072857ba21212c2031c1ed03e2018c97794850c9e15ec6438c60971353b40af425584f633320f6cb8902b613840f880630c9e07b4977871b18c21be48e085a883db07b4031864f25de1c6c2bd8c610df201e40d99467009a52dc02787530a3e07cc3b48ce30c5e09546b652efa81a056a8b5c2ad0d7108060f1820082b7193c0ad871b03da018c8b5914522a20e04a1a929f226145ae327815b0af61c6c0f6806318c21be4a33804f1182338c2c990178e4e095428f4e25872210e20adc15b171307c4072806302bd2d861c184830969056e0ad8948968b1b548b54b3396662e242a38b44966715142a58b6082b7018c0ad825903e64bbc1498519212a405c8178e2503f62cca977c06303e2057a939d4731716152c5b1521583020bc2599c62713f1056e0f881ed00c6193c12c8ce3188a49cc027871302b61a3ca1e415ba3fe056c21a8c6704b2338c0278c4525de005c2df8131242a1db42c692d329be2ccc28c881ca5df44cc06d815ea4e7193c93992ef0b7e0e042ed52ef880a44cc0aec0db023e0572939c3ff0b7e320a933c48724e547ae38992ef02b531160468c449a1700c402644f3852642520f8c1f10e1e0e8a236c17701f907c62b1855d0ac2155c29d870b0e1e07b403191eb19c647fc9b081f12352036c985912b290a1b5c93341f189e6146496481b31a16338c32786791f22419c0b39373290a16f48bc8c67190607c42c2846ca6e7193c959536183da47fc2ab85610ac647ac38780630c9e0a4c0ab813122f25214959cab30d2147fe04491fea5430bdc4f04ce39182338a559c79d156547ae2ae8258a3c3207447a5085807a176a622c08704d507b6031864f0e3a07b42ae8c4483db018c0f6871d0c9e15846224255a3d609540fd872492b7009c4ad4c45988a1c4a0f6c71d00c6193c0f687130e3a31120f9c19703e531160ad815f25424d82463c64f10fb1c7434d44f389e64fe4a7088c710f92c3e13e829483db06bca0681ec918f0be435d824513f6078c890487d918e2a7a0f6c2d90ac6155c29d870b0e3a018c8f0834b069e098495980cf0522036c0f6887d035606cc3278b0f188a176a587c64f18ce33240d9851906d20e6c42b86c1161e42520f6c06305b21c742ab91e106960d3c1308563035607b428c8679238a0cb4045816103021004236cf911fd2389484290172126422c0518225088e1664206846ca567055c8d492b2a3c3158c29d82c7119a22f44598949120e1b1c17c86bb23c14d460bc8130990f056c0af954b017a) (q (ReplayFast.packedGroup 6 0x8d46df8dc11b8e17ac0b396112cd15a6e228851d046e11e41f0516b850e031c8b55699acba3752b4bc23708f15a5628e934cad27026c0225691a25636fab41c51d0436088c23c8dc28a3b1474b41568f87ae375228ec51d2d0f5a1c6df568d814636f2b45c20903dd5a2668c968783aa3752b42c3b5146d1ce617b87388347068c0fa567facb2371a28ec51d1baa02246e291c3055236e4b3f8dbcad07147468c5681898e0ebab3fcd1901360224b4091c322560a5c2ee8dcb078e59fc6e9817b1b761e343b991630fc21d0402280051046373ab40cd1903ae370ab3fc09b098e112c9d88dceacfb011c68c410382fa040ab3dc0a301e657643e0877289230acc35c8857018e4424248567986ae0eaab3bc683287559d62ee8dcf0466370c1208dd704360294221867f0ccd4f7e33f93deace71a0c6e754ef818a53ba425c33f109531f62208c7cace3110c6e7566fa43637129decc09277959b61e08dceacd7059c11087e2acd3089c92a4cd390ae334ab33c0a5076a1fe4a1d86831ba9599622a8672acc705fc07e5661810a021c33a565f876a372401883b300995976052868308dd596e1548dc4a56308c4958452b88a214aab2cc2a31b89594eb298dceacaf10fc6e75655814a373ab29c8731ba9594689f8dc090e7088c33f80a5087e0efc0e98dc51b7e486c6de8dc702ce5944663835106ae4d944398dcd0b32101ca788dd2aca337146de81d31b7e486c6e38167014a088c21f9258ac9f36f40b18bfd1b7559362f58353089a0ec2030c06102bd36b632892629b4336b46d083c1218536b61da83bb1b59592e445889109e22262b24d1a92c8f00e40744a7795f22b0c1838a76ac8b29cc57a830715814cd645e933511c1590e76685951da159065718aef09e22bfab1fc09b030d58f63088a28ac7710845f248a5914a22c2b1cd4d318e558de70682271c2558d61a98cc681e7059425f80f2abb310fc2ce83bd08dd569601e83a0a8771024ad25297813e0f542379349008939c6970846a9cdb2f8492c8e1f80120ea2701c2f502f20bba690ce1f1c0634840e98d1e9c0707540eb8e029c3f387caec8d249ae735cca1d4d4782f614a40964d2da52e351c6aa4d2b9a5a34ac69a81d11ce1032606481289a5739b40e98d2aac67296c554830715c52b9e5568a61060e2b9a4b9cad300aa25ca925c14924951d1e2038746ac630f041da8da2ac5f1db434d562d99060e62b15c63f296558a623f9480ac4f1aec89a519388c6168a886c47509ce126a883d10d2326441a72fc64f195b1c6c6564df19be2397ab12c50718d5588e1c58c9b241558861c593a8ac3f15642838c6ca503141c9cd452387de18fc9408522ac3b19443484e6d83aa075c736561b859a48eab0cc6f90aa21c4aa62c6ab0d6a17d23cfc20103c653143cf4cf38c8e33ca85fc3c7217d4136222835703753cde33985f89cb73cdc72d4fdd9fba178c82656178aa214da975c357088a0ee420792eb0755585609b8188ac2712ac1cf41bb813206eab08d25107554e363f09564800704dc0014837906e4e3408a560f8caa176ab06c65319192ebe31f854f0f492ba64db8549175d25b64b685490a862ba20f5d60d03d62dcab06c01b024e531ab05c3010a921e92b04c7110d214fbe32193eeac0f13741a75125a24a173ab02c0b101e14ebe9d79574ac0749bc99f52d5813255d420692d482a705c40a94c31813e30c2b00c4f1125d57fe2788930abfb19ac3495571805255c29e8d3d11269461e36b82c485cb078c1724bff9fda3bfc14d906a85db0bb45ff9186abf70c1cafcc2f7226914ae1b1852b080957de05f801a84030be4100487b802221eaafac1af04d957ce2af8391095d511ea23801aa42b05ec90a556d837e55b2af8c16b02de3ca2af7c16b02c605bc76855ed813a02840528d52831716640c555eb813e026c7bf4d298df234a202bc141004a025402b864d267d4fe601593f8abd3551c1ae804eabcf479c2ac84fb2bcb00ec257501b88f6406aaf1c6c72371578605e80c10a6557762b084b4a75311fc9d44f5582c605a40b38f5499b3065415a8cd8aacb059c0518660a6bf1b2c0df95648e73441c1838738a1df157c25b4fff86da4d7a7fcc6bf0a9a1e92734ce691ffa43442f590ee9cd339a47fc85df1ffd39a62f185e121a5396e72d8dca9cbf374472f81371cd1396e73181371cb5576eaee95daabbf050409d8f40abbb184430e86231795576eaed8bd10c1a2f32aedc6070c322f5a3c2c61f17a1063e04a8141267e1e140c755d983a23822aebc293069d57561218672aba715642d955d1839a0724155819eab9f02e4088425d84ba1c7c2ac84ab0b651cc6228852f0a59097604a825d0e6200942498591065e063cae6c7870ec60362398c25d0e3e15642d985070a12573439880531812226431395bf9d4a0f0474d47318ab256fc12e871f0b66141c39895cd80a630244c355cb88a214b2ae4c16524d5571e75684c71d35570e28d812aa2bf0d841ce4eb982ce3ae2698c357088a0eaa693c01f0089097638f85590b66141c28495c316721564adf871f0b66141c25595c70b5e050409b813300a6349c0bd8d310cae196412e4d31ab7e1c7c2ac85b309561424ae195c70c72051c0a483692b8a0e44328893b128a1af430b915e8e6334c43988d32ab8f05042ba8c2aab8b) (ReplayFast.packedGroup 6 0xd441b18dc907563734928966690db21cc6ea46619baa19846df886d10e70214043967090db372c6ea86611b7e178c0b78dd71b7a147443681151b8608dc0e08dcf011e373421f83bf08aa0d5c6e983ab227620e208ac1151b7d21b66e58dd50cc236fc2f1884b2ce6370a425cdcb02de375c6ea8dbd0a3a08dc0e08dcf011e3734b46843f077e11541ab8dd30756166492887f908d233dc34cc031008d19860b78dd7048246f20b7cdd502de177c6e5416f82de373a315c22324a905be6e58dd510e6370c3b6816f1ba2372c6ea88731b860efc33d968d1b7a0f6c6e4807f2d3649446e987f9255618aa0b7cdcb1baa0efc33d968d089a36f4aec87f90f8249441d583af06ae12e425d84bf1b9a374c6dc816f08a25a0c330462ba87637321f6c71b2c110c8e3f083ac85bb0efc21f818d265e597216bc43f02ca0ef425f8e6c8383114cb4b416f9b7a14740b481631ba636ec22893bd0a5e161a03fc43f076a21b2024cdbd087e11546e9965f0b325a62000cdc5052e0aa41518db90002371a005cdcb2cae4afc0248db92d1e372c03f8dc7001608d41218dc32ca6375a005c16f1b7e002c6e2829700fe371c28e8115181d002e16e800b1ba501fe0248db902de36fc16e8dd30536002e16b800b1bae11540b7967e801705bc6df8dcb00fe17ac92a9251250a594c0e08dc300160eac6e783c109ba346216fc52f0b1d0b5e16f8dc3010a05bc6df800f05ad0b7e0b78dbf1b9601fc11b82311bae37042f591e30d3105be16f816f009236e411f8dc702e259d20b7c2dd1ba60b7c11c8dc10482375c03f82331b8659540248db9047e371c0b8816f011a02bc00a851d270e0c8a0b7c16f1b7614bc3178dcc85bf01246dc92bf00fe02bc00a83ed02e2371c00a910085bb4afc0248db902e6372c263862a82df0b746df816f05be375c16e8dbf009236e40b58dcb00fe02bc95f8dcf087e371465b922f1ba60a5c14d884b1b8d130628d8b7e85bf372c8e782df05ba36fc0248db9046a371c14d92bf09810b7e95f8dcb05be473eb298dc285bf01246dc82dd1b7e13046e2829b1b8e0b7cb4a44c19b9611340248db902d601fc057922e85bf372c22680491b7205ac03f80af052e4afc91742dd802a130416e965526d2370a16ec1050982473c00a91e9047208fc1198dc11b8e370c16f82dca3d31304b2851cf9b96012400a851d087611342258dd71ba609040e7808f050e0334247848b16fd4406b2c81c685bb0b742198dbc8983372cb2b8049020a440412092bf0be236e40b58dcb00fe02bc00b800f002a1474608876522c6130491092911ba612e422a858f091e54bc0e35101a81253142fa86b30199303e9a68dc28c5701fc0578be08bdb110493e45e7ad3e370a260c015239d0c8e93e82df852e072a16bc1d12cf905be08a8dc2809301240b78dc3046636fc26e968882df5a840248085159d04560e98dd480935a8c8808dc7297636fc0618dbb018a01fc057800f181e10ec95f91e91b82372c1918dd708aa114c6e78dd31b9a05bc290929506ae1d9492a86610ef6494414e811502220124aba83f505ae0b7c2f385ed09810c8eb298dc31b8a0bd419144c1898218ac9aa51e9a202371c8f48dc5054a593a8f4c43b018636ec03f87650ef647a46eb8dcb2ca6370c00a968a809310ec04383ab1046012468c51e9815e005422a84531ba63734b378114a203030c6dd80c5015e005418291012c9a1decb51845508a647a46e956a3a97659fe6df8dd52ce314740e981d51b8611e468c51e99b9a045416e91e8acdb10141ff85550a65593695f80c31b7605b403f87651b9e10fc6e55101a2024afeb468dcea3d3596c6e051019bae030c6dd816d297636fc03f967124aa49448f484b91b9659348808dc90766342cb368d18a3d3030c6dd807f02da52ec6df9671257e47a4b3f85e11ba959fe18294bb1b7e031406180150a3a596c6e08699052e0402b2dc2f103e952eeb2d94baacdf0b440fa5651802a0722a5dc015038d01feb51821b002a071cb51807f1bae08bcb3f423da97603d203fd6a3043602bc00a966f08aa114c6e78dcb1ba6373403f81cf052e4a5411e8db9098e4884a5dd1652ae908f600a96a3043601fc0e78c110186031c15c82b51b8e08f4b2852958782597c68c521d850e030c15a82f080ff59bc6e584531b9a0d5c22a8dd31b9e5a8c03f80af002e003c60885dd1baa0efc1d587d9243a4a5416894bb022a4bbc0658dbaa52b59bc2ee84531b9a11546e98dcb2d46086c05780150a3a07d46e082271b8e0cb494a8297183636e2b37d6a304360054b5381f51b82089cb378dc6ad4f086cb518017001e005460894bb2d4e0724977c5f125dd5a9e00b82d1043602bc28e80c7091e032c2458db9080a36ec6e686770bba372c41b858f1ba55a96247858ead4736fc1128dc1043600540fa82251b82087c6e1822b1b8e005c00794bb05d64c7ab50cd192d3f075c6ea4c7d82d231f2b47c1651b7959461138dc0800305c4b4680012d1e1cec3969213244a03b40048dcb087e208cb3485dd2ca15a3eb46968f008900060b88005000203b43b9912b0fc217744118dcaad3b110c1179254ad37372cb4d85df1ba95a6e6e58353087e0ecc1d592510ff220e433d8dd4a55737246e58353087e0eccb46851d08a25a6c6eb8dbd07c202ac23c8cef2556))) (q (q (ReplayFast.packedGroup 6 0x3686334943c9b3f369c6d083c5077a0edc6cf4da79b4e42ec1e783c91b4942ee85d83d51b39369e6d390bca79b038c06e9374a77b19541c3842ea76311cc35993d5093145f619b917ca327151c8c953878da213fc377538384b21964a3053698d9655b29aac71d04d20e8a9a6c6cf27d24a9c997c241238507960f28764a50b191494251f38b7a4a9c2fa82412cc9314635f8c50a2db142425848098e3e2022382c54302121c12678ccf10dc144de32c92788f230c043238790a23f1c6c2ad85aea22f0da4a424da79b4e4352882c6f9090251e443c51038c1a260280dcbdb0cbe2f727ffc30100aa153c88f820683eb17140fa4ea1870e4b9a472c8e5226e24326eac03b2c25337e27d85770b5517be26d80bb18d108fe30685ee822b0afc160823f022932d611a826f010632d20e7c23f039d32060ce8c3905ea08fc414c17906551fc6284916c8f5f095c81845a18fe2205c3d788290286168261dc27b2a492d8e21f846a8f7f009c1ba87bf00b12d662718dba96a32ce459284eb16312c768c695848c2f134c23646158c2e185459c4ad784f61ae2565c455291d28be14982c093bf10fc9d8468f82ca0622346c68f0d1a1c4a4afc4d32b810a1635a8287050a252e92792e690771c6458e482d905a253417b894a905b0bf417c895e904f0c0417d89de901711446ea47ef8d7e3202298c129025e05ec29847eb9bbe3c423efc0e101b64dd23ebc03b13ad1f4621c8555080a10c203ec71f24f101ee27b880f0ffe484c3c383a900fa01ec0c447b3844e08ac7b14799860e2b2a3a7c8cb23e621c231ac4470e9d18ce060940a85c318d43d982e08c3709ec307c255292d132605e812a883f38042078fa8883b3ed42078dfc883700cc038413f827e252420d84ff1249106e2af8907027e106c4a4850b11e9106e2a985590a76106c27084b912564f444a1847b2036202c264441b8972129c2a985590e2224d422f925f12564f4449e836d187504fe09f855f120e154c1f7892a827f15642af889b027e241c31f853b09c2106c59284fd17461b14a688559060228840d794e3177d106e44d813f11ea154c44d85590abe241c35d84a90a761c3c38884e109fa16149e8892b124a11ec8819105225e050cad5846306023a844a388b304ca28ba09fc55f027e106c31e94ad035e2da220dc5590abe2d8c25384a90a76138420d8b690b72186ca4684e10d8e29449f182ff2b1a2b5a20dc55f0aa62d6435d853b0e22106c20e87af187a1fc434f86c70d8a520c2938a5116a216f4084948b153510762af8301035e282220dc60f0bb616f45b5413f8aa6129c25484e1083604fc495441b8c7e156429d870f0e22106c2308bc7083a2efc2dc861b06da3ffc419883b0fa21f7c319841f0cba015434b8a2104ca4fac577441d8ab2106c2308bc70c7e52145e1860f0fae1b0c29d83011879106e31f85590a761e6420d841d06da01545df87d7835e28823ccc6bb0fde1f5c430879905fe2bbcac6950e827f14ec270845f0c4e18fc35d87eb083a04fc34f86df187a219c0a393f0827f18fc09f8cdf026e52ca09fc147027e168c41391168fd718fc35d87ef0fd61f5c4308815105a1e6436f85a302721a7c88b48c5918a1bc25e8c48f091a44ca425d5ab1f21182ea7395470d711816425860b0c0a186c3078bca8c0b182c5e885c90c1618126dccdb90c36521a96fc64327994afe2788c3ca4b358d422692589ee308a41178f709b5b194c6d652ab805e013294ac2fb29a14a162318684a443157ca7e520f8ca21c6c88c51e98e3a194c132869aa373188c87791b8a3c70e4c9ad51cf8e1e10e289dc50107c944062e185f4a1df21943ca81da93df0a840e1921b2bd227bc6694dd784f616f4a924dd586ba101250fc50109b1281e5158a1f08c6281a488d6011221374e38683489ba319ec33f905a9b9f2efc3218bc69b97372c499891509c6248a6e6c17b2969372e6e4951d1219372627893c49b8f1aa435b82be9b8b02240e44da79b420f346d34c3b8a8218fc1f78c3b2035370e23f95f2840b0c0432680550a9e08126e0c38521dd36fe1c584b30d664b9a069c76301a536f60f190249b7711d41b9854b093136e630d85d29a330e1428b4d0989ba1a6a683c61d177d34160d681a7003533de00d910906fe5772677c6bf1a0932de32c920e98231ad435382bc8f3f191c32f85bb0f3d303e054803500e649a42b192df189a09ba5f1c3db261d18ae050862a8eff3adc09b8dda8e9b110404c840d0a4204443bf877b053a1d341fa800500b10fee29083fa95b31c3c0af487381462f8a425cd071a124e0c59a45e78136559a024c4250349002e104826c8003012468c96870016212c6df80491a32373c00085e690db065466940018092000468c400ba592002a425c0492d11002e02480ad0015198627584f115b11476294812a82df0a34669400b809234646ea81d71b86375400585dd2d22002c2f18dca8017012468c800b0a3a30440ea8dbf1b8a33bc9648195055610ec15092bf19a637246038dca822b067c0e440498cc2177443680491096370a024cdcf10da19842ee8dcb02de375c6ea851d087e0efc08a8241011e114c0248dcd0ff20d5cb08486d8cc217746e5816f1bae37540058c11010a02ac6e18dcf087e0efc4368dbf0be6371401791c3032a0a8400d92ef19a6) (ReplayFast.packedGroup 6 0x4342f88d0d05321dcc91987e10f0e14ac86e88cb0266050471d820d254514ae2ee843f0f52543c1d7835d097e54bc29590f89a1b3aac74d843f01e633ae25f935299131374adb91bd07660f6c3c68049021a1b5c2ee8297039600bc0ca8ceb29660e1c13d929b19a602bcb338c89243646a267fc1650532571c07a4c8981460594b3f829922ca3222675c3b307b61e3402495b7237a04340d782d699131ea481090a521a210f499d47a9887e5a2a16bd1bd0dae00bc0ca827b03064a6c10c885725de196488483a0821b1b5c0e583db005e4e247b685f503721c4432c86b30b860432024c0a302ca06540ce92c9038e47149d28085043609042ee968505ae437481290b321f610fc19a867f2d3a1ea492881f703f65a2c0248e4685af028c0b2859d05ae429487183350886481c98d478d82ca072c1ed81951d4a43cc86b80b1097e1e3496481c720aa086c12080a117c2113487b478d83963a9414b84dd0306390460c81f72306408a0e5c3db191233ac075878d039643cc86b84bf017a3d74060802f008e060c0428e41237a04dc8f880db1119072e3c680bd015e322467581652b720a5c1ed83b301da48cc3c381cb21ba3d642ce93d5030638ea0e5c0af02ca0a5c07687730fc2028c06080bd050e065421f81cb0bba0ebc25f8d112d124bbc87d84dd044641623c6cceb2b720a5c64483db07660654ac096810df61be46868cff009e4d4421f93c70bba1e32b40d5b9005e5a04023478dad161f748b180f30f1a3d82b45c3af2cf212fc876568982ca10fc16b922f01723d82b42d68520955a060ca80852d125a02675d5b92d1633ac786921b1dfd33ae15a80bb05660ae4675886cad1756e4182968b243e02ec15982b9010e57a4436568b85263bfab44c6d723795a1e05d92cd01f95a1682a82d720b132267d88fbd087e0f6c7e18c89005e065426e95b9008e3e1414b8085012246f436b9681015e0a1c05d80bd01823b4c7a092ef097e05ac7e5822324f95a061488cd29edb4e241ed8f6d0dae17d42e186ad0d660654017827b037207dc1d981c5052e46a426e80470306486cb3a808704324a949bc92dd024e02bc16884052d023e847d88fc31da63ee40b89683897e08f2b40d6811e463c34778844308655a06b3f8c191c8e390471d8c1d05ad59fe7498eab1d4a3a6c741822105ad3db601781b903ee0a5c7b68eaf23523f2c0c196751c963064795567d869e1c34b3bd2dd043159d615495b89edb0a4c84e4f339f963ec42f58f6c9e5b12948a94ba98a8216ec32f852296eb10ac68944e396ea2f145d484e317293b060b280ec9d73059479d4eb39d66058c0b58ec09d673cb4759416d82da05ac0b281711e6505b675c816302da3b1a75cceb91d613d0e0b581651e8559ce81a950f2075499e93385aea3bf44a48ef82bcace3139c4895601ac0226442a48b5ea5b31aec96c566f803607240e3848f1991599e22994c10a5a123c977566588a60ffa90ec19d29a64b74201921d2cbf049cb2cc48f0199307e05283cb2ced0ba6a5d8c1f17ed03260bc82e90191595e2b48b18acab05a40b98ed2aca7594c7de859529b157de01695f6aca7165ca6c56518a9e152c4be403180620e82b27c605212959362a788f6ac7f4274abe8feca85f50bc2a6854b13254386870900aa7bf110c9ef5023a04639040fd9054854f534c1534097804a025c0fd9639816604ec42d4877816221dc3c65635961e46a419253638e36156c34d8435015210ba9afc4bb097a3c0a8dac17b08a246d400b929e885f10d49b1842e8f5b114c29642e385c61eb49af563182f604b272cc4630d15395e36186110dc1270e30e89c2930318444c04e559cb2395c19a8e54ac2b03dc06654ff835253fa4bac62312e947bea6991ee8ae314842238570a3df1b648f79638ac231034b08561388fe32a2b08c43d020d50b62a4942cac1303349ba56018a8e153c4dd55eb97ba095c57f42e3860e0b8aaf3c9a30a922e2a7c3cf871efe19f47df4f878d0619ec7c355d9972e15145e355b38d6a0a1ca7f55a18c7a24b2ac2c3351c5e306478355738c7618f449c556dab7a12d2ab3c22b044e3f32a98c93111ba061444b53c9978a4f244e4552d8d561ac435b81a28207031408155258a6214da530c6c714c154762af8aaaa7ab058c9ea413f8ac204faa87c44b2d010b5e05182d6aa1b028caec54fd877e58c2a7dc6d32b6508063208200a9c70594b1f4629888618a253dc01514f514d62e48534840717241014c2f8a0e30ba9c0c16d270134f62228d3ca2db15648b654bb887e5a12a5ac6d52201469610691a4a96700bc0dc54978abe54c280bd219202d2fa63288be8a91f0274af54d278126349aa46c6d52b414a6625d9298a90f04d4ab94c7189fa31c2a1fc651287d31062a98c40a90711fcaf351d782ee475aa36c6a50d5a17ec336481b84f6206a947c6d9251d4fce35f93f2a8c30a1ca7d533988aa4ce2a1ec64d2a19502e36785f6886702842194a7b801e29eaa04d52d1251499e2a8946c96131be4933490992122c22930c55b24c1312e2a38c4aa7e3165483253e98e3a4c526e6c52f1b991f0e01c87c2a7ab0254b0a536782d64d9a0e5c1cb03920a5c10d922e981f084460750bd806e0d74212839c8a3b05ec05e81510a390d0e1a18712a17714bc8ad4da7877258d2333c1750ccd)) (q (ReplayFast.packedGroup 6 0x214356929b0be903ce07595b9005e011c04291bd0dae177414b818309ba21b442b80af017e02f406085bd0be24c040dc82930d2a036c06f914d26c20d6c32c821903ea0b44a1c80f3053241e42219080853310fc226909081e7101c14c830d097e0ebc3ee916301e64a44798430d9f22059484b902f2116088c9ef4299880e024404382992cda2fcc2c8907908d21fe49198ec11f150a66612915116fe0a6441b8c8509c50a66ad58be0800703ac01795b904f6011c04291bd0dae0c1415f8293005e06540248047010a021c8de95b90dae09ec18295e910ae000c0d1886d015e0f6c048818309ba0ecc08687470532032c95242998bba0a5ca9792ef199207d40dc82d103ee339c14c830d183210cc7428e810cf659ea186c17115e23f147c08fb7045e10349ef429982e2000414c8af11bfd0a660b8829915e21dc470e81e10619339e6738df90866385a673c17119b23dec7318fab04420094b084cd98866306473d41a3a306596ca0c81a303d610123a3c02f008e02148de810d000656e436b827b010e0c14af4885710da05c414b818309ba0f6c221843f18b21d7490e8fb31c7a1d1c74e4c59887a10fc74b8e37219a3eac0a088cb25ca0a62001d5b9005e011c04291bd0dae09ec04383052bd221b40b880eb0122060c26e83db19aa17c497780bf019604343ae8c59087e10f47ab8e372086407c0018faa98b356e40178047010e0c14af48085237a1b5c13d886d07b613740c180eb19aa1d74057802f07b61374adc8183008e02148de80eb060a021caf48cd5052e05c4076876b24de02443c686d725de21b406080cb021a48bc11096371e92404462c8e7299ab1b5ca6293890bea0afc43681b90d660a4c8fc84b1043219641ad4c89a62e0d5c7798dd90bbe06ea642d0450cfa43625f0cf7b1f5e1a0c2714837a1ca43547ad883721e12bc667580ec8f7b1a0c75a86831dde39347618dd91dd217ce09a874c855f3c3c76d862f1e09072e0b287bc82d710fc221843d21a504360e583db076600bc26e95b9008e060c14b80870122055c57880c7021a05ac0b682af053237bc9198787030e27bc44685f321520cd482945f38be612fc19a904493df1b5c8f8930113de371a157c16d01623cec7dd8fad1efe37f47cd813b097e4e0466a888d047a3dcc16891f1090e4ff47da416b87660f6c0e58af1005e13740c180c7021a02c40ab8047012256e436b829724360abc8dd914d10da03343598485091617d43ae8be11e763eec7d68fb502d65a0a5f0c165053248cc3c38def211622646e48188821b3aec7758de31d9a058c08683351e0e486c77c4af18306055cadc8297032a00bc72e8e67000204dc5788e512cea3a1a578c1631d323a8c07580b9097e08f44468e9f23e2122c54541cb87b60ecc06381cb1ca23a8c74c84bf15e2177426e95b91cce0a5c07987730fc255d41d78e9f089a1d747534af1832a1ea601787a88be73c1c25f90a28397072c06383db005e1374adc8047190a3b347dd8fad1efe0a5c13d91a9010a024425f921b055646f4b028f9b10da48cc0b8822101964954977844d1f7d072e0e594b3032a493c065837d0bae00bc26e95b9008e021404391bd0dae4e242f9860a8397031c024802f03ee56e40e5830509ba2f840238183010a021c8de95e90dae14ac2f8827b15e114ae14b81f70d2a4e24295867d1c4230647924be1852e2f820e5d5b9052e07dc06381cb09ba2f860c18eeb1832386a0e5d5b9052e031c1ed83b3048a072c3ae85f31e0e428c85490a701620594b4145f3832a53042f885f3048200bc157929b15e31ae4065886c83970a5c0fb81cb1e4a30640c18e428397091434a804907b60654111867d0a564e2492793c7015e072a295c29703ee56340c191a929b6486cac2849195e2187457d41cb9e0e40dc85190af21520594050844d097e2f82063c1952cea1242024c049018e072c7914491a3520a540e393a5048253120e5d675211d043609a80b3012a00948fa40c78092072c017819509ba0434a6082410be6470c06381b903ee0b5c106827b008e4a6c8d48cd325de0244b3a80cb1ca63afc6f380252c71031e086824123860654a6085f10bba17cc26e8d0d0766072c0248c89087e00bc1be85d9070e031c97495b3249e509cb37852b0922394c7908ef11d7e59e405287d924de31646f3820d27f13166012813b19cd031e2ec837d021a09048e18195298217c426e8d0d0092322401795b3249e316466c80c7009e54ba62cd24f06fa53042f885dd048210fc1d98c591e423bc476f94272cde14acb3c80a5043a3afc928925502c257c4688c4550b1d04360178195021a137468683b30396012464493a51a22531414a4d11a74a17740ca81c70436471421f96751da63c84786938d2cf134360ca802f06ba1d74688819d038e023468681b907fe109421182189a1b0d746864d11832a00bc086c10d0f5134361c383fe8ebb0d7401781951516530412085f308a617c48e1875d2a5e534c247945499133c6cb3a907e81e3110c33f846e809356e40248fbd032a00bc07887a9ab6a07223c6c171267503c602483db076617743c6843f01e21dcc3f083af097e3f0a078c2970092072c1ed8e6b1f8602c425f80f08f1b01247d8452b86fa493c065952e8093072c1ed83b3005e05943c68049052e3224974913f0bba) (ReplayFast.packedGroup 6 0x3a3c20a8e88812f025cadc82b32cea00bc0238085237a1b5c26e8195052a02ecb43801b0532535204bd5b9005e011c04291bd0dae0244043818309ba000c1d980c70f8e0b2c13d82c92a020afc64586f111822fcc386870f24be10e40dc81f7043216c417585f52b3a170c9ba940705ba02bc0868096818f56e406382a1243600bc0238085237a1b5c043818309ba000c0ca8293058e17cc08283dd053213840d18431061a0bb428384fd221212d435c92ef1992154c2da86951e7a1d1c5af8b6d169e28645ab42ed830600bc02384dd2b72021404391bd018e486c15086d705320bb40d1c1950dae0d8c0d183ff27f606e432c821886c70d8c12a42ed8be656e406382c705260a8490d802f008e02148de8083030613740018195007e10c4027830d07ba138417694d50036032ca1392ef199216d434a8f3d0e8e2db48fd8b648e8f1d1c56a8b6704ae186477847478e8e188c5058ad085db0f74186804f08621b5c0db851318121e8c61c874d0d2a0fc43ae865305d91e8e1868431036e1dc434a874d96e2240c3a3874c8eff1b5c1ee85f52712144c0fa81b9181247e45fa4771a5de0f740658513181204a22f9d5b9018e0a840178047010a46f426e8003032a17cc94d92ef07ba44243bf801b29aa12343b8477f800600bc0238085237a17cc1ee819509ba4a6cadc80c705424bbc88482930b0e5964a1387718a262dfc2d8875d87e21c449ee474d959a1b148dc474784ae188c7784667920623449cb8889120a23e417f86c523a517ce0178047010a46f4adc80c705420a4c2c386d70be9161e35996088ae31c24974821889c7005c065860a861b377c3f5830d1bc1031e0638311ab7209ecadc802f008e02148de86d7057e0c44248d375017a0a52188c02f008e46ecadc8085237a1b5c0438003032a1ae414a80cb221257dc31980e9091a05441ee85f516fe144c9ee8672818f56e40178047010a46f436b818309ba000c0ca80c7253617c41ee827b25de442414a80bf0c6603a48c88512818f031cadc802f008e02148de86d700064e240dc81f722020b72186c4151e390b7601780470122021c0c184dd1e2a3c8c7788de71da63afc79582dd004e058c2218223020d031eadc802f008e02148de86d70122021c0c184dd00060ecca6285f5012e0a542e1937505ba036c06342dd880e377c1ff8f11082a3782063d5b9005e011c04291bd0dae0244043818309ba000c1d99389298a17d40dc82bf0b86025c0f080c70cb21f42063cec50d2a0ffc063859111fe186430e93c883c356e40c184dd062a59f2063c69502d611a43fc9251018e1a0c48140c79de63b9c6d38ee4812f3b347928eeb1e2e3aec789822302c64962024c6592289000e1d9802f07b6012426e95b9008e060c0428091237a1b5c13d829910da000c04b80bb017e02f42de85f1260206e4149869503ee037c8a6835b080e3be406385911d8a3b8434184711bb61dfc3d187f6818f031c7798eed0cf6138a04bd5b904f6025c14a410d9d8a3adc77b8ddb1dfa1dfc0b1874c818f1a0c2718efa812f01240178047010a46f4063810d000656e436b827b09ba0a644368091010e020c0c183db0766486c4f7809705ba078418696a525dd0c364f7938919aa06e41ad820f22a24d042c342dd805e011c04291bd018e56e436b819504f6137414c8857010e060c1ed875d034633520f0d21b03c23c2c7278ec71e063c247828ddd26be0b5e012814125a9078690d80af052e0b5c97780cb02da1ef418682dd03c237c475e8de51e3e1d3479342dd9bb23bbc7748eb50be639320f0c59d066a078416e8f1883c30cd411088390ffa0784188430d9d863b247678ecb1da23ac41109643097615c216bc5ab27121a540dc835b0592563465b95ab1f0e138c7674097805e0f6c0248047010a46f4adc80c7010e486c4f7810d00061b5c0ca827b09ba0a6442b85dd0122020c0c183b31b8244245f18c7b27364bbc29685872b1a05ac04b95ab1f0e3b0c76a8ed10442199a079c683066a124204bc16b1e163c3c7638ee31e063c147ce816904463222001d5b9005e011c04291bd0dae01240ca827b09ba0a6443680af10ae1774048808701060a5c0c183db076603ac00180f3021a025c35985bd0be24c040dc82950d2a486c66a81a303ea083c0b581eb0e8e4e6c2c38f9d05ae3e1c49842d782ca0b5c186474786b6101c8a885871f3a11a43fc92512ce60b5e3418930812f00bc0238085237a0ecc1ed80492b7209ec26e86d7053203cc08680eb10da02bc14b81830bea1ae4a13875d090a032c24782d7012e0afc5bf817318b21d1a0b9c0eb02ca57bc0b98f3e8e8f0f6c017804716fe16ac8a6818302ae177426e83b30ee21d1cb259047209e306c82b47719be22bc472d474787b6060c0ab85ab11220f6c2d58683229a060c0ab802f008e1d1c9aa96348e8f26ac4d984e30ad2424a04bc3b307b6012426e95b9030600bc02380850106021c13d91bd0dae0a64436800301e617d4a13875d0d721214065848f05ae055c08680eb015e177414b921b02da37ac62c830d0d06025c3e3876f0b0e3e744dd409789ba56e414b802f008e02148de85dd243603ac0b6830d0306065495281af2b1a025c48c824f2b29025e7a98e311d22025c80e430da0722bc481a42d7832a00bc0dc82d7052a486cb2d4299808e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72e3e081cb0a36162c0b980f50ed649bc5fb8e3b1c2e307c71b41cb8f820a749b78e372086105431441a3805e000c03095b9008e02148de82910526137436b809701d60afc07981b90e1a083c378834f06220bd4460416b889a0eba083d2911d7203d2079d389290a16c2063c6d909b64c0435780b98d6e07b2030c1950f520184ac695b880c3123c0ca800309ba041c146921b012e03ac1d9802f036e00fc03082d10df630e41788239033a041414b86d705920f74023818309c2020c04381a308620eb434a93890bea06e435985b50b864dd40fb8a1d03d602bc0fa8f3d083e31d405c8bab241a2f4a05cc6d70bea1acc0758c750b6a05ac9c48431052e177405c80c70396282c0798ad1169a095c7c1441f8d2a13842b3858f09fa14044c4841f018e1d1a20fcf3d11ba107c4cf89b3138226441f7946a883f1aec17f94d10f361a7c40a8525125507d60ce938903721b5c2fa85c303d60f740fa858f0a02162a1d6c6d70be24bbc0f6810d22124444604851283eb10c40ce86d7052e0b442ee83b3271217d40dc937503ee02bc5b88695128a072e0b580b9018e03cc0b6c41f1f7103ce67f87730fc2543c71d8cd92149031e3418f870cf63a1460c8e2081731a546e8905d1f9243f407990b880c356e42478195000613740e58107051a486c2ee809701d60ecc01782970dae071416480470306020c043809107ba0a6427087a3017207b428086b30b7a17c49ba858703ea31d40dc88630d2a02bc0d183ad0432159c0fb857100c218e4599812d0a36031c3b8883702da27244de8463132505b659980c710c60bfcad5833a818f21dc4bb40b98dae07142478003030600bc02384dd05321e8c1ee80870592144c3bf85f50172159c3ae86728173123c16481cb11be00bc36b8097091e486c0ca800309ba0a64146877f0d7211cc023810d0106021c27181830592041c1ee81c50f46144c6048091052e072c05c80c7296644a492f93fb290a18e40b68667849e095c515416d91620bf40b689b51342264c35f912e82db37ac72d843f0f1a199c6528204818f123c90d809701d605b42c8800309ba041c2ee83b303ee15c43a69545018d1dfe2478003012e03ac90d81830592041c1ee86d7038a00bc02384dd05321e8c2898c0909c202440438083052e072c14685dd076616f42f893750b0e07d40dc8695015e068c096877f03ee08642b8851b0ace18e4a1789cd10c621dc17f8771106e57ac89a487795c22a1c56a8af305f65102431c6bd0d7e2e3a3d1c48f032a000c26e828d005e442420e86b903ea0eb20e5c1cb005e1e8c2b881b88f7b1b1453045718cb213740c19676839700bc3d181b903ee238436e8107091e0654001828d2436177404b80eb07661ef43fe84dd2b72011c0c182970dae021c04885710396161c0b6810d03da1ae4aa291090a2616443a680c790c6000406388771cf239f448cc02700b521de19a82211cc639ac8268e64818f055c6f58e93018e39dc341899090c7055c075816d10c621dc6f58e331c2638ac3418d17132121de48c843d10ee37cc9b28e0090ef0cd470a8de9005204d443b49199bf60cd470c4863804a306402d88631f31016e21e840d08d24b8402d48639efa3eac602822110c5072e01781950006025c247921b051a041c36e84dd2b72060c0238083037215c405c8091010e071436b829703ee1aec2ee83b30346138c2f881f50d2a0eb479e8061083a2fd409685670a361dc441b81cb18323e547cb8f9925d63e820e5ce351c6637dc716867b183a072a41bc16b123220dc19a878d1c1920de0b88df31c0220dc9b2491982e205ac0128c19106e24649b282212c223ee248ccf7b1efa3e149758f78906f05c42c88513131212e4913927d06623dc411390148ee305ac000891902e220dc3b8859106620cd44c4922692333a2c7498e8925d63a3241bc1710ee24d9419a8e6a8ee33a1473d8e831cf208bc92c44e3821a138a05cc6d7015e02c405c93750036186c72a85f503da120c3b847fd80060f723f5c099014637fa3dec00309c20f723d1c003290a00bcadc8047038a52dc9c4474d8ca60fc23a3d0ef0dc91c8e283852b8ab212da20ed10909690eb6001871123f2497ca594107891e0654001828d005e1374adc81c505920eb408394850d2a06e494d92ef0ca60f7488483f10a250eb60178047012256e436b829709ba123c0ca8003051a486c2ee8097076612e414c81ed0b7a17c49ba81b90e9a02bc0b280f50ee61f8420e8e95075a3a6220ec1f72b720a5c0c184dd01d63064720852b1c35041e01780470122020c2478195000656e416486d703061374146921b012e0f742708299020e144c884813b827e12d2083d58d0dae0a5c07581950b2230243d185f125de043488893a302da1c8c7d38e671bfa3e6c7d68f7f1e7600a409d938104423dcca019129083a3ed40fb8445020d1c8e3de80b10e8e37bc44b8899110a191c39147bd9cfe3a947478e5d00020cd409b897512ed1e8e36b8297076617d49c49375037202bc0fb874d02ca1d1c73f8ea51d2a3a3c74c8ea7044249623a6cfbd1f4e3efc7cd8fad1efe088c0b892588e8f30649b88e2f066a386a0f6c1ed288d17ce25f84bd2091138e2718130891f0a5413d95b8861b113492942ed89763bd216ec70d0b65043637c86b9091e123400d40c78002) (q (ReplayFast.packedGroup 6 0x1c748c695fd011d168632885a126c537ce04190aa9bdf070c6ee4ded84b229fa6f4c6b90e1612c26f2c13b0965378e37c84810d71378604090169bbf0424b154ddb871a376c1f34ddda21254ba016c38d07ce00b425b4ddb805a12ca6ecc2ff175d000e00183e09ba318fc5b44dc98c3a2e42190c31f0642023a6e3ca891b8318745124d0d8df257a402783e1030630822f8c5f103861c6c932827b0dae1bec9778d0d0e220fc46e082a3052a02fcb244dc1987208248c14d0d84f63434a4d82a322e6032cb244da7852a2f84b244d3184f60a9499680fc9a2f187449e4d0da93654fa67fc04f05460c3a609c0e7182533b62b086b3279a12c2675c2ff10592abe29f8545155d339e30e8b6899b31acc26f4cd58e365872581c63d0c7e2c0a159c5f123e203e41598b0925253296af284b0993b1acc8e04c898f8612d2642c92509ce245a63cc92509d624d263ac37b00353166141831527ee50e2628c2c72b3d2c3630e8b0c983b24c42758920818f03dc0634c198aee512a326c64d1ffd304e06f801a981b15442d94c0b89ce243a602c1c323812f8e2a38545167d2f8605d82c0979b5184aa04b0d8c462f4a580c2ff1ff118ce319948094831224a9c497f817a03a24bec97f161a25f24bdc97b2ca22c024e0c1d11a7518565968b370c2a29044e08864973b13ecb094b0d92fe15245864b9b8e362d9e2ad85b2951f039450c939a94fb1c7c1a64a498cba2e7230acb2d0c2a2cda520c6e10d8e29223ccca8f14822a3c3cc8a7c951f2a3c1838a488a4f078c2934ad589520a523dac6bd1cc1080e56a82028a4f0fbc23d81090f6a149a5afc03d22112c9e3088b26969f11fca9c4b33819a478c00d4b29896a2c4624284831a0926ce83f8e272132423c77f89b320e92bce0af803719812bc62b0815e95c312d414c847f0a2d2b5627080e505324e6c01e926c959b03945874a87838617ea530c1e30e7128ae0839094943b11b40ac4a1981ca1adca89483da3ba04aa3cbc01f24d501d60548074853b32cc127883d0f2e0a72101d36b040520ae1678b0e893b2cd4583849d10562c8a50ad1370a6925ee2a6854b12f525fe2a6854512fd283e15295a693df1104234482b88c6430a400c6c729a11686037801322b504f62b4813d262620ac4008139283504f609e85a1222505ce0b993069383190cac449bd8d8e4b620b9c173107907861f781e0829b01540a6449d9622127459549bb830a23aa39bc7370b4526d61bf91ac9367131c17449ab81c253b24d0c71b0d21267e05d80fc932753bc07e499186a60dd248cc47518a1237e32a83a491bb41ec7f485eb212d21de387834e908b1c7c1a748378c8a33b240ad55110bd1ff638e92108f5f35246c685991b111ea61a087128f4f194462647a38a9e4b623cdc055040d1e3630392fe8f0b095c9f7477f8aa631e23b8d17f0a121aa49cd475d9a5a0504690474d887e0ea2304c6090e991d4607282988e9b1b0c31d865f19e11d1e2638eec8d0b05a40c4462981ca48a4aee45e78d9e1bca2c1c559276515c631d865f0d0914962ac962489c7152461e449185f20bec4ab448f891e2f3430f8b30891f184c3038b2a86470c8c6d790c521ad113635a86ab0d621adc2fd925d2989107e01e8bf8847708eca9643fb811a0cb21d6d1e9020d0c8e9c894fd1b510c461c3960e85eb0e2c28586ef0e1a1c3c64e429d8c0e43fa14cc561096d08f635386a90a16315211cc6fb295e4f920fac0bf094a1f0a0f5c583142a139c50741cba13241fc22581ca83c3552c4228b9a839741fc7c9908f1dfe179c6c741a39f7a390460c8ea482e71e9c1004107820e18749c286271651041e08387851669041e30c938481eb3ca47e38e4918323ab2079cfc70b3a43d2078c003255501860308eec81d7188c3d74097849e2bf2030d047207e415c82790531e9a10241fd40038ffa0184001802f032a1374adc8047010a46f436b8291053203cc0dc80970d2a540432983f10be24bbc0f684a30a25025e017800300c256e40238085237a0a4c26e86d7012e03cc0dc81f70bba02440438183076603d42c8804901d619742fa85c307fe05cc07881070ea240ac5fb8e10820f110c3f087c108de19ec8258d3120a103c6221822301e21fd43f18165020e3e320b9d02d04463e3c84190711c4605942248c0a820f3e246fa89191f1d03ae04b80eb00c2000c0178047010a46f414995b90dae03d414884dd057e03cc0dc8183009207dc04383b32baa17742fa85c307fe42248408d310fb249bc83b9033182638a207ac02f00060184adc8047010a46f4148829309ba1b5c04b80eb057e03cc0dc85dd010e0a5c96681830766068c10c810725ba05cc17595d50bea170c9ba80af01ea1f441ff40f59e86072c25c80f5047a1dcc19190c0839716348448c1b213505ceaea9080820f018426e802f000656e40238085237a0a4414986d7012e03ac15f80f30372060c0d181f70bba02440438297259a0ecc32e85f503c2170c9ba84910fbe1f441ff80af020e12e42c68173039641bc0f584432b563dec7d58df9044630320e5c4c7211a3744839807f0fb2494493787f917ee50ec71f4107839605ac3ee925122c61fe494880f5020e05947a08f2f1e6a307c79c41cba0de07ac0e587510ee62fdc9488dec83d7411471c90cb1f5a088c22481651819) (ReplayFast.packedGroup 6 0x57fc489404d809a345c03083630ab20a142f896230a0e0b72142cd1700c20d8c2ac82850e1209eca668cc8850b345c2de86d72ac24e6471f85db255617eca6983910386378c142834286c7013453f8061009a345c36e83630e121c3438885a9165e176400145a98b7a1b5c61d851523e616a21b1c6231a2e01345c581b303560d8c2de85db0dae4fec13d810d06d22e5c0268bab0fb625d462993590932152c5ab4b8b809a188c3138b36965f1b5c953497589ce25d2513c611144d2c2e27e8c71236e037c64e4ae58cae53fa561c6a70d6a1ab43598115017603f4044817d15c90186030804d14ff188c4c9c61117b119ce3208a268be3189c36e93110c222cba030c04d1a2e1b5c2de85f11a2e0184339838b07c125d631189208ce71b5c68b89ff0dba345c026806106c6144c1f245f1805e011c07885b10bed0d8e36b92a70386000c92791f327c10a162018cfe80c3345c0d78d170dba19cc28b94bf04f6018495581ab03661d5c8848cc880c309ec33994bf0dba145c68b85bd0dae4aac0d581b30eae0434664858500c2215c6698f2d01964f447af8fc11d5236c487883d71061018633986d71a2e16f436e81b304f606ac0868585297e145c9558757199201342ed960f0e220a140468087011630dc137807300c20b1c149815f1716444453f93d11be20ca4858897480c31d5c36b808b132602342c291a9017e454c2f88363026201840eb8d8a8ce7345c2de804d0dba09ec5848673291658a4384870b0bb64aac71f9399072238a4201826d009e52c480b46738b7a1464a0692ab16150a1636b82848be332ec6f643438b7a0e5c6ee4285a7124a9c0e4c1c50ce5013668b81af1a2e193c026871b262a26841f881c904d60a143ce42b58c22271a142cd170c9e013415a83f10e364c540e4826b015609144d082852c464fec92f86d70b7a0da41c781ab021a44ec5bf85ab0b5e1384385853b254e33242f8847324ca1aec41694ad22ce284c5a38fff1345072668b864f009a0ad41f88245050a588c9aa95af2b1a0b1c06781ab1bae02ec05e94391bfa44ac71881c918c60aec35292e709c20d0c1b4853b0c222e4c5618a29093e0804721c3f3100d37f6ac6864f2b5e06ac6eb80bb26aa1b5c6d08df5063a37f215acd17035e013438d8d170c9e4c5434d82b52732156471f94d31c5209ac2d785b309f62dfc37c848119920aca71fc00f072e3222699c611160932269cc85db0d661ab43538c889a37396c1e383bf1a3634ca15ac2b5146706bc68b42b58dba345c031804d14660aca0e4c64f0e3617040e486a70d6a0ad416283a30e360cfc9594a338dae521401e8a33002e0e041af835d248a508495393890c3603c4334804f202e4734671831d2a7528cea42803d0b7a1b5c38d864f0bf628cca6981c319aa4efc9b1810d0cd249a46104e3d81ba577271cce451ebe04dc7e0423183de08c49e5404d809a18444a14dd7a49e311c2ed4c118c222f0a0e4c1c929825262572c5c103923042133c2670d29266e35d84f109ce266c7ff8b4a809b1b7468b804d1c720a14327925f2ac61b5c2de8da1071e0df489981ab021a14b457285131b9616149e8892b120e0fbc8754b8b8b7a1b5c3ab8cc9017e032c6f8889a95cb375c9c493e1274257a256ec70701020e8a4ffc0f1254d27ee9e28b8a8cc3198457284e715b9269e4ff84f113f5266e4d3899a9c733a842df86a7070e4fec142864f226606bc7188e3703064f5a71bc4310fa23114a3f4e3580de49a4a8f4e31858e563405d82b49c5f1b64a33492f912a06144974a3394664b9a716c4a10d7138ae0bc886a9c53563406f91329c4707bc118869a809b01341594c9b8722326caf94c9da26616fc61d4b0b8eae30ea425c7d128ae10c2287c5c118250ad616091bf057d0ace3139508809b1b7468b864f0dae52142de803d0566145ca5f804d273217ec0e180f10eae3772026c2b30dba345c3278063290a143ca5f8517056a00f436b8c67009a1d5c9538cc90542212a287c2b30dba345ca42803d0b7a1b5c03183910702143c58585fb29a6070c078810d00361d5c2c280bf1992032c9e88fc11d523d7c09a8627110d0ace36e8d17056a521401e85bd0dae193c6fb8c9d05664e6423f948b2a5e1c1caf4869b25ea06047e742b5a90a00f42de86d70bba193c14b8e231c5238ac9cc85fb29a6070c0788de31bba006c2c2949d25e657a43a980af0eb20ad43a48c1b0b1138ae7149485007a1b5c3278c6722f2143c58592a701e21d5c30d4e29a90a00f42de86d707220e042878b0b0bf6070c078801b0eae02fcac64e238e3a521401e85bd0dae193c6fb8c9d05664e6423f952f2bd20c748c6869a85671b5c1cd8c670a325234a5a82b309ad3276a4283910a32503464e92ab0ead3276a42803d0702534c2de86d71992509c4368c9c9817302c48e495385fa0bfc4a94e218df6483a70ec71b19aa1944a0e936287c703c41f14ceb93c60be45404b418a8a151c5a04a8393ca0be454149d5a316509a265c649099520b64168ceb05f60c044ea4e1b8032004c0da4e1994520be45614e118c3a384270bc47f09bd38569bd84511bf52e0e2a58b829c2318445e74e0d8c222442593c61d0c4e2c9a6ffc71d19aa4efc334918c9bfb09ec9714dfb8902154c6fcd525017a14da6fbc6690be934c669882c09beb))) (q (ReplayFast.packedGroup 6 0x279a287cacb0d290ad65f18b8316b5049672981251056193cb1181171c3a080438d89a1264e115415a85ab09c227ea092c1251ca620ac28784e11ca6049408b85a128fa280a4a9c95316aa25c22d0c6510abe1682287c64f2ad64e642878dbe9337293c25a4125933604924d3c9c71ff22e4a092c125022e394c70882b5182215244d38a02824b266c092498994d213c452b4125822e04944c48a02944b049c93f4a03856a27ee4fd83012c7927eea56804d23b10a2e145965e938718fc50149a79682267601a8e349337045c706498f86022782415c1171c210c1e064817919420a52092c71d1ca619449df8691264e114c708838724d210c208bce53022e14940268e53024a045c2b086dd04b20c1c2708c4301ca20ac258832d143119862b0866090570a640d28af08f3703943148295071a0deca734307809a045c09285611ca60394a9587bd2ac60c1ca1b82590f36534430e947a8cc31b5427e847f0bde54aa183c125022e194472983852356524c02383e0822f0494729804d060e193c9fd8da1290a0df41ff811707e213749648add18c1045e1838e53290a0df409293fb022e2cec53d913287e72da42a58b90860f198408b81251ca60c1c6e4854b19cd0c1e18383f28e031c04526854b14a51c062a3854514951b8e577854515c5198608b8d070a8a372208bc125022e157438d804d1a2e193c1d189a124ca4b243ad871287e71c6c3288cd517364efc89886690a0247fc37c858f24c90c1ea38871b0ca233548988dff0cd2060468641eb9356539c14a4117822e0fcc0928259009a1c044d386e31b1619840f582fd049e589c1838d0290032a2495089ea8e03045c1f9812504b2394c02686dd0e0252141be89e68e0350dc53986c70f36534208bc3f3024a0964729804d065a1c043278da1290a37d41be81a5035644cc4d581168e03049412c87010f37370417c8ac08e0301340928259065a0fcca1b8e5314e6398c400432d810a020c043832d16391b8e5698d0687e70fcc72993fb024a09646e3812504b20fcc72993fb14e6341c6e484f114490fce3288125009a1c749f4961d277e19a489883f3258e551c00c81c707d50fce26e830e840308044d1854b132908062a6964c824b049429d8e530402558c1f986510b430e14a50843884030804092853b1ca601342d0864f27f63684a4289890e360fc498a91ff065657a490845a1824a270c2a68dc88403394c09282012ac639841f9c5250c3a26e2100c71d024a14ec02686dd040218741f9864f1b42521490888c71a1257a4963830e87e70fcc8b7854f13390fce2a6854b131d080638e86512c3a4efc8cd866904d21684a3141259ca6013436e8d170c9e52141c7837d0356375ca73812504020fcc416452785fe39ea100ce531a2e4feca56804d024a362c3de8da12ac6193c293871b07e247fc10094d08a4f1ef436e8a4329a222944fd824f13350fce41780bd1055080627085ab181a163a092ce531a2e3684a42864f03560da4ab1804d26aa1c746fa8ddd1cca3974092820122920c0417c896884031c043de86e310be4e7440192bd13464a5455441259a2e394cab193fb290a0da41c7837d1b420ffc32793551bea01340d5871d1bba397473294e71bae1b741f98293008e04943cd83f1048a398c026852712b2268c4b489ad0402390c95e452794ce22cc4838925119a149c495479b8a26372c2b28757189904965e8812528de14e21f9c1ab1cca193c729935529ce375c02686dd052a033c05e80c11cfa0fc4b0b8c63048a138444d94ad14ce0fcc24f8aa9168e284c5bc852717010fce40383f311661e6c4834a67947e294452d8a67021253aa73ed3550a26318a73dc2fd12b10c1e183963309e22af2512c6c729a218f45124d03ac6613c45364a438dba290c363964129a120a66818829105d39ce7398294958318745604e798cd617e2732c08903de3992739d1dd2c8d3086a7a910e8b4319449b18c210b42447a733c6d5260217ea732c3191871398e2708c629cc31c7432893bf2c3a2a4c2af83852a6a09a4334929f0872004c0374a73809a29ca72ec6d5254d3226568854f12e1310e1c283dc95a713c46e44a738c3a29ca527c0df1911280e5018a4e953319746214a0394062b4c6388a989cb74aac1874e558ac203945b094cb0961394e31388f49ca337ec63d4e4f90be2c944c3960b13f1393632c8a929c8b2dfc2d747db8b7a1f6a71bc2110d29367685f930d266236724f9c9f31b120f1c83c4e31a02e0d324d8c9b10a82263a5aac30113c52a162a18b5493cf0b3c0ad49dd93ce0bdc17e89dc93cf279c17c8a849c5f19548cd4e2da6420cb26fbc64119e927de31d864113ed362e0d594850b7a1b542268df71b160c94af486b90916334a6c5c6fb290a00f42de86d51b1538a62a68545137d149e13b85269bfb074c3934ded8a2a20726eed2c92bfa071a6c5c85727c933fe38d93be93b30bdc17e89d8944b2bd45128ac118e3078c8834c538176598a5c5c4b3083a156428b4b878bae38b25c2c3812c1d0f8e1f192a696bb02fc0744b578c2219ca5a1c0350072057a339c63b0ce52bde311861115ed2d063278ea1070e16fc71b4975891638ba1a1c38306851f6e1c8960e8b5316fc241917a86c7195c61542dd96822d742a58b84850b0a145c3854716850a162a294f880c3) (q (ReplayFast.packedGroup 6 0xb3c13a81af0d8e01842d0878109c727ac44f864109c51e06030896f129a25ac4fd864115e220b414a882f0c2306cc4bf45a1aac616840d993a500ee48f4713897313c90ce61c194e684eb049436e8063024a193c36e82cf00c209d466d8c6084eb1b74167812506721e6c32781af0d0e1b1c0d58061212a144c31993a5247a09d219cc2e702b509d64ed82dd1385053607180dd188d049636386dd059e018457586df10be1ec4092833904ea053459f8af4829b018436386df10d21f2c42f878104fa2c3c710882f0072033c082937d18720c140a68ba1115905364a9897113c632240a68ad08673049403086c70dba2bac36f885f10060b3c32982750e360a2419c89650c2214ec2ad8dd1137918463298713064a59146674339961e2b740678551067109d60308aeb024a09d220fd1c5033a30e2144c559195a2d045a68cd684eb1b741678adf1f25049603086c70dba2bac36f885f0f620b3c5aa8275083e0a244ec8cdb0c220184630920f0c7226f44158c71024a152c50049d9883e018436386df10be200c13e8b0f0d0e388441780cf0c7204844ec8cf514224c4c50d428980c21b1c36f885f0f62096459f427595d6018436e8b5504ea0a2416783252c8a41aa1f9c1d120510a2636e82cf035a2c3c0d380db05120a7e9788a8b196d0a2636e82cf161e033c13e86c70dbe217c401829f05120ce65c8931317650a7e58780cf121e0fcc886891c84eb018436386dd0dbe21a43e5885d0f56217c41a82cf0ac203945bd862914322c3c258963504ea0da48ed96451532360414f81d10671107e072841f0c512d565758af4969b476c1874b41995a1abc18784b5241649c246cc5430a822652271c4e311b12cfe456932911912c9e5608efe949f1904b05498b949e262a40dc6af103509fe35b827e8c2b1b7430a4a3b8d4e3362171c2f705c528562b18a14891f2c9c24743658d660d924efc0a31475062e051818a90c7026c4ef42e78b7e2e12158c6bb10c508ee173823a82070ac40814b3b8906525a58ec6fb27c92bde381917c95e3151495f481b8d66206a577c0a12cd521ce0b4887286cb0d94b3645238a82148a51dc43f1475062e0b4818a95d318f456fc893282e236a56ec71b29352b4e83a907f076a423a560d5a92a9a03fa54ec6c729c92a6617b954b119122fe45f82ff05ee220a45fc88505f622fa547c52713d725e418089ea9513194c6564a83976e0d9a513c6b7051e289a540cdfb07fe022c6508e1494ff372c84a4a7ba71e17e2539c1ad294d29ae4d4920a91ab13b446a4a69a66a0ce252cca6b0a8a2962533c6f9090e54e252fc2932912174a52bcb910a8a2efa529cae90a7a150c4df4a4d809e28f640584de9467150c96c4a27a92e09fe13f8c1323c6539a511cf611d563f0c4188db293bb2a7429e8a9e93530e341bd8c1322124a02408d3e300c3345c0d78a3314fe394c68b8811146626a4030871f150501864d486231466018412c8ac713a30be451649a98c4628cc4578a3300c2266e18089ca9023345c0d78a3300c2204402686dd059e345c729862313ba09f4587882f0366056c06d8121188e266c57b82fd144d266e5c2837d133626a41b348118c4620424b2c9d112ca0bfc54049d185ee0bec4b849a98802000c22985f8924326a42a78b4c8cc3140452f40618c460182319ce5d173e513a30ec0df090644ca030ca331ca60134490806113a218cc5298661149a1872319c6c70c3b274449080610ac228cc72980e50c3a3cf45118385165118767298a331242018431989d10ac20394a958c1d14e6299ca688d6d0a7a29ec1c2877f0c39274649080611ca6264e1c594ce8c6701844908e53009a1b742838809151d0186519806114d1187630e8bb080c328cc4908e5313264fec3198061050a2a240d7825929a228cc02686bb0d3a1b1c52689d1147a2a64a274273842209ca319c04d1466315c729899327f616f449086dd151206cc2268ac1059e0a540d580db1bae1c243198a5729a22b2e5b7854b172d2b06490871f1466394c54189939466264a541c55d150630ac35291f328e12a0e0d785d915822a0a4cdc0cb133644ca560c2932bae317c11a826f01560f82541cc0903060f824cdc019221d248654189211466394c1c581ab03664424905899b009a2b0427e8a4d09c22a24a68499b8a76580432a899a95830e2c2598c550b7e304a490ca33112e2a0c5448a33009a244c4c9854d27e6248454bce5d265e513a544ca331ca62a240d78b5695134fec542c1af14092a0e5198a6894f718745b24a738c3a2e92534c61d1271299e30e8bbc936326c42a78a8494bf121c2bb944494af59c44904a558caa326a529c04d14e2180c53a4a4f8a7a2632526c6c50d8e297a525c8930a9e23fa521c4fd18dd0cae61c8e030655048e00b800f16e6531c0f48123011d28ce519811694070fbc73449e78c0624724edca8305fa0bdc4ed49c3938653423e8c64f070e3a849df92690b7e1f424ecd469167e15045be482b9542152c54b461193b233aa092ca5514224ca456f4117822e0494415864f1406394c092882b1486279ca5692730c9e1a1c08b804d1c1a47643088e189487193c2b0956b071638fc3598e3d188d280e38d89a107e24c9c22a9471156527ee35a827f0502252a4f3c82b024a394c02686dd0ac63a8435685bf0ffa) (ReplayFast.packedGroup 6 0x3f9c04d84430bbe301a0e5c651203253c40e5422d812a4812112c225045a35c24fbc1bf16092796a91839e92f710e4200496ba59247141a4494fa55627dc4a786dd1212018428a8757036606bc4bd85d70bb225ac4f288df2c5a01dc8768e4721e6207420688e293cb1ef436e89090a2a20744f2496b929e1b7428a89090eae0184163896b0cda43ec40e883a92f727dc0d781b3129e1b7448480610a2a1d5c4fe87bd1432237c50280771c8e28044bd9095187a0a4c755814b110d28664a789f7036627f43de81af0dba24240308515140227924fec94f0dba1454484875700c2563413d80e9018233244fe4a11802e004c07449f7929e1b7428a89f7058e207430a4a019b66431c1e690f293ef27dc4a749fd8cda43ec76e883a93ef1b74484851500c242524f9cdf11fea221c445836b1111279603089e493d709f40864307860e0fec5e8853893cb27dc35d8e4f0dbd278e11b85f893b70824a2c49d984de16c62d885f8938709ec36b82bd063a09ec36b8d30937b56041ae81ab073d26be1218e2c93532c84b2b8b24931b008400f800092f3026c0c643239b3a0c8a4b9cdab1ade18bc6db49718d661aa4610425d9a5a09746904953929e0c644a44933878243da394c7550e520ed43a4491d895609fe1bf827e89d324cc2748922915b19545494319859a247438c82cd12e222b418c86f30d9e19b484b883ba7162cda18cc971059a48ec3368b3727162c6441d82cd19ba1c6418d8ac1131a3c045878319062e12a4657897912a625ca4bcc58d12f126361668ac11e0220ec1fd8979a136131c8404973810e48aa4b8c50911a122b6166914f059a251c91d88ad1075235e4f98d8f211e0f0483f48ad859a22b458784ab11ad254e109834e91af4aac3368952915b0b3418d8ac10e320fec1a788ad04c6164c46b431b859a09ec369831b063a46f4698496f8d6a170c2e2896598260a524a7c94f12ca25224b5d58d2c921b5c05f4965859a0b2c4a38965247619b49c5909d25564e946c881d51fdd25964a382cd2476453c916866d0d4a1aac14a92ab007203a400b89530736237c6ea4953a486254632f8942929f253c1668948929f253c59c8951129e1444472908b08ce2f224a8cbdd129f14448a746058c0a42724a6c08d24ed0fee0c083fb17e524be14a8039228d1f461c581b32ac21c4414987d0923b13848a748fba1023fbc2f1909c91af27cc0e548d593e62b4a468c2cd229d22b61a78cb5069522ae2808c188a9f151c2a0854f135d22a62ac8c6a914f13b448e45378a6e153c2a089508a6f253c2a189fc8a071204281835d0a6d228e2a185411319223e63d8d190efd223652d854d12b91f460d5841c889f118c322928523264ed4345844f044605a490447afa50e356a3d1c64127c51e6e2a996208f03445c95e47238a8e2a4230eccb10286464a308c2e72265168e39181a7135109fe13f82948a071204564937a85130e44a6740eb917a018436387af051203ac47085271166190496c89170a9a226a075c2890f5e1b1c075806111c21b8443487cb0b46184448b88b305fa19044de853f0a064cd45d045038a0624aa308c6c700c21b8442f87b10dba229412c93291185168e2d182898f5e1b1c07584e100c21aec3cd82890f46149c370885f10c218446e194ad137a1f4466f947c8c231b1c03086e110be149c27086bb0c3a18445d78a550f011876030852709c246dc1c5888d0c8226f429d84af0c3a31b2446c4e1192a1b1c03086e110be149c35d887f114e22a45d784eb0a86228c45589bd241e52aa3d1c2890f361ebc36380eb00c2227c44289eb0c8213844468dc30f462342446c4e111aa233c1c58c951466235a144c2890f3520ae983893c8fa31f445d7854311f51f46447955711111ebe0d7879baa6624f23c0c8f909da238a308c88d09da221a2d1cc8501d5168631e915481d703ac45e44798c825462135c5b90c7a282a092c5bd2c5103ae13581250dba0b3c23c88e1035e09b40754479824a251a144c6dd059e09d6314838302b509ae0308a9d1279049603086c70dbe21a43e586dd059e049413a81af051209ac23c82ff0b4222cc1278a688b43193c37d8cad09c511e603086c70dbe217c3d8871b0b420bf43209329137a14ec23c89688b4306bc4ac44798df64842135c28904d61b741678125035e018436386df10be11e42d085190fa23e422d0c6c70dbe217c35d82ff175e219c3f986dd059e1684320960b1269168645588a311420614a7085490722159c2d192ab1f120f343d7447984ea0a2409281af00c21b1c36f88690f9621fcad592ec85131b74167812504ea06bc03086c712f20a242d0889f11a61904ab4428980c21b74167812504ea06bc23c864f0511168641684e3835609f4587861122e511e636384e312f109ae36e82cf024a09d40d7864f0cf2018436386df10be1aec1d990950b421e042c8871b07e21404847931523fe3114593826b08f23e4c04880a91b1e05947138d270e821d143c487c10312376423847818dba0b3c36386df10be3e4c3c0879b0fa30614455890d0c822c023cdc9bf111621fc2a28df68f031b741679563274a48f449745a18dba0b3c0308125212a0ecc13a81af0c9e168438d83f10a024c548ff8c4504d62c9c23c87d101523e4c6c78e2702ca007c935889f00aa23422d0c1250dba)))) (q (q (ReplayFast.packedGroup 6 0x23440e5425d8ac2158c1cc41cb83761c7406481cb00c60974072888909610976064806303761c7448483990eae2aaa0e5c1bb019215842b18063073106ee12e871d0396032425182cd247618a4288884518be4b5c134826106362b040e693dd12c60604a3a953b24022534389827d161e20bc1758e1b029e06ea251c71d0192145428b806301ca57746048b290d521abc3598b432a3a1c4c0dc93dd198217ec287834c84bb21dc06488d105260a64121c9090451072e06485610aba144406485610aba239411440c9a556090c064825d0e3a0d24149828d0396129c250875b0c9e0e4425192111a5252749dd804f141e03323adc0c904860b340e58517069200f412e871d23d254a40dc951d19fe33543ad92ca83970d2401e82430526097438e80c9039612c435784832a3a48441ce41cb84860a4c0648c7b06920974166853b0ab2157c46481af09d216149e890db039523268f4952891131abc241803d0bcf54741ce4461a93a013c90c91c92861097647a881d019211840d5832310f6090c1668107086e069c16384a10bce457421686db0a2e065400889d904b9118623088f48fe336c40eb81d520ae4b6c803460591e2238c23188ea88c32074064824308c200f488484a7059a181408384370bce18e414681b50cb229cc36084e112a61b7c42f883514be0b1cade85170e3e2274ac0821304ba107ca928bd31362474c44982fb11911816302806112a5181623080c904860e0c1cb8c130bb244241c882cd086e179c9cd84e9084243ca2f3c243059a032428b84a7185512be69d829b1ad1118612182cd01920a4c23081b3058e1a32230d1091715090e955824288bf11b415d442188be24c423088fc863310846ad4243895e090c06483190ab21c7c43b95d30956280414a86b124210d2619188f484870324121803d13c612bc1a480c90632090c01e871f12d62fe40da84a50fe2041c21b915d0db627646b9434984860324ac680df0692128e1c19132869303242578319048600f41a4871f0f9256c44e1866d103a179a1a4c55909560a5435894e7123a30ac1c1865a8487032418c85591432037c1218ca9090644cc65486a90e3e1bcc3468ca90d52120c35986af0ab2286414880df01ce2f340ca801a8487032430283190ab2286425185090e3e0a444b5868d0356090c46a9237086e30ac2ea939484870c6438f80c90ab21a3450c80e70b7a17e444493ed046e090c1a4488986ce240a346c3231101181606483190ab228642518509095e0a44302868d0cda0c8c41d92372139220e8df912b06911a362de8cc90e12176a302c5092b62270c33683230bcf20ec3024319863225f22d4c03d07390c668a78319247612bc064922d2a021a9435586a715824e94910829501ce12ac254807725ce386c9be830d0e3a48b435287130d1a06ee19181ba8633253c06483190bce16a401e89e309d2593a2d4c88312ca039c0d585a91205179e064894f0bce13a4444803d13c6179c51544e989d22d424f1c1ab0706240a4ecc1b913c62762444c0c912de253c2f38c951106039c44481ab221245ea444c1071111280601e84ab17f1253e28b831986320322257c0c9129e12bc0d787f1091e10dc65582131ba646fc6b949fd91ae23d24a7c4af035a069c0d780c925ae27f4481835d12ca145c4a782cb04264e946b949fd895e06bc4fe8a0111a2123c40e8b510cda20ec87d496591a2123c4b2494f8a2e253c352922c93fb03240d784af042644ac040894f11a220745a8964e92cb3254444c88916a226a42c290f8929f145c9168caf0d562b52481d4e712c912be8f489fd129e12ba22fc45f08ce240a4a7c845035e032450085e7020e253c21b85e7034e06bc1488a1b14e61b5c519c81d1101286e1bf8c12943348a425a487791aa23d2257c9fd108a27f40d681a7019228048848877095d179e38c85e694030c3428b49fd835e032413282132476041c21b8cab12fb145c8f0494fab1a113414a4889940213a6a5f84e8910748a425948818c2a23ca2efc5df0bc2178c84045df9fc6177c7f74837a11e41d420a8e268f47225c44c888908c220da210cfe307823f9a1fdc13523e90d2e44b88931132220444586c725bd0c361668719069d0c1e01d8b5c847700ec1cf40c9a5560322118c1970461079e4be81ca83273aac8128fc31b66391c8049059032605044c681e684533b7447a40c981920b3428a91e0844b045c4c241cb91e6045c44388a111e60c043d140c98396253c38e92d7069e0d2c587829524d208ec06486ab245a14544848df11132220c43f81171b79072e4a7871d05260a44aeb92d7069609a473984e30c9e072c11291c5060e21245cd89092aaa521476e8228860f1c7428a923b129a4c9a112c71d0696540418e851522b216aa0e5c94f0e3a0a4c01c95d7052203a405e80c1069649a42889503044a47140e5881d045323bc479923d116d072e4a7871d05260d2c14895d724d200e407480c1017a4b5c73984e3044a1444472875724225214aaa842107f60c1c9e881ca844b253c96b8e730e3a144447287572422332456192e72aaa15549e885850397207471c88868377072c4fe81bb044a36246c28d491b2234e46c180a30bc60d4c0b2830c8377350c6b08d5f1ad6347c69b8d591ac60d4c22185df045205940dd49fd83aa3f8c7b38fef1fc2) (q (ReplayFast.packedGroup 6 0x1dc149828d059a0b1c04080d7036606ac32a8c7711be049428c940d274a21f4a2980d9246e0f5c06440d99af6074c6b240d780ee0a4c16682c701020cbc08f834d0e1a1c3c38e871f020e06ec99b8519007a0dfc24980d9034e006c057814517fa134cabf90cf11ea437c0c5843517e246940a991c30482086c4b9948f2b7e072c0108f552972035a0a9d0df02a6523cadf802103963d5406b91f50ebe04d43f18f4f043e3d1a0e5cfbd07823ec20c5c425282208620a9cd9b1afe34d46d78d551a82072c09a8aef0f06062a0a2c2cd023e0d3438f8077052606ec99b803d0a320dfc06c81a7003602bc040849309c21c74083870d080e0b1c25c814523860674120821b043223d485e8973291e0104adf80d70ebe1d9c3e081531f0a3ef47d8873f1f95054e9128825055e3c847958167184d0516040847f051a00f403b837f034e006c14980cd015e124c1b482cd069a1c74083870f058e12e419782471102523c11691a5217a0194177814502f604b4600808f043634ac6968d7d0082035c0b3875f0ec648943f1878702a6063422d8f22828b2fd40b095731a5634b402091f5028605148b08811127508b605784070459091e6cd8d3b1afe36bc6aa84af2bda22dc45d846726e10366040811f069a1c7c16681bb0a3211fc249807705264cdc01e871d020e1c3c203828d09720cbc8ee81b9036a4df44f8915d05de135447a90df2caa091ca478d2b1a5a35f40208289217a14c45f883412cd21d8c91980d902a604d475f4341a02607447e842899a5a34ac6908129031e308c2cc9022848f366c69d8d7f1aaa35a40e595ed198508b66958d2112c234b20ddc2cd023e0d3438e81070e3e01dc149828d058e020497e940d11ea3aac7e1834b026a05047b08e4717fa00d4a298195274a4c0413f411f80ee0a340408341023e156c88d88f523ba2d9c2d784d113e2334c191411f858e47141a0807705260b3408f93370a322a4c21682428327367c47a411f859a01dc040829325fa503416391c5023e041ca29411f86824efa064d00103a2414a03bc293010203248f3871f051a0b34163834d238a064c0d981ab035e01dc0dd8125118e047c8f2917906460a2208fc081051a03240c981af036601dc0dd81ab024a0b3419782930e3e0d3416391c5118e0a2440e84e1015a45d48f38591064617642eb91792c5a2f9c08f8bfb09a2298c097822d00c2091a116c28921be2fc4116424782520782116c22d0252261a116c22d0be2346c0f0422da1be59546908d2d025208b443f82470f45079e4fb8a4483270b1c06482930102479c1668399032647a434641938526020406491e707320b1c16694430d1a1c7c1a6869b0e221a5405689630b5d04a63ae8d2a823f022c2be926712990326166811f0a32503416380c9274a04a40d788c7103a073a094c48f28a50326166811f0a3250343ab828d010203240d981ab024b16f413f40c9859a047c28c940d05260b1c06491e9288647741cc940d0a321c741a691c522ea079c4f9817902520b440c981170c3e24ea08fc11f035e020414681b300ee06ec09282c7274a0a4c12142898cda20ec91b905f1b6e074480641e18c2627120ddc7071c61047e149828d059a0b1c04084b9065e0a249d2848f086e11840fb81a7035a06ec1b495bd14e62a2c314861509a2310426a81e121be194c6958d2d2862020c095811f0842400c0e890548ca7437cb2a8d2b1a4234b40a080251845185663d881d03c320ec30a8b2b163e078458346298e3a194c34d41bb88fe06ec25a4461a74a54a463281bb8e221c3c34d81ba8513020414682c70daa0a24ade952910f600f46698a6708c10a26149828d010211fc14484b48a6b22f40df89428a1f04fc63742898daa04fc2598de9007a457a064c399019109fe5a28a410035090e6958d211a5a050444d41cb889611046d241bb891e0c8c30a8a470376530c598411f9a8236ac4378d3a821f005c1cf40c99dba072a040d2ab01020b344fe4081823e032404085170aba211462f851501ca18a4acf815f02b200f49998bb5123a3302040c11f0192145412182890192047c28a82430a2e039465c856102b2302438f82c70102041c21b8bb5085a4d6c2d78323021e185429a8b2a8487032408f851501ca145c604871f0ac2090ca6781af036601cc2ec85af0106021c694858e8487032408f851501ca158428b8c090e3e0204083843704862274a94424381ca15843bf8b2916863914039411f91a20324121850f023e09fc1c0815a84ff0324121850f023e09fc40484e90eae00f4040839f002e0d7c3ad861b2c9d1d6e0408a3284ff039413f411f8192202414982c70192143c2b1808109d228cc30881ab02b2047c2c293d10fe243e2287c0c904860c6c72a808112121d5c2ec8bb5093b20740d781ce863709741cc887b01ca2d7c25842618b7a2b0a121c0c90ea2090a0e7c8e311e223cc475943d1141072e30a849c83772cd4583846316450206064871d0376072c13082cd0102193c13a922d2a061a9463f4081837603240e58261059a00f491d850f0a220e641cf884518be316c00c835d01020c6c0e7450f84ba0b34072891d052a54a4358960c84c3032428a851701ca3024031803704c2128e072856102b21c74a8e8cb9182a06d2130c0e50ac2056403195bd2a524dac8fb95868397) (ReplayFast.packedGroup 6 0x380a1bccb0707de2c7a1a5cbfd192e05f41784345a42a147464b434185ee0ce62a59464865b4b7453d431b80da0de402443178a7e26da16ac37b182508ee2558a1104750aceaf094f11bf10abe07381d88513039cac84281872e0ce2098c15f00e6020c0984263811a505212fc22b0a8a4be212ec799107642d2123c6f9255908b62e18a8284574f6c5cb422985fe255a112cd9b215a0f04852405592d22a6c02a89e0842f1af435f890e840b14cc29c871128ae59b20f5c30105fa25da0f0c601128907668848a6a839f15245a941bb9376233a0ccc6bd0e65062e58a8532828b535c3704041a5560102097c1a7035a07aa092c28101f5046e38586f90e12013caf4897a81b309ec73940818922209c4b34077a1c624cc6db406781be1f0a020c04113f9017e89993990e222d82021c4e31ce5010604084b9058e010c02087090df2017c03b80d92272019c19f804f08ae1d24a38875504be257c2bf857d07ee46d421f858923fa131416a863080cf1bec53e80670e4d036637d832d223e23d42bf857d0e524634af48963256901de02f804100860b3404080770a32039406c8c77022f041c21b40d98d5e31241668063094501de8d0940d0ead017e02082c701021be435786a5022e013c19f87270df6017c033c9af2511017e19f932a8083010c040804100be33f41d288df11ea019ca3884d1064610b49ae828f0fad019e38f85630b65017e0208043059a0b1c040805f00ce0e4428c91e080cf19542b194cf0a320a4c0ac8bfd00cd017e02080430ac60b34040805f17ca23d403b842d26ba035e9bb881c80ef036428c8d9e80bf010c0208563059a020402f80770a324ddc249847f1892289c65c91dd037233dc0cd89f1099e035c216815e81af010c02082cd0ac61e9c0838133010212e419787a911ea437c06b9655291e56fc0e580212b9a061a03bc05f0082010c04091a1052632e4064405f859a010402185630f4e041c04080d90a3250346d99059052632e42b18b430372046a020c043010201041a2833f00be0d240979179167a04942ae92d10b66343ca388c39099a13442bf857700ee5092092c04300820d1402f8349025e0b3428c8124825f17645f5412581020b34021805f00c64684a06849c80ef036c070828f188e1ae2033d3010bb5017e0208043069209741cc8be501ca2bca020c04300be019c02085d917690106033805f008604cc16682c701020cbc1468293036606ac0d785d90bae09fc9d2806300ee138428c84cf0ac22e1c9cc87a909a2006c057815f034a02440e7804100c218943098bd68083437c12396552b7e01048fa81ca80ef468440e940d246e514a033c05f008602040338bb5051a17544049471099a134435c40678086017c03394cf059a1464a0681af1b3e073a033c2cd00c5017e0928077058e0b3447a81070086017c12e83992b7a020418d84fb01ca21ec09984b9065e057c0ac806717fa0a346698217169e13443d493a521be035cb2a81cb2b7e0104a4791f5084202c47914125aa52017a03bc04300be097438e931d2a51017e16682c70d1a0b1c0218077059a020406c851914fa1c7c2ae85af099a13442be8577176a4dac02f832d24c647749a8405f8086020413e831714c6442c056811d00be54e47ec40d988fe299203bc043059a02048d08809281a08a2021c2cd058e020403b8345067e010c35786a50df21c2c0278117024a0364097880b072216bc28c412f8e161c24934843881b3013c37c862d277601e438588f50e52202c1ae90bd0eb216bc6ea87551a3a0362092cc69002e560a08bd413002e100a021c077067e0b341638081022e04bc0a280432302184432a88df072a06aca06828117ca1464092842b052606bc40e8199037637c4511818b2206260a0cccd0f1871010e08b8077068a0b340cc80432236196454985188087066403b8117025e051419f8345048a0b34163808109720a341499269259200f48ee81b513ca2d3c0cd89f12a3a123c26788f521be2fc40218895112e182444c419980ee045c0978145067e0d1416682c716ce06640fb865904c645041d68a9316ea503496490f31f8642cc6d98e47201243b43f58167003e08acb084199825e045c0408293007a4bf44f24145884658ea097c11700ee0d141668081025e184417388df115a38bcb07848b0a3249a43539583086104be08b8077068a0b34097911b0cb22a4c28c8192825f045c03b8345059a02040c9829324d2386c99b84310ab616bc2bb915a822f07640d791e10692079c0ec84e100ee0cfc12282cd058e020425c9245051a4b240d981ab0bb2175c0928be5099e129c8bc8519190615442d28145033204bc0f088f3022e48da0f0cd1b03c1066661c81df044a06644c08984833323cc35d8d33040a0662112c2b3043f184c4a041e18c4e07820a2c14521be2fc444d8043843e56fc0e58043028238cc7048cc31bcd087e69a8d55028234920f3c4ab2aa907668f08077068a0d241cc84a70e26084ca9441bb97fa351c26c418b944637c4112417193b630e20a2c987028a2064479414590be21943d0879503b205140f3815386020154a8a414593ea06fc4e7411f8afe15f48c640d98b3226fa03bc2c700ee10dc3938707069a47140e9863081af366c6bf8d351b5e34ec2578db5044202940b880b10bd9032601e89e480ef))) (q (ReplayFast.packedGroup 6 0x3124383843722e21a6a19bc6512926168454391088667361c6c685211a7d0cc6199833706623e82199cf85066640f2408c81107720f446a74957870e018a4a9c325009d246e20a913d00fd1bd636886f491e310f4204883e91df029c21848e9876a2d8a225d2252426131c2258e1f2685239e07f8101001e020c02348af8be6415a44fc097115e227a2f9c5f31dde12ec773419b8112066a457c257049e22ba04bc251012d2316ad6891a8337020c138413b80820b3c0cd86cf02761bec3568325009e4f9c2fd84530482491c94f4213842609b209dc041059e066c36788e70dda231435985bd0b8623a409d803d073a393443c413b85260104167819b11ce1bb446286b30b7a04ec47448c58d9e25c446248e9851a0104167819b0d9e33e44774323a5560c8a473c29300820b3c0cd86cf0dde1c3c47389710961239e02082cf03361b3c14692ab269a23d467c8d9e90233e8c1e38d4c868b0d142d54313811a0c4a0cdc04103364aac37d832508ae20443a448ad87ae0efc6ca43a38b3223aa12ec5611651066e12e8041059e23bc68588f5007a0a340cd89d70dd620720cdc28d11de00f412e88f51a160104167819b034e44241d1881c83370104167803d036a066c3b886ed0dd6128446247719a162072087c00f021d139611d881c87471bac3ae432b85de08d419542818c4a184c30f8bca84eb3fc46cc81d5216d064e955819284bb0104167825d0e2a06bc02083a284bb23bc02082cf0502097437686eb268e09d459e917902dd09760d782811caa23bc6858041059e176463f825911ca0972140c8ef09ca010416786ed0dd60a0428881b3051a239c5f3428185022e1a272c1af052623bc6858041059e1dc49d2828d09ca22b412ec81d064a19b412e48ad83660104136881d11d11dc6685839118f61dc440e89a9115923be9558348874751d455983a291d34aac4148085110e01bc09448e78caa4462456c8ef11ce23a447888ad11c5253e007828713ad0e9e47a8943074e24924a5d31f25e925067f1844b1fd524ce02380f123760af208ad1a9007206ac08a8c3a923b313c97a8218921f3e1c7de8fcb0cfe3e123d3c5630f4d2066369827b235206ac40c45bf8da622820a6c38b029a176a0d8d4d3003607b49dd806a822b1acc35685bf022906a60d481b10035045636c94d3022a006a0d1c1a31e45153e36c854e8a4715a4291458fa3fe31142c7406b850e01aa217cb7f085d0e5632391770c410e061c0839529a5131606f84c48edb1b5c3b648a3a3d256c2265c6bd0995209641286d718b1228613d88a12352069c40c47b5a2ce1a843da48a184f6477407ed541237e46f415f808901f9038613d91a901c2036c0dc9540903320649e38be12a81206615f82bd1b8a267a178d4490db20bc22a7c28728b912ce5e4854517310e4e23688190315038e17a930f0726038c25b436d92aa0e74259433d86da0cf20fdd01b1c96409c0fd905e8317154c0c541cf8a9e073a0c5c4810315073e45188a1039d240e510854514251db6a2680bb2a8110be926842e8713483c67f876d086d01ae2459614809301ac1c4804891ef0224045867691db0c549d548df8ac601a49ec480b9016245a46ac3850ea11e5e7c98d8f1dfe389c0b28796919f194438e91849193219c3f988650e6a113a0ccc64b033122ee70485eb1c75168603088bb0b41231e32587a29077156c41d4367a51a0d9a45dc6c7117922de4ae830113a522b623d8ba8914f23fc487836b11d9228e2a7898a8a07154c28148a18a7a228a1b2c45306c90bd624189b4847b08f417a42039c42080a44ccb3b16651c1617d8704912b028c63e48898ace594a326c2510c99220690a858c86db0dcc1b68b1290fb1be4240952e90f7311c6f1411581ee045202dc09900b521de2a981270a0521be49284ed11e9214635d87a510be53a436f4845811a46c241dc5070b650536359814d2bb9209665d9439227e2092413ce5118f632541ae8a8085e30a0c18a8cbb23060bc2412d3f5057520660bf937a89cf23dc27388f890232b9c3cc83a714ed202e27889348fe31b6435c84db054a013a3f5c53113a51f5e38d96188ecf1d9c4c789688f47118496c476785f20bec4ac449b89362aa23aec8570c511d6e30c89c88eaf193c1f8473f90ae5692399c08329791a3697794c08ccf0bfca1646018cce2bec3338600899b191c2664653a2e60dfc8884629a2ba2fb2313c55729210b9613b82f905c918565e0860d178918465c78619172918160af880d01065092139c03504e509d613a8e55299e0a345c3442da7c610b496c460184a227a22f8cac50c322afa28ec51d132e11ec4cc42d5992a0b5463d45878d6a161a2f6c6bb10a114c6af19451047d13463c684d11065147623b84751349138e0d681a7120513560d58c47129513463d59368899b094467844c581ce2d3a098c15f02620562257c63d279d0046008806e894711fca95956c88431084302449d90ae4d2a22fd20f09210bc622f82f08923144c53f4467914e23b2144c0df01ce006c42b828888c31a740cc445baa1630d221cce292bcd0c5e9c9854d062d10b636186c7131104c601b81308857151455a44239572151455243ef8a962a7a1d6d5bf1a6908a628395d283d707ac11489e8874b45cc1bf84c8845307ac1144397870a564a1bfc08903de) (q (ReplayFast.packedGroup 6 0xc24afc43f58122020c99f80591a7a0a120a4cd270e7a1edc39d9213003e10fc20a8bdf17ee52ec99f846b1322051c0a4864712310fbe05380a91ab63e947e943d98972134c4318ed687a712e4aba42b587b23812111c4430e4d01767f38feb00ba16647b3405d9fd63f8c1ec8e051ece3f9c2208277012205a402e889524aa10e46ad80ab1fa61a0c7f6405d84463f9c220827707a6356c0558fd3044208747ef8fcd056a1fe43fb9251258649bc02e8fe506ae1034aba863507ea131c7a2851b1dae0bac8eb405d9fce024404283ef032e30dc9c781f705d60b8402e43ef880e1054b32835d1fc10f4e0b48fe7088209dc048808708721fe44108469080e103420a8fe51fc20f4c29642239fce110413b80911fde088c7e980ab1ab60fbc23ccfe5081a11a421c87f887df3fbc1118fd30156356c7b382771fce0fbc23c84239072108c3fc447984463f4c7b381690156356c7f3844104ee0244043866312363f8421c87f9104211a42b984070a3614b221cc27708471cb469343ef9ece3fbc7f38277112a19ec7f642239fce09dc111867f112a3d9a1ecc0a9014e35ca1e9c51b0ae50b8609b8f4485bb21cc3fa42b584ee3f9cb2e8fec853f0f4c7f642859cde078e0f18fe484ef0ecc7f383191fc60ed46858fe084bf3d1430b8ed684a702c442c424f87b23fb20f1c133026e3d1405e934e82e7267c76b415d921a0614445409d8fea1e0c04e859d031a095c95b40e184ee03840ae81e302e6093c39c40e184a610e40ae81f704b205cc14b80e101d649cc4cb842313521944acd4253887205740fb825904be05cc0ae827704a6298213bc0e10dc508fe38a923082e71c8c11f881301c205740fb843904b21b8c12f815d049e10e493981f704b21be4070826d03c609dc39093472bb205740b98a5684ef1b4c13d82c923be403a11fc8132a0208fa12fcabd0a8a2aa211fc23f009a12ca11fd27302ba10e429d823f0966295c4058478847f194403182e712ae3a8446f85c10e4a26ac4f640e1a4e609dc12f823f0dae204c21c815d03ee0b1c13d91a90fbe2c24070427784ee097a11fc23f0b42097c52b8277a7f6010212fc27704be08fc36e95db10261bfc52b880b0b42282c163827b0b6a2c2424842778872204c37c87a684bf14ec40986f90ffa5764409853b0df21ff412f823f02ba188c310884f10c21b9472b8910847f12cc11f88130df2057429d829f059a48ec16e82770ffa0a14128879e84ef0b3491d82dd259e057437e82b5114216dc6598701106609dc365878f28e626942a5847516950a7e29d88130df232bc32a82cd114208fc21c923b274a14ec40986f9195e19549678ac118b6057437f870303c60a7c4cc8a590b7209dc336825f1e024f0c170429f82ba05cc29d88130df232bc32a8a56847f204c37c843902ba07dc29d89b5195e0fbc12c8c5b0caa108c14f82cd114226c491d8903260e20cc3e7823f135d0fbe21c815d03ee09641f749b582ba07dc21c8259135126c630c8422935f2a8c2a28ab6920728d42a28a3882e7094430c817288571c641668c9f24590a7e2158aa082bb49cc4098439120606b4036815d034e10e414f890293532a9c2a28aba8e47296c2a28a6c87df1c8c1f78a948e47151439149a5a8e624324cccb8d0a8a2ef24cbcaaf13b91ac635886a5059224cc187498f809e378490d830e8ad7191c679856b224126362b080e51651262e6438712829b05340314989862a32ec16389db068d228616486d3259e48ec4504987813621d24c2d06920c612ec83349838d9e1bba195c27d0655260600f80251a692096220844721d11e66483894708c624d2394c52f2b311ad635986b50199148e250839e88f711ec29141cb83961ca41e383bf1aa51ca67d683d71a9d1c9e33d846a8e4b311cb07467d8a361612318c1371c4d099618a82c7104909062948584838f4d048a891688237004c08d81c70df609044c1804e8483004c00b801915161ca20e3c013023600641328b370d5a1a9421b81c728da1da42fb938a838f4b6c0e38727048219f43b442658026046c187801302361bec00c89890c6209944c3898084cb004c08d8019130a262431886ad0d4a1bec4c592c7260a115c39287490f3217ec2f1826503c627d24c5c9850026046c6fe49898e0e1c2496d9435038d261e35686a5036e17ea4c2c013023610da4c1c0410649260651881bf1519046e37d92870096021c8e3811a92fb4aac21b497b808203aa3ddc44d04fd105e38184168c43191c31047778eee1eec09d8acc92ef0b2409d44cd8c4613324b9c3c1131a01120e5c1cb1aa925ae6c08fdf03aa41aa4b4cd4b03aa3da2348c64f0e361a44229928325ce1f5c296496792ce25a46d481d31ac125a60eb81d11ff5259e8258d7903aa3f5a4b2c5f3208d1a1e6be868703ae07547ea46879aea074c6ae45218c9e1c5499344d98482574497782a1089912162229254866f060c1a682998e1a473a12ec4db09b2121c8b442299eee074c7b4420380c2168436b82028263158463d954305321214098420381ca0cdc2b085c904ba477488286050df61a1c12c870d0452080a12ec0e50b4209ec0d3825d035a44241b4954309c2476c21b86b90b6a14824afc17d133d0cde19b86b30b6a33b49e684e126b60da4290d1250dc90cde19b8521066e2b5c2d045218ca2) (ReplayFast.packedGroup 6 0x3fa42ca80ff1fc206ec1d98027243e356c09c883908d219e42038d131c0a007c693809d0e760cbc2b98872827305a43fc87fb05ba1cb43c48d2712f238141248137a4d23f4a07fc0ff0826356a07fc0a706d206ec01f83e681d3009c31582211fde258c7ef40059fda356c0138c9324a21cb469380451c0a00146b9882310aa177c11b8c0e814f3f9c01384c101fe3f847b380a303760ecc61887450f8204dc08880a71fd616644f740a7814e03a42644111804e101c20a841b1c0903a67f08c310e76484c0b9835302ca3f8461887450f821d043c480a309c206ec1d980e1019e009c07481391c0a474420d8111035e101c4868979125a11c417f8643123104e661887450f821cf493780a309c20ecc0a48fe2822306141a98fe118621d0c39780a309c2038406780270066474420d897f03ee06bc2038f45234a12a409c92691f9a24647e98681043a096a074cc310e7a1edc39d810b244a008c0dd83b306a6033c0138c91111622445ef8e050066106c074897f080e02bc7a280ed02221b3413c9196826f03fc7f08c310e8a1f043a087890e76042c912803f1ece028c0dd83b306a6033c0138c9302662f7c702814f02aa3d140b181890b323fac0538c530a263b5c28893672b9e1174489943b232d03fe7b380a303760d4c1ed8d5b1fc604dc09981e31dae02ec9918feb02d216640c487890522334425c895f01fd078e0dd8fe3087e0f6c6ad80a30766009c649816510c612e42638feb03c61d046938e051ae61d9442a821b181d078e2c2851b02ca04cc3bd87892b9e538c7a2832f017a05ec090919d26164cd47ef413783763f8c21f83db1ab600ec7b380a307660d4c01380e912fe02bc06080bb1e8a3acc76b88630972131c7f585850a36078c3bd8111026e381468984251849078e6ad802719261d043b2821b1a4e38146b991d1042a303a0ddcf670966078c02081bb110d09e63e6835526de0ddc1ba800d0b7211dc98982790d45078e01395531ab610e40f18fe102663f9c2cf8bdf1c09167e2088133004e324c019814f02aa3d142888163166e012c22ec0a3004e356c0118c3124d61cec3a0832f0f12062422e87e30ae7086c12682711fa514466d68c8c887310e41a985188967078c7f084111fcd10e67f48353281a3fa41a988e50dba3fa40f18fe109723f9c1e485731ab630c43a087b9084213e20f1c43906a6078c4728fe888730d4c0f185108747193ca3a871508aa48c499341e38872078c6ad8fe708723f8c1e08f67014e0e8c7f5443989723f8c7f484391ab612cc2038fe71ece10fc1e289df0ff2494439683a9000a5a4a259cfe3078a0d4c013954f06ba3f9425995751c0a1f74689814f0f123d9c0998f4502c6152e4658fe6887300ec013804a86a73f9c1a98fe90872152c4758fe706a6166e2108fe88ae7009caa9454b804e0f241ea8fe11ab600ec0254545897612fc7f584c998a63b5a21cc35307ca0d4c21c83dc898723fc4828603120110862ce8f6686a73f9c249802709563f842108353080e12a4260d21f1ab5078630181e0895310440118c310e7a1edc4c88fe288433f9c2558fe111ea10461da8fe286a70d4c2558fe11fce009c27e88f9082a3814072841a86a712ac7f08fe7092612e421083b31fc60d4c20884131ab6008c2608c308827009c90f441189563f847f183b3004e104420a840908263814019841b1ece04cc0a78f450952011c6ad44a982c6028c25c8c91004630c4935873b0e82042c3c481890b323fac6298ed709863394ae782f7225910867f184ab1fc212a47f383b50841130695d873c8843009c64988e30a2e108420a8e050066583403944b3878a4ebc693444393ce248a21cc0270d31016e0fb805a88330264738805887eb00bc1f7c027008d0f6620a87be856b009c56791db1fc23d14737813526463fac15a83b31fce25040518599050a060c70242b5804e164a07fc0ff0a261b4c15e4285882a545c4ad4277903e15ca0f1c3db24e1061e206835d1fc9040e0b381651fbe040c76b4173a9763f8a056d1db1fd1029e1ec8fe2813b167492d96928123059c577809c804f0ad40138f6680bb10f47f24027804e356c00f80ad1fd2017413b8fe70b3a5a4c39e87410e8a49bc3c487c127aa3d140538fe10122101c2068186812309dc7f3809101064cfc02c84691cde10f40f140a7804e356c0568fe9003e09dcb4987450f821cf49378fe70b3a0174041841512b623c499f8284804f3f8c0538e05015a3fa402e8fe7004e3f840b98407081a167c7f241739fce10fc7b380a71c0a02b47f4805d04ee020c4ef87f90fee4944961926f267e39bc1f78005075212e425f817287df029c7028f67267e39bc048808300b20fd409981370a3613247a240279ece029c70282771fce024420a802713be1fe43fb92510fa649bcabb89912ae2016476b84931cde04cc9bf40ad80ba3f9c0488fe307de381405680ab1fa63d9c20c8fe1082a009c7f6868311d21fe43fb9251258649bca5d83f50972130220cd1db015b0fbc7f1805d015a3d9a089c4b9297502b67028d5b003e3f9c21f84e104ee024421c83d9015a1d2c3bc87870fce1fe41228d270e7605247f0811308d24f54203840d06133d140c3c7311fc9044e7f3843f012232442c8859b0e66146c1fa840d08323f942978f45026e058c0c381130fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x27402d8fe10f0e1cb46188d5b24a23fac7b3801f006652ec07f844b013f0ad476b409d80b610447f0407b880e345200fc0331cde007c7a2807b026a3d9a03dc1131c0a0274212807b1fc102760898e05006a016c7f081131c0a009c038813300f73d9c0198e6f1fd2007c7a280b302c61d3c7f3405b822604bc702401f8066007c7f5852f02f6016c0998b0f0259016e7f38fe90226381400f8feb08a214bc3be8fe1006639bc02d8ed7016221c43af92132aee3f8a02dc01f1fd605ec2978451004e030c8eb8b4905060c84161401f9fce044c7028fe907d200cc7378595003e3d9c0b4807b014606243c387830f1648cc3ff87c12af23b5c0bb809d1fc2109414f883900b60ffa04ec0a30b2a05a40c4878b0f821e1c3ff878307d2009c1e4883900b60274439401f822638141f48fe7003e3fa42ca84410266300c20384251fc20f2404f84690ff24944053409f9fce044c7028133014a04da00fcd5b013e007a03dc597006639bc1a8835d1fc23f8c24b83b7097601ea089c0331cde02b47b340d3806639bc056c1410011007e7f48fe5006639bc6ad80211fce0f542ca8441008a4a5c39d874124261ee402d801f1fc2029e94c8fe280b7207c90984410b2a3f940198e6f08a63f8c7f784bb0cf605ac2f4874d09ee13e433186e10ade0d6424a88532329007e7f48fe70b2a356c1ea8441006639bc01080450e8a1f0423484070a5a146c6ad8fe91fce0f540198e6f0042011439d881f0b2a11047f184bb0add002600483190012356c05680331cde034c0598f451fce00940538407081a3f941ae8729003d0026056803d006639bc06980b11dae02cc7a2817700123f9c01280271fda012c1d983db1ece3fa42ce81130cf61a0c7f78fd3038208dc7f2805b04dd044e7f380ad004e00f40198e6f00963f8c21f83db1fd23d9c1d980250272061c20c40d39fce00cc737802501a63fa414f81131ab61d8469341139fce034c2cd8fed02261a0c26e8fd282273f9c7f1843f01a63fa414f8099006639bc012951081a7034c6ad8fe7013200cc737802500a63f8c3b0897281a7476c056cfe71fc2256c3a5876324a200cc737802501a200cc73780b101663b5c7a2846d02263f8a004cfe7013200cc7378025015a3fa40a48fe10792125c4ad83d90e9600240694149815a3fa433c8fe7006639bc0128fe3077a10fc20c840d1fca0d747b38139887e00cc7378025077a10642068fe5080e02642ce950d0ff61e240c493d502d23d143948fea815b3f8c33c8fe7006639bc012843f015a3f8420a83b5083102b605680270cc902b633c8fe7013200cc73780251ab62f7c7f083191a4e029c39d8745080e103408587c11fca02b47f1843f08de164409c8feb1b9a572c7a2851b290e3d9a09cc8391ecd04be01384251a260d7409781a4815b12e405683b307b63f8c6ad8fe702723b5c269801f9fd6007c7b340ad815a3f9a00fc0331cde05042cc801e815b02b447a413990c63d9a028c02700a102b67f183bd015a0c62088c0a10e5503fe25c84c708da3b5a077c0331cde05fc0bd8ed71ece3d1409a868e81274a1c702405998624d24478403380663f8a011c0232d2500ce7f380331fc2009c21f8093098100ce7f38fe301de3fa40198027077a01643fc872d02223f9407f8e051a4e130207fc425083501667f180ff027203bc7f483bd087e01642c884131ab6027c234840707ca553a09cc033142104460778fe9077a49440a4957481ff3f8c0778fe9077a10fc01980590b22009c07f835d05ea3f946898e050132103423487f9022249441e940ff81fe04462498fe301de3fa41de843f00b216442a28b1909ee450c1c5880f1fda484c22183ae81ff124c7f180ef1fd20ef421f80590b2212e427b880f0ffe484c3fc95751fca16ac2bb84512b321df42038e05013211a2077c02700b2487c6ad85911fc603bc7f38319087e027c0498fe1095603fc2038469000a1fe207fc0931fc2027c01980590b22009c689954f1c0a0d7423c40ef9fc63f9c02c8507006628441d98027243e356c2c8843f013e024c7f0803b1fda00143fc846908de597420386790cf63f4c1d08fef046e4aa2049c03300b216440888c31269220fa019c0590b2204cc0498e050066053c7b38f4502c603bc7f08fe7014606243c3872d18620fbc6ad40ef812638147b3814f1e8a058c09980590b223f9c05181890f161f047f1843f10ea104c18c805d08de092c1398fd280bb101c212805d08d1024e02c81330b2203bc7f084131ab63d9c7f38319003f024c693801f0e823fac3c486848123059434784bf01221e0a077c133004e13045ef8fe6814f349c0498bac813b086c04740599fce029c7f48421004e487c02c4091a42648941d4800901dd01667f38f67013a3fac07f8fe10076029c7f48d5b00b2024409c8e048123009c8e8841b084a3f9421e9269041a49047e9896301223f7a02ccd5b1fce3d9c04e8feb01fe3f840dd83b30266007c0aa8e04803f028c00f8d270e7a1d04937878900b233a49ea8407061105560998d5b014e3fa47f3814f1e8a058c46587891fc633440a4c4b90a8902760538fe91fce06ec1d980270b2a110404e8133243e356c04f8f67264a1e1c3c5872d0f82349c2348e05080e09cc6b9409d813a3d9a09cc35312fe0b84448409d82d23f9c0518441014e) (q (ReplayFast.packedGroup 6 0x141419386d10e0e007c245958f018a1ae42eb83dc803f0b6c3688505064e1c3400f80232602097434c85da8047141437a801f005e011c04182c901f5007e28283e4802708a47d0401182f61ad400d400d800a3d9a004c2eb247d0016013800902d23f9c06980a30b3238140098fe1001a101c6898133031200143c3400d80123f9c05180111fca111c0b4800d000a4952006c01f000b00140698e051fc600349438318801b00447f283570e5a49447f380a3006639bc3a6800d2a36356a00fc0d31c0a004c7f0803700123f9c2cc80a302d200447f280270f0e1fe40c4818d229604cc126806f04223f4a009c00501a638140048fe70b3200447f280590f5d00167f183b301a638140048fe70b32028c0b480111fca009c1ab80131fc200147f484bb0e9a1f7492887890ff200a4465401380223f941ab80091fce16640518447081201642348d5b0ff20034928874c800b0ecc0698e0500123f9c2cc80a302d2009c1ed80050f0e1fe40148188801b002401984bb01fe131c04f8fe8801300447f28009087a3f9a004c0091fd200341278d5b01a6004c702400d806639bc7f5801f1fde009c0068fdf0056008cab393b702f63d1409a817f1dae00247f48fe70b3a02447f140239fd6007c7f78455001a3f7c0b380091fd200cc73780270fc61e0c01181351e8a05ec04782371fa60cd40c6859d1fcd008e0b387e30f06152a00fc01f01a6381200fc0091fd2008c127801e8047008c7f0800d1fbe08bc0048fe91fce059c01380a30b3a559443a87c1005304cc02e8d12804700447f280091fd200347ef8167045e008c6ad80331cde00a40098e05012a103cb019318805300247f4800d1fbe00a4015c0a31fcd00a60088fe502ce08bc0118d5b06aa00cc73784970052495461387d30f060dd4203840f1c0a00ac601813302223f4c68a862f1f99008e1e7809b2446008a006c0091fd23fac0088fe5006639bc0138fe701a6028c2ce8e0512c63fbc0068d5b004201641ea9693252e3f843a2867f0f823f4c02e8272801b00247f48fe7004e3fac0698e0512c63fbc0098fe300223f941ab8fed0cf6331c92887f92a1900267f58009001a034c0498318801b00cc7378feb00a2356c010809b008a1d143e0873b02164894396805b00223f947f184451fce034c7028037001a3b5c058816501da1f8c03d817b03023d147ef830b081500367f5805b01a6381401b8fe7001201c458c8fe300223f942228357006639bc0288d5b0042026c022873b24260eac36487450f821cb427080271922324c0bf807b02c6040c0b38f451fbe030c6628963056e3fbc42b85e50036064400680b5016e1fa423e407b80223f94222835724260eac01387e3043603a40478fd308aa3fbc55886631f9a01ec235405180b60024028405b80223f947f1844506ae01c47f0809d00b61fdc03f83ab1fce028ca1d80a52632058c0b2825e814b19e42ee821b0cc6323c7f7409d9fc200240088fe51fc611140198e6f0b223f9c051840900b211a46ad87f724de4cfc049407f80e200447f28fe3088a1f6492887f900b616447f380a3081211a202dc0111fca3f9c961805a80e33f8c0088fe50066027473740099fc600447f280331cde0ecc038807f0012027625c84d32aea03bc76b407f806639bc0388fe100520ecc0088fe51fc60d5c22285910a1a3f9c051840908d21fe492887d31fda01fc1bb85dd0b9207845f484c280e30ecc0088fe51fc60d5c22280331cde009c1ed8fe71ab63fb40518021008a001439d8779242648941d585df12c63f7c0b38aef2cd23f349db817b02fe3d1476b80b3026a102cae4873901d9016e33e936e80133f840088fe51fce102405183b31fc63fb40048f4502f6016c47487f90fee4944961807f26de177c28d868880b7009c341867b1fa6455c7f740099fce028c0198e6f026a0024702805b026a02cc01494f680b700447f28409004e23a460f82230cf23f4c7f78237042209ba008c0331cde3d9c00880ad1c09007e6ad801387664a1a008cfe31ece3f9c0198e6f00b63f8400f8f450166058c09a80a50026027403880270436023c0c08fdf2ace08847e9820b002207ba009c033003e004c2138158814b10fc051802903c9007e04e807100263f9c02d8fe1076a10fc7b380a30852109c00f8027192605ec047821b0e26169c6e684b909a63b5c0b28e6c813b004c7f3805b1fc20ed421f8f670146101c0198e6f1fd602940b48599031211a409a87f91e8a494407f94ba80e3004c7f3805b1fc20ed421f8f670146101c0198e6f08a20fe47f580a502d216640c48469026604d43fa8f4508964fd476b40139ece016c7f080331cde009c7f380a30026022c21d84511fd602940b48599031204cc09a8c0300e23d146ad800f1862029c09540139fce3d9c02d8fe1003e00cc7378013013a12e42698fe31dae10fc1da8a3701df4594aae409d9fc6004c00f8033013a356c60180ef0b4a05642978b1681df02746ad8c03002600cc6e681590aae100204ecfe7013a004c7b380331cde03bc2c88dcd10623d12077cfe700b63f8461887410f1210fc0098f67014600cc737802701de023c10d811305be3d12089c163026a261a009cf671fce028c02d8fe1004e3fac22081690b3202940c48133180601c46ad801318620ff4053c73b0a3609da052cfe30f06) (ReplayFast.packedGroup 6 0x18436286df10ce1fcc432873510be1fb428384fd015219142a38e59276a159c9e88075188255bc61e83e9116607fc625407588c6101c030867909c224f426585a115ee01d447040a989c2018436286df10be20d441593fb120d01d62838935120e251c270804d0dca219439a832f0c8a396403a8245062a0b1c1a34075809a1b9442f86bb0a8e2334ac58547119101c68a2818307bd015632787d700e20154063864f0e3601d4055949d01a6421407480a90ab214242d640e98e3648c436780e9254e486c02740a980ea540432780d3015601c406390850736046c05440e9818e1c6c918876f0d9e14249538be705424d32054c071008206bc05440d380ea0b6c038871b01a502ae03a82db00e2193c38d80d30bb501d606380ab0c9e01d4030843700e20104075827b035e03a46338cc90153193c38d871301521a6a074c4371cbd02ae038806300aa031c055855927b902ae02081af0b5613844828929295207ac479891506d64dca054cab307d9029e7a886311f2501d6038864f0e3658ba038c679018e01541d9875700e21c6c93285ab0a1a06bc03a894900c213748478d8f1f26389c211909880e306bc02a871b0b5e14ec385864f0b56143427092650eae14944d080c700e20b3c559827b290a33240d5836908e6194c0538061295a241c44d93eb11c1029e41694a922ce2e62038c64f00aa16ac28680c70a4a1d5c38d92650a0216bc29d80750e16268411b8269067e0b1c348932f13f601c44ed84dd05de252427083b30cf201843de86df10be200c0538e491c8238cc7008e0f1c12209441c80a302ea48d43fa40a780c2138405385dd290a36841b4808f02c202a40a08fa11f7a1ecc7dc8fb110823552054c51d0932268a053c07b11ee1b6c2eb812d0d72577c9d8888a80e31d5c19f8055076619e4053829300e1029e06380550eae1c6c93285ab0a1a0a4c03a80012b8a2732038c06113b639ac7568ea51cea3a4c113889480ab06bc03880550b1e1d5a02ac0e900e2015468888f7018e2c5c5bf8963009e029c2d2876f1291029e3278c2a80ab01c4327871b0d36163c38d864f01521a6c1f68455018e029c2ae94430b4a1564030807104d246344b1817b05e6321472394a300a902a60638071162e193c38d80a9015606040278c2a81572dfc8ac40a98c9e1c6c038858f0d3501c6063864f0e362c5c038857d264d01c636a94850b7a15fc063864f0e36456434d80a9015601c489d80ed23ce4e640fa40ed807a16f46338b3d25a61eea074c64f1341031e88f80e905b6541406383a281d31c6c074806312ae01ea074d11f0c9e1c6c3eb83f724d21a6a069c6a70de2031ea80813a818b0fcc6c040b78a2e207205ac015144902ce2ef963e815b412c7fd81d11b51029e0cb8e22814b2bfc5e481851399027e528846314f1027627f86f48127018421b40918b46069c1574081844a22b485183c71b2d01fe0308d0080f7193ca2d40718d4a27fc4c7405d8d66175c25a405baad609848d44059961a1b92028d2b1065501162f3945e806f4e94006403384120caa015c2c700461242014cbfd2b8215b42994023805639740118028805700ac2de81950c66008c1878c3a8057008c9d28029861e0452003d52f000d009e44480f329b1008e019802907ba009c011802f008e311c01485db0e2258845728085186e1c9450280f11cba021c338808309ba060c00f84e10a0200dc80d802b008a43da015ca0703f600ac30a8463128900de07084b90d86018402880372192438c725905f204e30f40fc82e8806f018479985db0e1a1c248998c9d03e203aca79834d051a4db497d90e10b324be2013c023005e011c62380290bb61c44b10870d0e122b940428c370e4a03c472e808709ba060c01f801f17b60f74270850101c244cc64e81f101d6535c20095d7253a009a014d309004703c472e802f003e008c1ed803300b200a402d8047059e598401b405b805e0f6c02c80eb17b500a601183db00660e2c1c380f11cba007c1d98943005e011cb3080870106021426e818300b2005c00a80f1007e12e41ff8e6929ce06bc0f7802880b300540634029865e00a4149805b29ae0184799805100b208ac45d840d0dc221943ca805d21ba3a6c278818e80bb17ac0ed405ba036016401580451fba10340e98e0a80b33ccc02890e31d5e0b5c7254037806e0fd2028d00321ee17ac86b4045a00a178c86c4037aafa23ea019c0f11cba00bc02384dd2a3d00ae3068b6c804703c4011854f1cba00bc00f804709ba020c0428017002a06bca7381ef0f3a1a5401480eb203618048194029852a0d1c05e936c8047005c00a80f11cba00bc01f801f07ba138427e85010306011c26e80e1010a021c01184d301ee02ec06180c5059e06bc0ab90e726aa07bc477882f0055008e1ee802f008e140427e80f11cba007c0119355005e011c042802301c213740c184e1002e0054078803f29ce06bc14982c703de00a41a68b73066e2b64015c02b17b6406c5ee80811162245435f860d072900aea6b80268053122c0668015010a07bc043867101c2060c00b803f238e0a2c08e9169080a137c47786c1004e2f6c5b88a031775009e50280610dbe4f8c43288b70f2a009c3cc9022804f33ec5144023805e011c042848b002e03c4167829327c21b64a6980cd22d20b14145940e803f))) (q (ReplayFast.packedGroup 6 0xe7400a80670969005623f827b0032333436c8067003209ec23f8ccd035e0e74287401188fe09ec00c8ccd035e00442af85a901e20d22008c27b003211fc00884c50969004600c86d908fe45740d794770082005413d92ef24ea33341ce9141098a11fca3b81c500e209ec8f382950e420aa451d801104ce023a00ac6d908fe45740d7947704f6333400d84c527c212d42518cb90029006623f870b25560c3c00c817b052612d200cc47f0e164aac187801905260a8caf484b4803311fc385827b035e012c00b92ab061e006437c86ad0e121bec36c85ff07d64e3c149821923ce12d485e9339014e385a025c47f0e1651dc356816702f6551c94f814909f61fc4025417b8df21ab436c80870b260c3c2fd82a3055229320b3c70b08fe2e7425a8149010e554ca9041498df21b64aa3929f273e4f8470b92ab014d01ae36c80f700d6002416241238df2029c1ae9582814f0c3c8f2804e80970c3c8dd804a80e309ec23f84ff00e2029c1c881230e0e1ab437c81a1293a1fc2091c0a700e209ec2eb9274814f029c13d8c5d09fe11fc65286d90d620522053c07109fe09ec36c847f0e1e1c2c2568857064e00f41b6407189fe529438787c8802b029cac680a700d605ec2be858108aa11444ba80a700d601c49dd8287001e005436c812309fe2f9c0b3894e824701c44ba80a700d604b428c84a70246060441e4123801e01c400b8123035e0e72091d1370cb21c8471b843480e3029c03593bb091603dc00b86d909be05ec0c28181030e138427e85010a0a0d6c0918c0108aa04b40c68b0f25a616d40c782a30bf201c20c7c2b101c230e41048695031e0134372885f2ae61e94505833111b5063e052890f1289048e00781230302029c03586d909164eec43c4123802e03dc053806b0db2122c26f817b031e023c0c281870a02060427e835b0a0a4eec1438659024658c46a3852f086a1c4c3908e370cd618a20c7c1870a02060427e835b0db203dc053806b0916137c0c6865900ca4bec0e3418d8302029c03593bb09161b64007887882470c7c091418781ee122c8f880a700d64eec4ea8181814e005c007801503010616053958c8303175c0d840a781ee1b64ac7818509fa1404070850507b6138436c848b01ee137c1d980bd019e0a1c00b800f06d212e414991ef0a9e31cc1878023237a4bbc003818110f216d40538695030e01342578611093e201c3ea85d117a9061e8478d8f1dfe3e4c431907e814f0384934894b263e4b5c19780a7009a12bc2f8861112761fbc17d875a814f029c3cb4185801e00544ba823b03ce059c1498e5a82ff2b7c30c953082cf0e042eb81ec81c71b641f18975026e493a021c2590085024604886070c1a24e2048c9370c3224fa03fc6070f2501f6243911080e30054007918b163900b663c802d09c23214048855900fe39540d781ab036615ec14883a50ecd00b62708c85012201542ac807d00e20184071886f128e32a429591b7005a18ec35986b709064b643de91890fa237bc3b64091927a01f603e8c8518f20244437407d8b7201c403088b30332059c459886f190a31e42ac86790b42172417e88e10e3e20ec32d807d18a21d9a0b3cc790b7218f403081671756449a0b3cc850a4a21ba03fcc8510de138464a838b127a138464a837b18f601fc28180bd06d200ec24086f900c21684aa594d30c1e1f54432920280ff32142708c9910dd01c6642807109c2565c03f40e3927a0e2c437407181c60614495854100e2138403f806111f21b140b38d0081c701c4270807f02ce13840bf807f00e2061461788f509da168407186ff24f6247c6768c04830b01c4270817f00fe06146178e5508cd061603884e100fe3954495854111fd059e1b4875080e3242c2a084e702ce05fc27086dd1816242432a838700e1059e8ea880480ff01fc44d8543125501fe43784e102ce1b146428c9519320da41c5807f1495059e2708167135a15345bc41678df231ec2408c951932059c1b4837b071621dc3e186c100fe24820bfc17f14a605fc27086dd09d2038464a8369090231ec37c8c9906f60e2c0b3887713721f0c360807e82ff03842709597297e03840bf84e101c2249c2a088d511f905fe27086dd0a8e14f427a84eb163223e464c940882ef294c03094dd0c824f8c18089bf135a15a44db40ff8592552407f4175903205520b9c47f0bdd05760ae88d282d70bf432587a1249655620b4c04d0dc1059e24091af104d058616382f082ab0b242df40ab902202aa0a4c47f22ba0a2209ec6c7099904e61af852281c7158407141378b8a3012097c53f027904ae00b82b2822b122426d411383661352088c03d1379042e286804082070b243e380ff85b604ea079c2c9052604ec077cc5d0e1e4e1a076c63f0c6d03a61be925e81a71becade816e818f0b24369827b1a160c3c67c407b8e2a0e1c03d40ab9f623ea41dd8d5480eb037c07384d480b7016c285894880b701d44a38061015655ac06384fd00b60a4c09f805c815702ac49e40c781d61c74055893d071601ea055c4e104d502a61c2855f0a0e13f428580e503724774447935b143a4d149a8815880eb141c49a84fd124a018427086c50dbe219439a8075015202ac03084e1120e04fc4a18621070a116c32c88b2815701d44a840a980c21b1436f88650e6a2544942407589c2) (q (ReplayFast.packedGroup 6 0x235a031c007017600ec02f82811a1609ec031907f1b1e0b0c1e280f9030a593a031c0070076017c6858281086e09ec15688571baa207202fc03b1a16001c02f8187055202ac156827b0bae1ae440e84cf01b9017e16488d68077017c01d8d0b000e09eca808063091e10dc04c80e513ae0e6436c82ad08bd0266685950109ca018e02a80d680bf001c13d805f052a06ac2eb80412a02018c02a8d0b04f60ab405180a5009a10dc04c40a3855a06ac2eb8d0b04f618b404cd16b19a5017ea808d0b000e09ec247843723520ab442b945f000e46a41568d0b2a02123c21b827b00be004423f952680bf342c40e8d0b091e10dc42b85170e36011601e8044802b0f0482a4009838a39e2003cd0b103a061c16480070d4a1b6436b8009002a1b041b484e1129255cc6dc893c802b123c3b885150a2e0e2454495288013061c16480070db2342c0048055016d00260d781870592001c36b82ab0db2342c020826d03020e9c0564007830e0b24685827b0082001c00485d70bb206bc02f82a3002a1ae437d8707236602ac6718692802b00246858187000e0b2400a881b1bd9017e6858187000e0b2400480150bae09ec16291bd011a57a40c740158bb206ac2eb803d04f60e0c00a82c5237a0234884860a802b06ac14982c904f60a8c02f9109019a1ae49dd814d0155002600381870592005401e8d0b001201de43c81391039002613d801519f2069c096875c800f00f40c382930592342c13d8041052e17740c88007021e0e7c1cc80c913ae04441af94210cb21c1c3a485890aea013c4c781170ea6230405882110d2e258c60d8758800f06440c3803d05260b24685827b052e124c06981f70022069c09680072b0242f41ae80af2b7a03341b684072176145c004918701321364907810701ea072c04081a3075a01dcb2a89610882028c117922f1bcd02662ba954708ae147c3aa92e90876114c3ba935701325002004c659025a0104004817b25ee0862069c03d026e06d2003c187032200f41498d0b04f601040d3800701a656f4669870b009e263c8fb88c102b250c2003c27b025a010444c8007054605ec37d86ad1c5617fa0bdc2c90022255428b84e1167605ec1534007859200444aa851709c22cec13d9187009e07140bd80068323061c13d85d7035647042fa82a30322378c3ed87ad009e0d0a0c8c1870bae470415185f5035609ec0c88cd30222013a0c8c1870bae470415180170322013c22995468323175c0c382c91a16063e61d8dec831b0f1484a41879a16235a0c2c4ab0a290606026821e82f716d49078107129255cc505893c82f341046d181d11fed05ae13f85bd0369059e1318bf280a30c945dc805082c337ec3bf4149a80a2d62096c1ad2211042e4ed832a800b1c641a784dd23d248ec16580050e320d3c08593a7001a07543368d91127e19ec6c4410ba74e00342f081d50cda3642002d23b05961c641a793a71f2600140858123837e22f2085d23b1285040e107937c81bb128428a408981120c748de82ba819f09ec16386d91146369a055c6a50d5a10dca3680610bee406c3b440a9820608fa053c6bd27a5028608588d080e3005c27191dc80d309f464040678dba019c05085a1009a01c432581f70152217c41a825900d1019e033889a8143192c0fb80a10b4251f402687a3151e05843b340a18142250c038820300e2192c2e48b0d014e0da440a80a98dca13848d08c78814f172403880e50ac207dc3bf91dd04b21812050c64b255d01a62b085c901ca057c2e9806906d21d440548ae080e302842d081f70b92563416395af2b624df465d827b014e192c0fb8071255e1db470c40a781c2192c0fb85c90b42013436c80a12b1a0b1cad880cf11da01c417c88c30dca282c42f86a11006126a050c5a100e207dc047c80104b22a3a038c04d01c2231a033c1330b420134180864b03ee17243d180e10a86152413d80670082563416395b1011e01c4893408f81c214ec2d092af009a1a74370885f106a174c1b493a90eda2f0a033c3010c96168402687a30a8603849578e1b00ce1b84038c6c1220a24aa033c54901c2192c42f8869106a1f2c2e685b500e225b40338aec80e305ac9764067a8f221f2032c6fb12a5012e1ab84450761009e0138934802311fc36c827b0022297427e804b06f6019435686f91bd2100c027806b0db246fc517803d0db2019a035c03d0db247c4033c0f702460a94499406584f606bc008804b0db211fc8ae84fd0eba47c407b8cd2809713f436c847f173a325426b916923960f7a00cc09b014235fa008c011035e01c413d86d908fe006400a875c8033263400881af00e209ec36c847f008200543ae8b9d0032123cad58f928033010423f86d904f606bc0088071002a1d745ce92750c524574a1485b525560a4c59d8c6f0efe138424795ab01563ee45968b0314160de200ac48f12f900460d6801100960054149854e802b09ec00c92750db211fc8ae80151c9a012c00880f7058a19642af854f0f52019c955807123ce12d42c3806b02f20194093886b0e42196471b891c80cb05e407b86590db228f409687212b5610d49348065064219a404780dd014e3efc7b9862f1f6903766ab8d510c5e3512053c1d10af23dea047cf631ed618bc7b7406781ba32e2025c01904f62d3a00ac47f04f6006466686d9035e) (ReplayFast.packedGroup 6 0xa4cb03410f817601340758061086e2ed42ec83e100f5035e05d804d00aa035c17c82fd021e2bf4a4a8ac6821f035c17e80bb0012219439a806104a2188432e8079292a51c40f98b17058e406203cc00910ca1e5403081dd00f201340d981ab04f6182406c8af881af013405d94ad008a031c5bb40bba95a24ac05d88d9008a24ac46c80bb009a52b402a806101ae1aec96c86c718ae25743268a5081af035c29b92d88177013402a80610e061d9c54781b30356041c37d826504fa02ec8b986e1020a217c40b810f0c66044418088b2822324ac28e91151329043e4598301138e272c086c65f09990006000814302963802000c001028e39aa083c04d00f601842ac96212c3e141c01684f280df1c7c32a855b1c5e0e1c8a2806f0b5e020c930842e81fb141c16a40f5835e0136026893c81d34fec03d40e3814625ea06ec0e100ea0e2c20e40d982d6000a06bc6c713a5034e02f807a809b1684004885f106a013498340cf97fa287a066d2b9125503260729543162204c2063c99300f5030e650818a80bf017c32c839703060e141f0405f80be016c64c405f870a017c02d83e680bf0e142af818300be10c49458e1b080902e635980b8817f155449540bba9ae05ac3de40b7867a23d2056c6d30de102ae83f81d51b0901263e38048814f001c09d40a586de23d2051c64f27f60e1c173899d0532212a049c093242102763e580a680cb019408d92f3253d02669d28ff281031bbc37b86d112ed01ee020800701d501de2b48cef123204d4ad14071aa024d34038947508aa1482038c07b0e2a193c040823d059a4b140d9811308561aa43558017052a056c4bf807700e10206020807baa0201ec0d7934d156651d203dc64f0e2a1a6a03bc20527fe14e2038c055047a01ec2b2406d80120512035c2090461019e7198e0703aa348a031c6ed1b65012638b82db12ee48c2001c003000e1f4402c4003800616f436b804d0dba09ec0d581b30a26372c086858527a243e2001c0030dae001c02c82a3254d000e02a81af000e0164163826d27f606cc0d5827b0b7a1b5c004885f009a1aec44f8ccb0092000c5478a050f49000e13d8cc9000e016414981b3035616f436b855d02b2032c236810d093a000c9a24049821a2dda022c0090077217c018c6bb0f49002602686e5005a05a43618943001200ec5ce91e7290611fc02686e509c205a4360800704f6037c0ec861b038601ac02240098132001c0388077125600c400480490a7e01b40318489128e238449e9421119a0bdc0334063809a1b9403184e112ea3412036c063009a1b94270806c8093018c02686e509c20124036c65712ea03a40d44049809a00245cb807100ee018c0b4869d172202045bb83170cb20124036831b228a0da42e58835109a01345c8803115c600245cb86e509c225d49ba801b0f0a070c5244081809a00c40048b9717222b8c03186e509c209ec4ba806705ee233437d81ad26ea069c13f40678c860134230816880c7013437284e102d21b0c36e806300ce026403b8adb125501de02686e50cc2463a033c099116601dc00489470c8e019a03bc031187d019e018800902d21a74026889f0bda19749c481991279018ea068911114a038c033953d010100c603882c7009a05a436186e51286463c01884e11012016406c40318e3e00c4a6f88cc806301340b486c30dca250c38f800909c21a7c404918f0cc224ac27086bb128e226c31d870505f6377c2b38907223a5112004c031001201dc38d804d00c61b92018c04d005a1b92004c04d0dca00b4003800900ee013437284e102d21b0c360894305061bec02a8c2d1736507c42b83a108fe25d4a4f4009800e026403b804d0dca138445485ab0afa30b42bf8009065257a489d8b9b00aa00c42448254813305a4361894280ef01343728c79007705a43618943009a1b94270803b01c6001a01dc0710022013437284e102d21b0c04084f5007601dc5148067179d02065df8067144101de09b897508fe376c63a83dc80e3013440586e480c71384404800700c61a6c38887e480c7015408f8583019d017e32a8e2480b301640018b2e80b30df41c794d30dae16f409b89ff061e17646eb80bf0529013e06d80fc80772cb403389f8800f001c47a40158dae47040e485f4800f0c8c0038d0b00761b5c00a804f05524a9a027c5bd0dae09ec1878cc9235209ec42b84a502b60c1a022c6ad2bd250cc027401580761b5c685827b026e00541878cd300e233e200ac0150076017c36b800704f60aa48e086ad06c21dc402c804519f21c6c008851680b300ec00382a923821ab435986d72a4d0056685881d0076001c13d8d0b00be041c36b811710ae018c15485f9238216d435982a500820da42708077007a33e49bc839d094e00440618e4d0cb2145c2d383650102072c4a4843500b2084442f88350b9e2bd419a904b002a35fa03bc6b32a4d018e83f8d8f078a42546ea829480bf1b5c685827b0592031c8a6830f094225bc35c403b80be00ec16480c7013a16fa01dc27b0076017c6858281086e001c04c82ad10ae018c1b4803d19f20e742af8077034e04b42bd86b909c216d44a4805910be20d42e7893c80ef00f46858281086e01da04cd1a900c700ec02f8d0b050210dc003827b00c60ae4154885720fe363c6ea818c80c7342c0038063054a)))) (q (q (ReplayFast.packedGroup 6 0x15e484740c7877e23d2061c3cd11e902ee1eb88f481730f1c47a40b5878623d2051c61311e9027e30f88f481270f2c47a4089877223d203dc3d111e901e61b888f480ef13bc47a40758c4a23d2039c51b0b1501be299892a80db14a44954061824e24aa02ec12112550156246892a80a7155c495404d8aa624aa022c551125500ae352802a8077211c35780b8806308f4000402d8b1a468c2c5402b805e24ca014c53d025e01da011c3dd032500267c28f831eca178c5d3400180022522001c4811255000602680030052000403d82c700b10006004804d018e00a40018989004600a400480030002013403d82c72b1a1e6c1c980890185008e014800900020134529802b01ea01ec0118b0b2311008e01480090006013403d82c72b1a017c018956b00460982015c0291312000a014c04d035e013400480c7009a00244bd805f0052535c1c580010dba00ac01681cf00624b9c03a805d027e36fa018c061140a1d9c96c402d87161be43cd81610efe06ac1488c130db64a32015c029009a00244bd86dd00561e6c05a94790db609f443d402b809a00244bd838b036606ac13e9109074a3792014c04d001225ec00080612ade2a5c0168029005605dc2c2805b21f100ae1c5805b192900a602680c7001301340d780310052000412c807b001200ec4cd8a2c801300c401494ab00020964026802b0012038403093fb152e00b437293e310be219c40187f3008a28245108a1312b2187450b4045860226fca1e8994806301340158009006218ec0228a9700590116026802b00c2000403d93fb008a0384001832f0dca4f8c432886705f20bec39a87f31412113c510404580c22af44f08aa904a213c4619943d11ea4fec54d4031806200ee004800101c2018401d8c5700d900ee026802b0b7a0024000897b1d4252b401d9423265e397201dc0e100c200b49f140318056002400080e1009a01840d58633005a1b9442f880300620be45168a130f02285a018cac715521e04556402b801200040708003009a0184018803b005603d40298673008900ae01d803100120004001804d035e535c0298055005628b202ac06100a901b6a5592d880ab535c0708641005610b417c8ac680a725ec07188cf1d4100ee018800900020384001804d00c24e9401d864f23d21c749aa81f300a60154320842d05f228fc0d981bf00e63f440fe8e0880ab018407089e1141218fc21685bb00da21743d5885f10861aecac58959048e24ac07682d326d2274a029ca2901c2018432080459c3210b201dc0e100c21aec036885f150a1e940d7803b157a0be4510403b80c201b4432873529ae3864015806113a200ec5634031809a06bc018403b8a62027c2b8403180120004070802904b20184036885f0d7600ec030806d10c20964018403b93962f1c5278a2c8063535c35d802b14521e444e3402b821a1faa014c00104b2000c004804d0c9e25ec07185fd00621592004c0030002013403086dd005601ea001c0eb0012217c000804d00c21aec0d781b30356000c31c87110c9e1764109803b113e40c414987a5083a0382001c0eb009a06bc00080030a7600a4a56808f008900ee02681af0002023a014c53b035e01ec075800910be1aec2b180a329562a3c3d24003809a06bc03d80eb0012217c36e80010d76000c014805f014603843909279105a52ac3d24029800601340d581b3035e01ec000802901ba2a3c0d780eb295a0112018c0b5022500a636e80eb0e42281438992790df220b40e78044800703ac13d804d035606cc0d7800104b2000c01493f901e2472c5c4815f0106230400b8293058500a60008003009a06bc12c86dd0052021c46080310e42091c4c540318052000c075827b009a06ac0d981af00f60184089843701b603643ce869504e6057a014c003009a031c0d781b300f601cc01481130126036c56c40298002038412c80eb0012217c35d8a0510021e92001c04d00f60e1c8d591cb27ae01ea000c04d00aa000432a855b01ea52ac001807b27f60e1c8a293bd2356014c01480eb113e0024067885f0f42492403c8afc8053156c5da9471236a472ca908158800703d4000804d0052034c0014029951e01ec0d9806e8007013402a80f529560004001803b00c2002403693fb12f5000e030800310be002437086c71119000ea5580291ff2284c0018b96805352ac4ac89cb0007094430480e9134d000602681af000202ec026805500c201ec45580030062227c01480cf945a182451440318aa21be438f8c2b058e1764b0388831ae609cc41b89068053000405d807b115601340019189035603f4a56800910be015435d8031005204345b5403195fa2b2c6144029809a015444f80010012217c3d08153017601ec4558003005a0ecc0d580fd295a219439a859100c21884345822b08ca116420b802905fa01e2014c207050a2142000c0bb0aa201ec0008577019e328a000c04d0176154407586f9185617641b1807b000204441f04001809a015405d85510df203ac1b181070f7a06ac0d9802900c200b436f885f0f62035c61585d5295a1b74a2182011422251c018876713d6107c36d800112b217e432e813d12b9035e5e881b3295a44cca738627016a04ac10087672cb2474c0828a2d14f20b9456340bb809a06bc05d80d7116502ee05d80eb021e044638f93f91812) (q (ReplayFast.packedGroup 6 0x1bac00040ad8dd20002055c6d10001029e367800081431c54000408b802a0c92044c015110901f600a88e080f3005413640778dda000203ac19f003501be119801d238501ae00a817e80d30054afa40638002065c368801f022a033c2e38b1c80bb005400e8068801700540054059802a007414d8335116901160008f9f0b56037402240518022010a027c0010022142c021c0a7000900f6149800480670b6c000402daa0a000200ec0010592001200ac001059a0012006ce9303ae34ba003c075013e24e2002c001001a00140ba8001006603c40068005005a540413d86d3002a536c00382bf20d636044cf81d7033640a2003c001000a001c01980f1061e09ec369801d10da0f8200ec001000a02b4a80802d00660654a6d870f038a03c4187800d04f6007400b80bd01b60304346803d233a0cb442288c100de59b413883332032075cad58f74807b0014016801d04f64c7cad58f9301d6075c6a4403380020034002827b0da60b0415e817d133e46a2006c001000a322c00340058002003401991c3000a586c5dc805101c500160028942801b00cc00a91c3008500160028041002a4aac01e8d80800b000464580010bba00cc00a805d000a2344424800d0cea098c22a8984801b0174002800111a200cc2ee81cd001a005400e906d0cde059c02c4005806617740e680b3006617740e68015000a010e027800c800b177402180330bba001202ec0330bba073402e806b00c6001633a966104c60004002826f0619018e0318043800200cc28586770002329c355801d04c62534002804280d7003400a804e80c700040198015003a234442486751746098c22a906927e2419a02ec0330bba07340594059801a237483e84bd05d900ce01980588083010400c832480b3021400a906b009e0034119902903ae472c6c0404fa0d606dc0e9896b09ba40a2025d3b9126900ee470803984ae251a019c085238a472c11a8d72802b000400a8719242d00b61658000802b000418280330da609eca808007057e00b4a83850b0a0a536c4978039133e036c9ba808b002900b6000803304f60c1436982bf057a000489f804b000e00740aa8011233e141407b80f90e1a1c1c3879649225606548de94db011a00e48cc89ab00760864947814f0059012e000800704f61b4c02c8c8b047a536c027892e806f4fec9d24033a66a0004182801d0df64e8c61c8b0f04fa006405e819d032e00e400d803306961414285964700ba053c0a881190cfa0b640b89199020607dcb0691eb0dce334c946822d006e034c4d94037806e2ffa019c001161e00e41828c39032e4e8c05e80190066493c62394c90ded00ce0008305006630e40b88849033a4e8c16886f5229a3314336804b17fe40c484e9087089210cc7c9404b80020c149d186f5198a453461c8171109206740698037801a074c91c4033961e30e40cb8019274602f401c8a8b07b900760009143003a02840198019266900760508033003a0c9458780010032143413e80330e2e0d142d9401d8066007426e8d81006e00f683280bb20d500de8a1800080672c6c000401d806606bc00e40338066000401b914324e100de00080c5009200da019c001003a1c5c667911b052a1adc355916d0de614341cc80d920c100760009029113e02a49d2800d03a641aa00cc041000e0064195803300d609b200cc00100964aac13e800700821ddc0348d7312ce029c00c801d1ad215e4801401d80020b6c36886fb0172022405a8d65003a357a00cc00100964aac020800700d235cc1498d2b014e0b6c36884b912ce09f41a587770df634b400c81d303aa022405a8d7b1aee00763768cf90bb2215c01e93830bae319c11c4019800204cc37d80ef01620594aae876b246647b400c878701aa03440c4801d00f2008403b8da300c64e0c5f3404b8002012c3688977161e49c4000800700961b444bb86cf015600da025c0010082001c034827d0df6031c58792ab01e603fc025807119f201f4696815d15be027c052817880fb0104003810a8097000413e80c7161e029c25c80ff2556001c020834b00d201f426f9215192e4bec025803304d9012e6968d2b12ce54c403a801901da03bcaae877324661f8407a804b037a059424240f59b56074482840ef93823bc2076ced91fb63ff40b2955d049648cc242407d8002010413e80c7161e03fc053800700d201f4041819b2b5603a2063c041000e01a41499271001a02ae06380aa80670104003803280fb01f464b402b805645ca075c0011eea0b241868bb9064a01a4074d1cb1a59033e00085051ccd020602395a90ada12c2023c047009b0f948f0404780021c3c37786a90dee1584040804d0ab2234400886cf04da029c11e8ddb01ae011cb3095ab121e3e140678bd281030004387808100021c44387869b0dde1aa46ed917107c9035e00088d1113d01360d7804c819f186406b404d8e1e01344c18000809b0244008804d0ab219f401340c7819e02e40638d88819f033c6c740e7824a0d2a015c37f2b85004600080ef0da213fc0b98011000208f400340118db2004423f827b01d2039c43c829300560c3a074c6d9002211fc003952b14861c2ca9340e3a39635ca06ec27d242a2fba06cc0b7114d028605080008007000c02684b081af181c5ec40d381a629d430c8a6e81a718343038a70819f) (ReplayFast.packedGroup 6 0x360069278804f000c07040258006085a011c00d1429008600180f4803f0034898401b80060e6200bc003168d00560018a5a8027000c5c8401180062e5a007c0031551003605080008017000c00084e111ca02ac062400780e20002002d30302310006001801d00022ff402393a301ee00140038687007a045403c80690202084401980e102ae37ac083889702420274449400780060004023801d17fa4e8c07b8183255656ec47381571bd6007c0198107112e048444980e1013900160788003000e0004077800501c201bc00e804717fa4e8c46680f7001a4cf40d780fb042e02bcab980151e9635d47bb95f90042026c0b183fa800f01bc00080ef003a011c5fe93a301ee046c65f957b01264cf40ca810101f6003c0b54001800e03c4003801d00ba022c07b8457012600f499e93a5238606540538001011a002c01a8011002650ac13f801b1476161c039958f00da01dc44e40138006007402e80f7011601bc0d78217274a55cc0008457033a010c00992570249004e00180e1003a03dc08387a50f8a048403e8667258224c2008c035003a470c0428195274a024c40681b902d600dc021400b80060074003805d01ee022c03793a50002038400688cd0016046c7718cbd1aea3ddc70980b102ca008404a814101a247d43b195f90e96015a005c003003a017407b808b00de4e94053809308ae067410c81af0cb21cfc1f0807a800f00740088007001603da003c01109ba0044034801d01ce001c04885351fe5001e01e801100f207dc00e80e70422019c0038e931e1a3e844c08c170282094a003c01100f200f4108800100d200740738115022e001c067858d018625a4035805302bd004601e801300220c149d18c39004a4694013811d23ba226c0f481292396021c79b801300220c1461c827d0032009c00780232746018401291a5023a226c09491cb010e037406580170df60244314802b016601140254027802600441828c39004a469400c80270d661a9c002802d012200bc0668ad9018e19f4025802a805f0c1461c81970df604b40028025234a09f444d81292396556c94680ed11de05b4483402d8d4e001435986fb0b863414aad82590485009e0098011060a30e401291a52746006401380cd18122b640af80c70482012c0158091014e17ea015d05b20163ca402c8fc6804f004c0088305187200948d28197274609f400c86fb113604a48e5802f0106021c01181030036570c9e08055023e1ae404880ad0166327c022806d004d009600183051872065c0ef93a304fa006400e81af0366046c01286a706222814015924f0226176c0428711239620340af812900120804085808910fe1afc181402b809e0182012c019003e4e8c0828c39000a0b64004810b004a018402594ab19dd009600c819704fa1bec899924f188e00ac02a83668023004c00c801d004a043401680a7019e00442de95d50bed0046000801d021a09f444080eb01d2004401c893501da005449280cd0ad2416a01cc06b1ace012c066402d805a02444a1801d024600547ed402d803a009403e80eb01d200440098019035e00e4016825901d900e60d7880d025200e460482d88073000c08d80090a4e21fc44b82010d7e15aa012c01304fa007434391cb010a009401c81af022500e603e8091007240f2012c6870b62472a009c01d01ee022c343801303064aac0288001019e00ec02d8e931e1a38cc81e80b1004a050404a809710b5016e3438183002601ac0ab815f00a60904025903b03a63fc2028c01d0a6a007404580f71fe63f5404881af0235013e001891700fa241c45986bf05fa448a023c01d011d004600e8010801700740054031837e0262011c0bd00c5002e005810e802303ac8e5400d807a003473b4009922e000e00492ab00b6011c00181308013014402d83e48007000c354804f0171000e03b8023002201dc05a805100621c1c056838d0006002409580df094a54da018cdf318c5002600e80a1025e000c06f8051071a1c1c05684a500ee03941bd8011010202d403a8008800701441c680a1025e01dc008801d0102017c018870f016a000c258867d037225c400482590191002603c80d7024e0444004412f80a21c3c03b812f071a00f40d3857a825f1c3c03b812e801300247bd4131807a12c2097c03d096d036e38880da81ff01742fc400581fe0012096c16f000902ce0598004815b02b4002412b851e001203bc0770009010600e8040824f259445785f30e8d0496053844d0e7e0f82061c04b04e9024e146800480f7049403d80930186366a03dcd9700f642b2092d09f1b2602ec8504121912e4b04044408f82fa023c045411980a603ca073c115023100ee05392a6802b005401d408f802a039a024c015011d00060248000815302a40004065802a0192038c0710001047ea05800081ff03fc000411b802a227a08cc01519c1007e00f8000822f00541894097802a025a08ac0150335044e00a882882230054462410f802a0caa086c01504c5042e00a8a8e820f005445f40fd802a2ba207cc01515bd03de00a933481eb0054b1940f3ac1a0002077d4fb000103b600a95aa81d700545dc40e38f8e000206dca0d000103669d6800081ab50fc00040d3aabe0002063c327000103168d380008183143400040bd8a0a000205cc6ef000102d638b80008167))) (q (q (ReplayFast.packedGroup 3 0x1c03e8009127a009432880d3048a57ec466800d004602fc014889a8007000c33c8000800701f402092ab00060004038801b00f6006400e80f68007000c0008019003a02a43288065003e03dc03880090d7e00640058027020e003c07c80fd014a027c3da400f8016009c02092ab1f420cec6a580bb0e6e5682001c0031286251c00c801d01ee01c449e865100820064955801d08ae007c466889b117a0a7417188b3021202fc0794003928600ac0088071003200740108013002a003c00b80030c921342015c9430002006400e80f700e2006c02080a300560294850402b8146010400e8031003a22e2001c003016d) (ReplayFast.packedGroup 2 0xfc002400d8292241a005c0071279001600284e10099001600e8003000e0134000807d017a24940048475127a001432e80d5120e19241b98dbb100e1f543c6894301fe0d044664005800e000c0268001117a01f40608935017a24940048475127a009c31e85b90016241c23d833905fe0124002889a8017)) (q (ReplayFast.packedGroup 1 0x373c0df807e8003000400180db07e21374002400b8012000c002893501b613741f840098002002c001801101b2002400689248023001426e80d2801f) (ReplayFast.packedGroup 0 0x180090002038c49a40018016001c00780091286000400e8bbf14da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42079 : (runProg 6 (evenMask 217) (s42079,get4 s42079 0) p42079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h94 h99 h104 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s42079 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R Z7623 u104 104),(R u1 Z5 1)⟩,⟨(R Z1098 u18 18),Z5262,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6004 u99 99),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2667,(R (R Z6944 u80 80) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4736 u12 12) u76 76),(R (R Z7753 u28 28) u99 99),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5515,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2115 121),(R (R Z6324 u80 80) u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2894,Z7124,Z2894,Z2894⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4854 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u62 Z1520 62),Z5653,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2273,(R Z6652 u99 99),Z2273,Z2273⟩,⟨(R u62 Z3192 62),(R Z7256 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z751 71),Z4997,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R (R Z5767 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2438,(R Z6839 u28 28),Z2438,Z2438⟩,⟨Z3452,(R Z7440 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R (R Z7671 u99 99) u116 116),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,Z6068,Z1955,Z1955⟩,⟨Z2683,Z6991,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4772 u12 12) u76 76),(R Z7774 u116 116),(R u7 Z342 7)⟩,⟨Z1369,Z5545,Z1369,Z1369⟩,⟨Z2164,(R Z6444 u116 116),Z2164,Z2164⟩,⟨(R u57 Z2945 57),Z7160,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z635,(R (R Z4873 u12 12) u76 76),Z635,Z635⟩,⟨Z1591,(R (R Z5686 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2310,Z6720,Z2310,Z2310⟩,⟨(R Z3315 u127 127),(R Z7281 u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z5800,Z1763,Z1763⟩,⟨(R Z2477 u64 64),Z6859,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,(R (R Z7459 u80 80) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3801,(R Z7710 u116 116),(R u20 Z157 20)⟩,⟨(R u71 Z1174 71),Z5431,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z6168,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u53 Z2781 53) 62),(R (R Z7029 u104 104) u116 116),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4815 u12 12) u76 76),Z7807,(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5576 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2200,Z6504,Z2200,Z2200⟩,⟨Z3018,(R Z7189 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z663,(R (R Z4896 u12 12) u76 76),Z663,Z663⟩,⟨Z1639,Z5712,Z1639,Z1639⟩,⟨(R u62 Z2356 62),(R Z6777 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,(R (R Z7305 u80 80) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z943 u3 3),Z5044,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1825,Z5845,Z1825,Z1825⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7483 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z287,Z3860,(R Z7733 u28 28),Z287⟩,⟨Z1217,(R (R Z5480 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2042,Z6248,Z2042,Z2042⟩,⟨(R u53 Z2828 53),(R Z7073 u80 80),(R u53 Z2828 53),(R u53 Z2828 53)⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R Z7831 u99 99),(R u90 Z483 90)⟩,⟨(R Z1469 u61 61),Z5615,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,(R Z6576 u99 99),Z2242,Z2242⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7238 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z705,Z4968,Z705,Z705⟩,⟨(R u65 Z1695 65),Z5736,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),(R Z6811 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,(R Z7393 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5234 u63 63) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5894 u80 80),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2620,Z6911,Z2620,Z2620⟩,⟨Z3651,(R Z7589 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R Z7628 u116 116),(R u1 Z16 1)⟩,⟨(R u82 Z1103 82),(R (R Z5267 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1925,Z6020,Z1925,Z1925⟩,⟨Z2671,(R Z6969 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4740 u12 12) u76 76),(R Z7758 u28 28),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R (R Z5520 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2902 u64 64),Z7137,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4859 u12 12) u76 76),Z609,Z609⟩,⟨Z1555,(R (R Z5662 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2280,Z6672,Z2280,Z2280⟩,⟨(R u126 Z3197 126),Z7261,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z780 u12 12),Z5002,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1751,Z5772,Z1751,Z1751⟩,⟨(R Z2450 u127 127),(R (R Z6843 u28 28) u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3472,(R (R Z7445 u28 28) u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7688 u28 28),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1960,Z6092,Z1960,Z1960⟩,⟨(R u53 Z2723 53),(R Z7000 u28 28),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4776 u12 12) u76 76),(R Z7787 u104 104),(R u71 Z363 71)⟩,⟨Z1375,(R (R Z5550 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2175,(R Z6456 u28 28),Z2175,Z2175⟩,⟨(R u121 Z2956 121),Z7167,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4881 u12 12) u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1603 u127 127),Z5695,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2325,(R Z6733 u80 80),Z2325,Z2325⟩,⟨Z3320,(R Z7290 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u82 Z897 82),Z5023,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1787 u3 3),Z5814,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2501 u104 104),(R (R Z6867 u99 99) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3550,(R (R Z7466 u80 80) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3823,(R Z7715 u99 99),(R (R Z189 u67 67) u76 76)⟩,⟨(R u20 Z1187 20),(R (R Z5453 u63 63) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1993 7),Z6188,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),(R Z7034 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4820 u12 12) u76 76),(R Z7817 u116 116),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R (R Z5586 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2210,Z6524,Z2210,Z2210⟩,⟨(R u57 Z3032 57),(R (R Z7195 u80 80) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z667,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),Z667,Z667⟩,⟨(R Z1654 u94 94),Z5717,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2364 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5054,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1829,(R (R Z5852 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,⟨Z3618,(R Z7487 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z291,Z3864,(R Z7738 u28 28),Z291⟩,⟨Z1228,Z5489,Z1228,Z1228⟩,⟨Z2052,Z6264,Z2052,Z2052⟩,⟨Z2857,(R Z7078 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4841 u12 12) u76 76),(R (R Z7835 u104 104) u116 116),(R Z488 u76 76)⟩,⟨Z1485,Z5625,Z1485,Z1485⟩,⟨Z2247,Z6592,Z2247,Z2247⟩,⟨Z3104,Z7242,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4978 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5742 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2402,(R Z6816 u116 116),Z2402,Z2402⟩,⟨Z3422,(R Z7414 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z1051,Z5245,Z1051,Z1051⟩,⟨Z1871,Z5930,Z1871,Z1871⟩,⟨Z2630,Z6921,Z2630,Z2630⟩,⟨Z3670,(R Z7593 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,Z7637,(R u65 Z22 65)⟩,⟨(R u82 Z1114 82),Z5271,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1935,Z6032,Z1935,Z1935⟩,⟨(R u20 Z2675 20),(R Z6982 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z334,(R (R Z4744 u12 12) u76 76),(R (R Z7762 u28 28) u104 104),Z334⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5532,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2131,(R Z6409 u28 28),Z2131,Z2131⟩,⟨(R (R Z2925 u104 104) u116 116),Z7141,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4863 u12 12) u76 76),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1578 u63 63),Z5670,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2290 u76 76),(R Z6696 u116 116),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3207 126),Z7266,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z811,Z5009,Z811,Z811⟩,⟨Z1755,(R (R Z5778 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2454,(R Z6847 u28 28),Z2454,Z2454⟩,⟨Z3505,(R (R Z7449 u28 28) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R (R Z7695 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z5419,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1972 u104 104),(R Z6112 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2738 53),Z7005,(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4782 u12 12) u76 76),Z7791,(R u1 Z389 1)⟩,⟨Z1379,Z5561,Z1379,Z1379⟩,⟨(R Z2185 u122 122),Z6472,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2960 121),(R Z7173 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4886 u12 12) u76 76),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1608,Z5700,Z1608,Z1608⟩,⟨Z2342,(R Z6741 u99 99),Z2342,Z2342⟩,⟨Z3328,(R (R Z7297 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u82 Z909 82),Z5030,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1791 u3 3),Z5825,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6878,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3591,(R (R (R Z7472 u80 80) u99 99) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3829,(R Z7721 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1195 20),(R (R Z5463 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2018 71),(R Z6208 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2812 126),(R Z7048 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4827 u12 12) u76 76),(R (R Z7821 u99 99) u116 116),(R (R Z461 u12 12) u26 26)⟩,⟨Z1447,Z5602,Z1447,Z1447⟩,⟨Z2221,(R (R Z6544 u28 28) u99 99),Z2221,Z2221⟩,⟨(R u121 Z3047 121),(R Z7199 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z685,Z4929,Z685,Z685⟩,⟨Z1659,(R (R Z5724 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2377 126),(R Z6787 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,(R (R Z7360 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u20 Z976 20),Z5219,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1834,Z5860,Z1834,Z1834⟩,⟨(R Z2585 u18 18),Z6897,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3633,(R Z7576 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3874,(R (R Z7743 u28 28) u104 104),(R Z295 u69 69)⟩,⟨(R Z1233 u84 84),Z5496,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2056,Z6284,Z2056,Z2056⟩,⟨(R Z2874 u117 117),(R Z7105 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4846 u12 12) u76 76),(R Z7843 u104 104),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1496 u94 94),Z5640,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2254,(R Z6612 u104 104),Z2254,Z2254⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7246 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z722 7),Z4985,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1727,(R (R Z5752 u63 63) u127 127),Z1727,Z1727⟩,⟨Z2423,Z6828,Z2423,Z2423⟩,⟨Z3428,(R Z7425 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z5250,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u53 Z1885 53),Z5968,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2652,Z6928,Z2652,Z2652⟩,⟨Z3675,Z7602,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R (R Z7650 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),Z5285,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1940,Z6052,Z1940,Z1940⟩,⟨(R u20 Z2679 20),Z6986,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4749 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),(R u7 Z338 7)⟩,⟨Z1352,Z5537,Z1352,Z1352⟩,⟨Z2157,(R Z6424 u99 99),Z2157,Z2157⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7153 u99 99) u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z628,(R (R Z4868 u12 12) u76 76),Z628,Z628⟩,⟨Z1582,(R (R Z5679 u63 63) u127 127),Z1582,Z1582⟩,⟨(R Z2294 u76 76),Z6713,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3303 126),(R Z7275 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5013,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1759,(R (R Z5788 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2463,Z6853,Z2463,Z2463⟩,⟨Z3519,(R Z7455 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3780,Z7701,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1167 71),Z5424,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1976 u104 104),Z6136,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2772,(R (R Z7017 u99 99) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4807 u12 12) u76 76),Z7795,(R u1 Z398 1)⟩,⟨Z1387,Z5569,Z1387,Z1387⟩,⟨Z2189,Z6492,Z2189,Z2189⟩,⟨(R (R u121 Z2964 121) u122 122),Z7179,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z655,(R (R Z4891 u12 12) u76 76),Z655,Z655⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5707 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2347,(R Z6754 u28 28),Z2347,Z2347⟩,⟨Z3341,(R Z7301 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z919 20),Z5036,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1821,(R (R Z5836 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6884,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3603,(R (R Z7477 u80 80) u116 116),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3840,(R Z7728 u116 116),(R Z269 u5 5)⟩,⟨(R u20 Z1201 20),Z5470,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2033,(R Z6228 u116 116),Z2033,Z2033⟩,⟨(R u126 Z2818 126),Z7059,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4831 u12 12) u76 76),(R (R Z7826 u99 99) u104 104),(R (R Z466 u12 12) u26 26)⟩,⟨Z1458,Z5608,Z1458,Z1458⟩,⟨(R Z2237 u99 99),(R Z6560 u28 28),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z3060 121),(R Z7225 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4936 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),(R (R Z5731 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2386 126),Z6806,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R (R Z7381 u99 99) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5229,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1838,(R (R Z5867 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u82 Z2605 82),Z6906,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3644,Z7585,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3878,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u7 Z304 7)⟩,⟨(R u57 Z1250 57),(R (R Z5507 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2093 57),(R Z6304 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2878,Z7120,Z2878,Z2878⟩⟩,⟨⟨Z538,(R (R Z4850 u12 12) u76 76),(R Z7849 u116 116),Z538⟩,⟨(R u62 Z1509 62),(R (R Z5646 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2267 u12 12),(R Z6632 u99 99),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7252 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4990 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R (R Z5760 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2429,(R Z6832 u99 99),Z2429,Z2429⟩,⟨Z3445,(R Z7436 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z1078,(R (R Z5257 u63 63) u127 127),Z1078,Z1078⟩,⟨Z1899,Z5988,Z1899,Z1899⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6939 u80 80) u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3691,(R Z7612 u99 99),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R (R Z7625 u104 104) u116 116),(R u1 Z6 1)⟩,⟨Z1100,Z5263,Z1100,Z1100⟩,⟨(R (R Z1922 u69 69) u117 117),Z6008,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2668,Z6960,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4737 u12 12) u76 76),(R (R Z7754 u28 28) u104 104),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z5516,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),(R Z6328 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2897,(R Z7126 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4856 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1521 u26 26),Z5657,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2274,(R Z6656 u104 104),Z2274,Z2274⟩,⟨(R u62 Z3193 62),(R Z7258 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z754 u80 80),Z4999,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1746,Z5768,Z1746,Z1746⟩,⟨Z2440,(R Z6840 u28 28),Z2440,Z2440⟩,⟨Z3469,(R Z7441 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R (R Z7680 u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z5300,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1956,(R Z6076 u99 99),Z1956,Z1956⟩,⟨(R u20 Z2684 20),(R (R Z6996 u28 28) u104 104),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4773 u12 12) u76 76),(R (R Z7777 u99 99) u104 104),(R u7 Z343 7)⟩,⟨Z1372,Z5546,Z1372,Z1372⟩,⟨Z2166,Z6448,Z2166,Z2166⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7163 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z637,(R (R Z4874 u12 12) u76 76),Z637,Z637⟩,⟨Z1600,Z5691,Z1600,Z1600⟩,⟨(R Z2316 u61 61),Z6722,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3317,(R (R Z7285 u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5020 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R (R Z5801 u63 63) u127 127),Z1764,Z1764⟩,⟨(R Z2480 u64 64),(R Z6861 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3530,(R (R Z7461 u80 80) u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3803,(R Z7712 u99 99),(R u20 Z160 20)⟩,⟨(R u71 Z1175 71),(R (R Z5442 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z6172,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),(R Z7030 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4816 u12 12) u76 76),(R Z7808 u104 104),(R u65 Z424 65)⟩,⟨Z1392,(R (R Z5580 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2204,(R Z6508 u99 99),Z2204,Z2204⟩,⟨(R u57 Z3020 57),(R Z7191 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z664,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),Z664,Z664⟩,⟨Z1641,Z5714,Z1641,Z1641⟩,⟨(R u62 Z2358 62),(R Z6780 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,(R Z7306 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z958,(R (R Z5046 u63 63) u127 127),Z958,Z958⟩,⟨Z1826,(R (R Z5846 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u121 Z2547 121),Z6890,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R (R Z7484 u80 80) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z288,Z3861,(R (R Z7734 u28 28) u99 99),Z288⟩,⟨Z1222,Z5483,Z1222,Z1222⟩,⟨Z2044,Z6252,Z2044,Z2044⟩,⟨Z2832,(R (R Z7075 u80 80) u99 99),Z2832,Z2832⟩⟩,⟨⟨Z484,(R (R Z4838 u12 12) u76 76),(R (R Z7832 u99 99) u116 116),Z484⟩,⟨(R Z1470 u61 61),(R (R Z5616 u63 63) u127 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2243,Z6580,Z2243,Z2243⟩,⟨(R (R Z3094 u28 28) u64 64),Z7239,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4971,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z5737 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),(R Z6813 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,(R Z7411 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u53 Z1032 53),Z5241,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5906,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2623,(R Z6912 u104 104),Z2623,Z2623⟩,⟨Z3661,(R (R Z7590 u28 28) u99 99),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R Z7630 u116 116),(R u1 Z17 1)⟩,⟨Z1105,Z5268,Z1105,Z1105⟩,⟨Z1926,(R Z6024 u116 116),Z1926,Z1926⟩,⟨Z2672,Z6970,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4741 u12 12) u76 76),(R (R Z7759 u28 28) u104 104),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z5522,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R Z6348 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2904 u64 64),(R Z7138 u99 99),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4860 u12 12) u76 76),Z615,Z615⟩,⟨Z1564,Z5663,Z1564,Z1564⟩,⟨Z2282,(R Z6680 u104 104),Z2282,Z2282⟩,⟨(R u126 Z3198 126),Z7262,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z782,Z5004,Z782,Z782⟩,⟨Z1752,(R (R Z5773 u63 63) u127 127),Z1752,Z1752⟩,⟨(R Z2451 u127 127),(R Z6844 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3475,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7689 u28 28),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5310,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1968,Z6100,Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z7001,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4777 u12 12) u76 76),(R Z7788 u104 104),(R u71 Z366 71)⟩,⟨Z1376,Z5552,Z1376,Z1376⟩,⟨Z2177,Z6460,Z2177,Z2177⟩,⟨(R u121 Z2957 121),(R Z7168 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1604 u127 127),Z5696,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2332,Z6735,Z2332,Z2332⟩,⟨Z3321,(R Z7292 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5026,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1788 u3 3),(R (R Z5815 u63 63) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6872 u116 116),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3572,(R (R Z7468 u80 80) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3824,(R (R Z7716 u99 99) u116 116),(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z1189 20),Z5454,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u7 Z1995 7),Z6192,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),(R Z7036 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4823 u12 12) u76 76),(R (R Z7818 u99 99) u104 104),(R u65 Z431 65)⟩,⟨Z1427,(R (R Z5597 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2212,(R Z6528 u116 116),Z2212,Z2212⟩,⟨(R u57 Z3033 57),(R Z7196 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z669,Z4923,Z669,Z669⟩,⟨(R (R Z1655 u80 80) u94 94),Z5718,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 Z2365 62),(R Z6784 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3375,Z7344,Z3375,Z3375⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5055 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1830,Z5854,Z1830,Z1830⟩,⟨Z2581,(R Z6894 u99 99),Z2581,Z2581⟩,⟨Z3619,(R (R Z7488 u80 80) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z292,Z3866,(R (R Z7739 u28 28) u116 116),Z292⟩,⟨(R Z1229 u84 84),Z5491,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2053,(R Z6268 u99 99),Z2053,Z2053⟩,⟨Z2858,(R (R Z7080 u80 80) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z493,(R (R Z4842 u12 12) u76 76),Z7837,Z493⟩,⟨Z1487,(R (R Z5631 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2248,(R Z6596 u116 116),Z2248,Z2248⟩,⟨Z3107,(R Z7243 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z716 7),Z4981,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R (R Z5746 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2403,Z6817,Z2403,Z2403⟩,⟨Z3424,(R Z7417 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z1054,(R (R Z5246 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1876,Z5956,Z1876,Z1876⟩,⟨Z2632,Z6923,Z2632,Z2632⟩,⟨Z3671,(R Z7594 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7641 u116 116),(R u65 Z23 65)⟩,⟨(R u82 Z1115 82),(R (R Z5276 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1936,Z6036,Z1936,Z1936⟩,⟨(R u20 Z2676 20),Z6983,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4745 u12 12) u76 76),(R Z7763 u28 28),(R u7 Z335 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5534,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2136,(R Z6412 u28 28),Z2136,Z2136⟩,⟨(R Z2926 u116 116),(R Z7143 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z4865 u12 12) u76 76),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R Z1579 u63 63),(R (R Z5671 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2291 u76 76),(R Z6704 u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7267 u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R (R Z5782 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2456,Z6848,Z2456,Z2456⟩,⟨Z3509,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R Z7696 u28 28),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),Z5420,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1973 u104 104),Z6120,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7007 u116 116),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),(R Z7792 u116 116),(R u1 Z392 1)⟩,⟨Z1381,(R (R Z5565 u63 63) u127 127),Z1381,Z1381⟩,⟨(R Z2186 u122 122),(R Z6476 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2961 121),Z7175,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,(R (R Z4887 u12 12) u76 76),Z652,Z652⟩,⟨Z1609,(R (R Z5701 u63 63) u127 127),Z1609,Z1609⟩,⟨Z2344,(R Z6743 u104 104),Z2344,Z2344⟩,⟨Z3333,(R Z7298 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5033,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1818,(R (R Z5827 u63 63) u127 127),Z1818,Z1818⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6879 u116 116),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3594,(R (R Z7473 u80 80) u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R Z7723 u104 104),Z247⟩,⟨Z1197,Z5466,Z1197,Z1197⟩,⟨(R u71 Z2019 71),Z6212,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2813 126),(R Z7051 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4828 u12 12) u76 76),(R Z7822 u99 99),(R Z462 u12 12)⟩,⟨Z1449,Z5603,Z1449,Z1449⟩,⟨Z2222,(R Z6548 u28 28),Z2222,Z2222⟩,⟨(R u121 Z3048 121),(R (R Z7200 u80 80) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z687,Z4931,Z687,Z687⟩,⟨(R u1 Z1663 1),Z5725,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),(R (R Z6788 u80 80) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z7366,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z5221 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1835,(R (R Z5861 u63 63) u127 127),Z1835,Z1835⟩,⟨(R Z2586 u18 18),Z6898,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3875,(R Z7745 u28 28),(R Z296 u69 69)⟩,⟨(R Z1234 u84 84),(R (R Z5498 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2083,(R Z6288 u116 116),Z2083,Z2083⟩,⟨(R (R Z2875 u117 117) u127 127),Z7107,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4847 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1497 u94 94),Z5641,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2256,Z6616,Z2256,Z2256⟩,⟨(R Z3120 u122 122),Z7247,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),Z4986,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5754,Z1729,Z1729⟩,⟨(R Z2425 u63 63),(R Z6829 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3430,(R (R Z7429 u80 80) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5251,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u53 Z1888 53),(R Z5972 u80 80),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2657,(R Z6935 u80 80),Z2657,Z2657⟩,⟨Z3677,(R Z7603 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3738,Z7654,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1129,Z5286,Z1129,Z1129⟩,⟨Z1945,Z6056,Z1945,Z1945⟩,⟨Z2680,(R Z6987 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),(R Z7767 u28 28),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5541 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2159,Z6428,Z2159,Z2159⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7156 u99 99) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z629,(R (R Z4869 u12 12) u76 76),Z629,Z629⟩,⟨Z1584,Z5680,Z1584,Z1584⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨(R u126 Z3304 126),(R (R Z7276 u99 99) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5014,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1760,Z5793,Z1760,Z1760⟩,⟨Z2469,(R Z6854 u116 116),Z2469,Z2469⟩,⟨Z3522,(R (R Z7456 u80 80) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,Z7702,(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z5426,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z6144 u99 99),Z1977,Z1977⟩,⟨(R u62 (R u53 Z2774 53) 62),(R (R Z7020 u99 99) u116 116),(R u62 (R u53 Z2774 53) 62),(R u62 (R u53 Z2774 53) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4810 u12 12) u76 76),(R (R Z7798 u99 99) u104 104),(R u65 Z415 65)⟩,⟨Z1388,Z5570,Z1388,Z1388⟩,⟨Z2194,(R Z6496 u28 28),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7183 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z657,(R (R Z4892 u12 12) u76 76),Z657,Z657⟩,⟨(R (R Z1629 u28 28) u64 64),Z5709,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2348,(R Z6762 u116 116),Z2348,Z2348⟩,⟨Z3351,(R (R Z7302 u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u20 Z922 20),Z5039,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1822,(R (R Z5837 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6885,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3609,(R (R Z7479 u80 80) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3854,(R Z7730 u116 116),(R Z270 u5 5)⟩,⟨Z1206,(R (R Z5472 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2035,Z6232,Z2035,Z2035⟩,⟨(R Z2821 u117 117),(R Z7061 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4832 u12 12) u76 76),(R Z7827 u99 99),(R u90 Z472 90)⟩,⟨Z1459,Z5609,Z1459,Z1459⟩,⟨(R Z2239 u99 99),(R (R Z6564 u28 28) u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3069 u127 127),Z7229,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4955,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1675 1),Z5732,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2388 126),(R Z6808 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,(R Z7388 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z5230,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨Z1859,(R (R Z5868 u63 63) u127 127),Z1859,Z1859⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6907 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3645,(R Z7586 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3879,(R (R Z7750 u28 28) u99 99),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5508 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2095 57),(R Z6308 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2884,(R Z7121 u99 99),Z2884,Z2884⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4851 u12 12) u76 76),(R Z7851 u116 116),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 Z1510 62),Z5650,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2269,(R (R Z6636 u99 99) u104 104),Z2269,Z2269⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7253 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4991,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,Z5761,Z1740,Z1740⟩,⟨Z2431,Z6835,Z2431,Z2431⟩,⟨Z3446,(R (R Z7437 u80 80) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z1079,Z5258,Z1079,Z1079⟩,⟨(R Z1918 u117 117),(R Z5992 u28 28),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6940 u80 80),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3692,(R (R Z7616 u99 99) u116 116),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R Z7626 u104 104),(R u1 Z7 1)⟩,⟨(R Z1101 u18 18),Z5265,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6012 u104 104),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2669,(R Z6961 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4738 u12 12) u76 76),(R Z7755 u28 28),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z5518,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R (R Z6332 u80 80) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2899 u64 64),Z7127,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4857 u12 12) u76 76),Z599,Z599⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,⟨Z2276,Z6664,Z2276,Z2276⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7259,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z774,Z5000,Z774,Z774⟩,⟨Z1749,Z5769,Z1749,Z1749⟩,⟨(R Z2448 u127 127),(R (R Z6841 u28 28) u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3470,(R (R Z7442 u80 80) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7683 u116 116),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R u20 Z2685 20),(R Z6997 u28 28),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4774 u12 12) u76 76),(R (R Z7780 u99 99) u116 116),(R u7 Z344 7)⟩,⟨Z1373,Z5548,Z1373,Z1373⟩,⟨Z2171,Z6449,Z2171,Z2171⟩,⟨(R u121 Z2954 121),(R (R Z7165 u104 104) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z638,(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),Z638,Z638⟩,⟨(R Z1601 u127 127),(R (R Z5692 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2318 u61 61),(R Z6729 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3318,(R Z7286 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z856 65),Z5021,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z5804,Z1770,Z1770⟩,⟨Z2481,(R (R Z6864 u99 99) u104 104),Z2481,Z2481⟩,⟨Z3531,(R Z7462 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3805,(R (R Z7713 u99 99) u104 104),(R (R Z163 u3 3) u12 12)⟩,⟨Z1182,Z5443,Z1182,Z1182⟩,⟨(R u7 Z1990 7),(R Z6176 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),Z7031,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4818 u12 12) u76 76),(R (R Z7810 u104 104) u116 116),(R u65 Z427 65)⟩,⟨Z1393,Z5584,Z1393,Z1393⟩,⟨Z2206,Z6512,Z2206,Z2206⟩,⟨(R u57 Z3021 57),(R (R Z7192 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z665,(R (R Z4901 u12 12) u76 76),Z665,Z665⟩,⟨Z1650,Z5715,Z1650,Z1650⟩,⟨(R u62 Z2360 62),(R Z6781 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,(R Z7322 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z961,Z5049,Z961,Z961⟩,⟨Z1827,Z5850,Z1827,Z1827⟩,⟨(R u121 Z2548 121),(R Z6891 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7485 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z289,Z3862,(R (R Z7736 u28 28) u104 104),Z289⟩,⟨Z1223,Z5485,Z1223,Z1223⟩,⟨Z2046,(R Z6256 u28 28),Z2046,Z2046⟩,⟨(R u53 Z2837 53),(R Z7076 u80 80),(R u53 Z2837 53),(R u53 Z2837 53)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4839 u12 12) u76 76),(R Z7833 u104 104),(R u90 Z485 90)⟩,⟨(R Z1472 u61 61),Z5618,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2244,(R Z6584 u104 104),Z2244,Z2244⟩,⟨(R (R Z3097 u28 28) u64 64),Z7240,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4973,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5740,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2396,Z6814,Z2396,Z2396⟩,⟨Z3417,(R Z7412 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u53 Z1038 53),Z5242,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5910,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2625,Z6913,Z2625,Z2625⟩,⟨Z3663,(R Z7591 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3722,(R Z7632 u116 116),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u82 Z1108 82),Z5269,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1928,Z6028,Z1928,Z1928⟩,⟨(R u20 Z2673 20),Z6971,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4742 u12 12) u76 76),(R (R Z7760 u28 28) u104 104),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5527,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u121 Z2126 121),Z6404,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,Z7139,Z2908,Z2908⟩⟩,⟨⟨Z618,(R (R Z4861 u12 12) u76 76),Z618,Z618⟩,⟨Z1574,Z5665,Z1574,Z1574⟩,⟨Z2285,(R (R Z6684 u104 104) u116 116),Z2285,Z2285⟩,⟨(R u126 Z3201 126),(R Z7263 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z783 u12 12),Z5005,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1753,Z5776,Z1753,Z1753⟩,⟨(R Z2452 u127 127),(R Z6845 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3501,(R (R Z7447 u28 28) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R (R Z7692 u28 28) u104 104),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,Z6104,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z7003,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4778 u12 12) u76 76),(R (R Z7789 u104 104) u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨Z1377,(R (R Z5558 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2180,Z6464,Z2180,Z2180⟩,⟨(R u121 Z2958 121),(R Z7170 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4883 u12 12) u76 76),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1605 u127 127),(R (R Z5697 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2334,Z6737,Z2334,Z2334⟩,⟨Z3322,(R Z7294 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5028 u63 63) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1789 u3 3),Z5820,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2503 u80 80),(R Z6874 u104 104),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3574,(R (R (R Z7469 u80 80) u99 99) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3827,(R Z7717 u99 99),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1191,Z5457,Z1191,Z1191⟩,⟨(R u7 Z1996 7),(R Z6196 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z7042,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z436,(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R Z7819 u99 99),Z436⟩,⟨(R u90 Z1433 90),Z5599,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2216,Z6532,Z2216,Z2216⟩,⟨(R u57 Z3034 57),(R (R Z7197 u80 80) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z677,Z4924,Z677,Z677⟩,⟨(R (R Z1656 u80 80) u94 94),Z5719,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2367 62),(R Z6785 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,Z7349,Z3376,Z3376⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5056 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1831,Z5855,Z1831,Z1831⟩,⟨(R Z2582 u18 18),Z6895,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3620,(R Z7568 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z293,Z3868,(R Z7740 u28 28),Z293⟩,⟨(R Z1230 u84 84),(R (R Z5493 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2054,Z6272,Z2054,Z2054⟩,⟨(R (R Z2872 u117 117) u127 127),Z7096,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4843 u12 12) u76 76),(R Z7838 u116 116),(R (R Z514 u3 3) u12 12)⟩,⟨Z1490,Z5633,Z1490,Z1490⟩,⟨Z2250,Z6600,Z2250,Z2250⟩,⟨Z3116,Z7244,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z719 7),Z4983,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z5750,Z1724,Z1724⟩,⟨Z2405,Z6818,Z2405,Z2405⟩,⟨Z3425,(R (R Z7421 u80 80) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z1070 u69 69),Z5248,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u53 Z1877 53),Z5960,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2633,(R Z6925 u99 99),Z2633,Z2633⟩,⟨Z3672,(R (R Z7595 u28 28) u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,Z7642,(R u65 Z31 65)⟩,⟨Z1118,Z5278,Z1118,Z1118⟩,⟨Z1937,Z6040,Z1937,Z1937⟩,⟨Z2677,Z6984,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4746 u12 12) u76 76),(R (R Z7764 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5535,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2149,Z6416,Z2149,Z2149⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7147 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4866 u12 12) u76 76),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1580,Z5673,Z1580,Z1580⟩,⟨(R Z2292 u76 76),Z6708,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3301 126),(R Z7270 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5011 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1757,Z5786,Z1757,Z1757⟩,⟨Z2459,(R Z6849 u99 99),Z2459,Z2459⟩,⟨Z3512,(R Z7453 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3776,(R Z7698 u99 99),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u71 Z1163 71),Z5421,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1974 u104 104),Z6124,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u53 Z2741 53) u61 61),Z7008,(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4800 u12 12) u76 76),Z7793,(R u1 Z395 1)⟩,⟨Z1384,Z5566,Z1384,Z1384⟩,⟨(R Z2187 u122 122),Z6484,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2962 121),Z7177,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),Z653,Z653⟩,⟨Z1614,Z5705,Z1614,Z1614⟩,⟨Z2345,(R Z6746 u116 116),Z2345,Z2345⟩,⟨Z3335,(R Z7299 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5034,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1819,Z5829,Z1819,Z1819⟩,⟨Z2507,(R Z6881 u116 116),Z2507,Z2507⟩,⟨Z3595,(R (R Z7474 u80 80) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z267,Z3833,(R (R Z7725 u104 104) u116 116),Z267⟩,⟨(R u20 Z1199 20),Z5467,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2023 71),(R Z6216 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2815 126),(R Z7053 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z463 u12 12) u26 26),(R (R Z4829 u12 12) u76 76),(R (R Z7823 u99 99) u104 104),(R (R Z463 u12 12) u26 26)⟩,⟨Z1450,Z5606,Z1450,Z1450⟩,⟨Z2225,(R (R Z6552 u28 28) u104 104),Z2225,Z2225⟩,⟨(R u121 Z3058 121),(R Z7201 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z696,Z4934,Z696,Z696⟩,⟨(R u1 Z1666 1),Z5726,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2382 126),(R (R Z6791 u80 80) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z7367,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z980 20),Z5222,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1836,(R (R Z5862 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u82 Z2593 82),(R Z6899 u116 116),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3641,Z7579,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3876,(R (R Z7746 u28 28) u116 116),(R Z297 u69 69)⟩,⟨Z1235,Z5500,Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6292,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2876 u127 127),(R Z7116 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127),(R (R Z7846 u104 104) u116 116),(R Z519 u3 3)⟩,⟨(R Z1498 u94 94),(R (R Z5642 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2259,Z6620,Z2259,Z2259⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7250 u28 28) u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z725 7),Z4988,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z5758,Z1734,Z1734⟩,⟨(R Z2427 u63 63),Z6830,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3441,(R (R Z7434 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z5253,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1893 u5 5),Z5980,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z6936 u28 28) u80 80),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3689,Z7608,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z7656,Z35⟩,⟨(R u7 Z1132 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨(R u20 Z2681 20),Z6988,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4770 u12 12) u76 76),(R (R Z7768 u28 28) u116 116),(R u7 Z340 7)⟩,⟨Z1359,Z5543,Z1359,Z1359⟩,⟨Z2160,(R Z6432 u104 104),Z2160,Z2160⟩,⟨(R u57 Z2939 57),(R Z7157 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z631,(R (R Z4870 u12 12) u76 76),Z631,Z631⟩,⟨Z1585,Z5684,Z1585,Z1585⟩,⟨Z2299,(R Z6716 u80 80),Z2299,Z2299⟩,⟨(R u126 Z3305 126),(R Z7278 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R (R Z5795 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2472,(R Z6856 u99 99),Z2472,Z2472⟩,⟨Z3524,(R Z7457 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3783,(R Z7703 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1171 71),Z5428,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z6148,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u53 Z2777 53) 62),(R Z7021 u99 99),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R Z7799 u99 99),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5571 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2196,Z6497,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7184,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z658,(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127),Z658,Z658⟩,⟨(R (R Z1632 u28 28) u64 64),Z5710,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),(R Z6764 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,(R Z7303 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z924 20),Z5040,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1823,Z5840,Z1823,Z1823⟩,⟨(R u121 Z2535 121),(R Z6886 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3858,Z7731,(R Z271 u5 5)⟩,⟨Z1210,Z5473,Z1210,Z1210⟩,⟨Z2038,(R Z6236 u80 80),Z2038,Z2038⟩,⟨Z2825,(R Z7063 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z473,(R (R Z4835 u12 12) u76 76),(R (R Z7828 u99 99) u116 116),Z473⟩,⟨Z1461,Z5610,Z1461,Z1461⟩,⟨(R Z2240 u99 99),(R Z6568 u28 28),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3071,Z7232,Z3071,Z3071⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4965 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),Z5733,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),Z6809,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,(R (R Z7390 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5232,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R Z5872 u63 63) u127 127),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2613,Z6908,Z2613,Z2613⟩,⟨Z3647,Z7587,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3881,(R (R Z7751 u28 28) u99 99),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5509,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2099 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2885,Z7122,Z2885,Z2885⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4852 u12 12) u76 76),(R Z7852 u116 116),(R (R Z541 u67 67) u76 76)⟩,⟨(R u62 Z1515 62),(R (R Z5651 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2270,(R Z6644 u99 99),Z2270,Z2270⟩,⟨(R u62 Z3189 62),(R Z7254 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4992,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,Z5762,Z1741,Z1741⟩,⟨Z2432,Z6836,Z2432,Z2432⟩,⟨Z3447,(R Z7438 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z1084,Z5260,Z1084,Z1084⟩,⟨(R Z1919 u69 69),Z5996,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6941 u80 80) u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3694,(R Z7621 u116 116),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,Z7627,(R u1 Z15 1)⟩,⟨(R Z1102 u18 18),Z5266,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨(R u20 Z2670 20),Z6962,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4739 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),Z5519,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),(R Z6340 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2900 u64 64),(R (R Z7132 u28 28) u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z606,(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),Z606,Z606⟩,⟨Z1554,Z5661,Z1554,Z1554⟩,⟨Z2279,(R Z6668 u116 116),Z2279,Z2279⟩,⟨(R u126 Z3195 126),(R Z7260 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5001 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1750,Z5771,Z1750,Z1750⟩,⟨Z2449,(R Z6842 u28 28),Z2449,Z2449⟩,⟨Z3471,(R Z7443 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R Z7687 u116 116),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),Z5304,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1959,(R Z6084 u104 104),Z1959,Z1959⟩,⟨(R u20 Z2686 20),(R (R Z6999 u28 28) u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4775 u12 12) u76 76),(R Z7782 u104 104),(R u71 Z361 71)⟩,⟨Z1374,Z5549,Z1374,Z1374⟩,⟨Z2173,Z6452,Z2173,Z2173⟩,⟨(R u121 Z2955 121),(R Z7166 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,(R (R Z4876 u12 12) u76 76),Z644,Z644⟩,⟨(R Z1602 u127 127),Z5693,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2320 u61 61),Z6732,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3319,Z7287,Z3319,Z3319⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5022,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1773,(R (R Z5810 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2486,(R Z6865 u99 99),Z2486,Z2486⟩,⟨Z3534,(R (R Z7463 u80 80) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3806,(R Z7714 u99 99),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z1183 20),Z5452,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1992 7),Z6184,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),(R Z7032 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4819 u12 12) u76 76),(R Z7813 u116 116),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),(R (R Z5585 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2207,(R Z6516 u104 104),Z2207,Z2207⟩,⟨(R u57 Z3022 57),(R Z7193 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z666,(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),Z666,Z666⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5716 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2362 62),(R Z6782 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,(R Z7330 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5050 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1828,(R (R Z5851 u63 63) u127 127),Z1828,Z1828⟩,⟨(R Z2556 u117 117),Z6892,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,(R (R Z7486 u80 80) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z290,Z3863,(R Z7737 u28 28),Z290⟩,⟨Z1224,(R (R Z5487 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2047,Z6260,Z2047,Z2047⟩,⟨(R Z2850 u63 63),(R (R Z7077 u80 80) u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4840 u12 12) u76 76),(R Z7834 u104 104),(R u90 Z486 90)⟩,⟨Z1484,(R (R Z5624 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2245,Z6588,Z2245,Z2245⟩,⟨Z3103,(R Z7241 u99 99),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z713 7),Z4977,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1706 u99 99),Z5741,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2401,Z6815,Z2401,Z2401⟩,⟨Z3420,(R (R Z7413 u28 28) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R Z1044 u5 5),Z5244,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5918,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2629,(R Z6915 u116 116),Z2629,Z2629⟩,⟨Z3665,(R (R Z7592 u28 28) u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R Z7633 u28 28),(R u65 Z21 65)⟩,⟨(R u82 Z1109 82),Z5270,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1931,Z6029,Z1931,Z1931⟩,⟨Z2674,(R Z6980 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4743 u12 12) u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u90 Z1317 90),(R (R Z5531 u63 63) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2128 121),Z6408,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2913,(R Z7140 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4862 u12 12) u76 76),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1577 u63 63),Z5667,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2289,(R Z6688 u104 104),Z2289,Z2289⟩,⟨(R u126 Z3202 126),Z7264,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z784 u12 12),Z5006,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1754,Z5777,Z1754,Z1754⟩,⟨(R Z2453 u127 127),(R (R Z6846 u28 28) u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3503,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3762,(R Z7693 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1149 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u104 104),Z6108,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2735 53),(R Z7004 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,(R (R Z4781 u12 12) u76 76),(R Z7790 u104 104),Z387⟩,⟨Z1378,Z5559,Z1378,Z1378⟩,⟨(R Z2183 u122 122),(R Z6468 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2959 121),(R Z7172 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4884 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1606,Z5699,Z1606,Z1606⟩,⟨Z2336,Z6739,Z2336,Z2336⟩,⟨Z3326,(R Z7296 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5029,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1790 u3 3),(R (R Z5822 u63 63) u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z6876 u104 104) u116 116),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3589,(R (R Z7470 u80 80) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3828,Z7719,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z1193 20),Z5459,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1997 7),Z6200,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2809 126),Z7044,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z440,(R (R Z4826 u12 12) u76 76),(R Z7820 u99 99),Z440⟩,⟨(R (R Z1445 u76 76) u84 84),Z5601,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2219,(R Z6536 u28 28),Z2219,Z2219⟩,⟨(R u121 Z3046 121),(R Z7198 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,Z4926,Z683,Z683⟩,⟨(R (R Z1658 u80 80) u94 94),Z5722,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2368 62),(R (R Z6786 u80 80) u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3378,(R Z7351 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z969 u67 67),Z5210,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1833,(R (R Z5856 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2584 u18 18),(R Z6896 u104 104),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3632,Z7572,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3873,(R (R Z7741 u28 28) u99 99),(R Z294 u69 69)⟩,⟨(R Z1231 u84 84),Z5494,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2055,(R Z6276 u104 104),Z2055,Z2055⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7097 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4844 u12 12) u76 76),(R Z7842 u116 116),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1495 u94 94),(R (R Z5637 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2253,(R Z6604 u99 99),Z2253,Z2253⟩,⟨(R (R Z3118 u116 116) u122 122),Z7245,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z720 7),Z4984,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R (R Z5751 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2422 u63 63),(R Z6827 u116 116),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3427,(R Z7422 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5249,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u53 Z1879 53),Z5964,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2635,(R Z6927 u104 104),Z2635,Z2635⟩,⟨Z3674,(R Z7596 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7648 u28 28),(R u65 Z32 65)⟩,⟨(R u82 Z1121 82),(R (R Z5284 u63 63) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1939,(R Z6044 u80 80),Z1939,Z1939⟩,⟨Z2678,(R Z6985 u99 99),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4748 u12 12) u76 76),(R Z7765 u28 28),(R u7 Z337 7)⟩,⟨Z1341,Z5536,Z1341,Z1341⟩,⟨Z2151,Z6420,Z2151,Z2151⟩,⟨(R Z2928 u104 104),(R Z7152 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z626,(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),Z626,Z626⟩,⟨Z1581,Z5678,Z1581,Z1581⟩,⟨(R Z2293 u76 76),(R Z6712 u116 116),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3302 126),(R (R Z7273 u99 99) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5012,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1758,(R (R Z5787 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2461,(R Z6851 u104 104),Z2461,Z2461⟩,⟨Z3515,(R (R Z7454 u80 80) u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R Z7700 u104 104),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z5423,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,Z6128,Z1975,Z1975⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7016 u99 99),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4801 u12 12) u76 76),(R Z7794 u116 116),(R u1 Z396 1)⟩,⟨Z1386,Z5567,Z1386,Z1386⟩,⟨(R Z2188 u122 122),(R Z6488 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2963 121),(R Z7178 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,(R (R Z4889 u12 12) u76 76),Z654,Z654⟩,⟨Z1620,(R (R Z5706 u63 63) u127 127),Z1620,Z1620⟩,⟨Z2346,Z6751,Z2346,Z2346⟩,⟨Z3337,(R (R Z7300 u80 80) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z917,(R (R Z5035 u63 63) u127 127),Z917,Z917⟩,⟨Z1820,(R (R Z5831 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u57 Z2509 57),(R Z6883 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3599,(R Z7475 u80 80),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3839,Z7727,(R Z268 u5 5)⟩,⟨(R u20 Z1200 20),Z5468,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6224,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z2816 126),Z7057,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4830 u12 12) u76 76),(R (R (R Z7825 u99 99) u104 104) u116 116),(R (R Z464 u12 12) u26 26)⟩,⟨Z1455,(R (R Z5607 u63 63) u127 127),Z1455,Z1455⟩,⟨(R Z2236 u99 99),(R Z6556 u28 28),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z3059 121),(R Z7217 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4935,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),Z5729,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2384 126),(R Z6792 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z7377 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z989 20),Z5227,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1837,Z5866,Z1837,Z1837⟩,⟨(R u82 Z2596 82),Z6900,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3642,(R Z7581 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3877,(R Z7747 u28 28),(R Z298 u69 69)⟩,⟨(R u57 Z1248 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z6300 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7119,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z535,(R (R Z4849 u12 12) u76 76),(R (R Z7848 u104 104) u116 116),Z535⟩,⟨(R u62 Z1504 62),Z5644,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2264 u12 12),Z6628,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7251 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4989,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,Z5759,Z1735,Z1735⟩,⟨Z2428,Z6831,Z2428,Z2428⟩,⟨Z3443,(R Z7435 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z1076,Z5255,Z1076,Z1076⟩,⟨Z1898,Z5984,Z1898,Z1898⟩,⟨(R Z2661 u116 116),(R Z6937 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3690,(R Z7610 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3750,(R Z7667 u99 99),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1949,(R Z6064 u28 28),Z1949,Z1949⟩,⟨(R u20 Z2682 20),(R Z6990 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4771 u12 12) u76 76),(R Z7771 u104 104),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),Z5544,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2162,Z6440,Z2162,Z2162⟩,⟨(R u57 Z2940 57),(R Z7158 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z632,(R (R Z4871 u12 12) u76 76),Z632,Z632⟩,⟨Z1590,Z5685,Z1590,Z1590⟩,⟨Z2308,Z6718,Z2308,Z2308⟩,⟨(R u126 Z3306 126),Z7279,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z851 65),Z5018,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z5799,Z1762,Z1762⟩,⟨(R Z2475 u64 64),(R Z6858 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3527,(R Z7458 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z7708,Z141⟩,⟨(R u71 Z1172 71),(R (R Z5430 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z6160,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u53 Z2780 53) 62),Z7024,(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4813 u12 12) u76 76),(R (R Z7801 u99 99) u116 116),(R u65 Z421 65)⟩,⟨Z1390,Z5575,Z1390,Z1390⟩,⟨Z2198,Z6500,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7186 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z660,(R (R Z4895 u12 12) u76 76),Z660,Z660⟩,⟨Z1637,Z5711,Z1637,Z1637⟩,⟨(R u62 Z2354 62),(R Z6769 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,(R Z7304 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5041 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1824,(R (R Z5842 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R (R Z7482 u80 80) u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z284,Z3859,(R Z7732 u116 116),Z284⟩,⟨Z1212,Z5478,Z1212,Z1212⟩,⟨Z2041,Z6244,Z2041,Z2041⟩,⟨(R u53 Z2826 53),Z7064,(R u53 Z2826 53),(R u53 Z2826 53)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4836 u12 12) u76 76),(R (R Z7830 u99 99) u116 116),(R u90 Z476 90)⟩,⟨Z1464,Z5611,Z1464,Z1464⟩,⟨(R Z2241 u99 99),Z6572,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3092 u64 64),(R Z7236 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4966,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),Z5735,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z6810,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,Z7392,Z3412,Z3412⟩⟩,⟨⟨Z1023,Z5233,Z1023,Z1023⟩,⟨(R (R Z1866 u99 99) u104 104),Z5890,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2619,Z6909,Z2619,Z2619⟩,⟨Z3649,(R Z7588 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4734 u12 12) u76 76),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5513,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2112 121),(R Z6316 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2888,(R Z7123 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4853 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 Z1516 62),(R (R Z5652 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2271,(R (R Z6648 u99 99) u116 116),Z2271,Z2271⟩,⟨(R u62 Z3191 62),(R (R Z7255 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4995,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5765,Z1743,Z1743⟩,⟨Z2434,(R Z6837 u116 116),Z2434,Z2434⟩,⟨Z3449,(R (R Z7439 u80 80) u104 104),Z3449,Z3449⟩⟩,⟨⟨Z1090,Z5261,Z1090,Z1090⟩,⟨(R (R Z1920 u69 69) u117 117),Z6000,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2665 u99 99),(R Z6942 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3696,Z7622,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42079 ok42079)
